import Hegel.Arbitrary
import Hegel.Tuning
import Lean.Elab.Term
import Lean.Elab.SyntheticMVars

/-!
# Tagless-Final Generators, Formal Semantics, and Exact Distributions

Inspired by Basalt (*Underpinning Property-Based Testing*, Ng et al., 2026), a generator written
polymorphically over `[MonadChoice m]` can be interpreted in four ways without duplicating code:

1. `Hegel.Gen`: executes on the native `libhegel` engine with internal shrinking and exact replay.
2. `Hegel.Model.Support`: pure Lean `α → Prop` support semantics for kernel-checked soundness and
   completeness proofs (`IsSoundFor`, `IsCompleteFor`, `IsSoundAndComplete`) with zero Mathlib.
3. `Hegel.Model.Dist` / `Hegel.Model.CostDist`: exact finite rational sub-probability mass
   functions (`Rat`) for proving and `#eval`-computing exact probabilities, total mass, uniformity,
   and expected choice cost.
4. `Hegel.Model.StatGen`: pure seeded `StdGen` interpreter with fuel and choice counting, enabling
   instant editor-time `#genstats` without loading the native C engine.

A key bridge theorem (`Model.support_frequencyTuned_eq_oneOf`) proves in Lean's kernel that
changing runtime `Tuning` weights never alters a generator's support: soundness and completeness
hold uniformly across every weight schedule.
-/

namespace Hegel

/-- Tagless-final interface for random choice with rejection.
`chooseNat` returns a kernel-checked bound proof `{x : Nat // lo ≤ x ∧ x ≤ hi}`.
`defer` suspends recursive branch construction in strict execution monads while remaining
transparent in semantic models (`Support`, `Dist`, `CostDist`). -/
class MonadChoice (m : Type → Type) extends Monad m where
  chooseNat : (lo hi : Nat) → (h : lo ≤ hi) → m {x : Nat // lo ≤ x ∧ x ≤ hi}
  fail : {α : Type} → m α
  defer : {α : Type} → (Unit → m α) → m α := fun f => pure () >>= f

/-- Execute any polymorphic `[MonadChoice m]` generator on native `libhegel` with full shrinking. -/
instance : MonadChoice Gen where
  chooseNat lo hi _ := Gen.natRange lo hi
  fail := Gen.discard
  defer := Gen.defer

namespace Choice

/-- Uniform Boolean choice built from `chooseNat 0 1`. -/
def chooseBool [MonadChoice m] : m Bool := do
  let n ← MonadChoice.chooseNat 0 1 (Nat.zero_le 1)
  return n.val == 1

/-- Bounded finite index in `Fin n` for `0 < n`. -/
def chooseFin [MonadChoice m] (n : Nat) (h : 0 < n) : m (Fin n) := do
  let x ← MonadChoice.chooseNat 0 (n - 1) (Nat.zero_le _)
  return ⟨x.val, by have := x.property.2; omega⟩

/-- Choose one element from a nonempty list. -/
def elements [MonadChoice m] (xs : List α) (h : xs ≠ []) : m α := do
  let idx ← chooseFin xs.length (List.length_pos_iff.mpr h)
  return xs[idx]

/-- Choose uniformly among a nonempty list of generators. -/
def oneOf [MonadChoice m] (gs : List (m α)) (h : gs ≠ []) : m α := do
  let g ← elements gs h
  g

/-- Helper selecting the branch whose cumulative weight range contains `idx`. -/
def pickWeighted [MonadChoice m] : List (Nat × m α) → Nat → m α
  | [], _ => MonadChoice.fail
  | (w, g) :: rest, idx => if idx < w then g else pickWeighted rest (idx - w)

theorem list_sum_weights_pos {gs : List (Nat × β)} (h : ∃ p ∈ gs, 0 < p.1) :
    0 < (gs.map Prod.fst).sum := by
  induction gs with
  | nil =>
    rcases h with ⟨p, hp, _⟩
    cases hp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases h with ⟨p, hp, hpos⟩
    cases hp with
    | head => omega
    | tail _ hmem =>
      have := ih ⟨p, hmem, hpos⟩
      omega

/-- Choose among weighted branches where at least one branch has positive weight. -/
def frequency [MonadChoice m] (gs : List (Nat × m α)) (h : ∃ p ∈ gs, 0 < p.1) : m α := do
  let total := (gs.map Prod.fst).sum
  let _ : 0 < total := list_sum_weights_pos h
  let idx ← MonadChoice.chooseNat 0 (total - 1) (Nat.zero_le _)
  pickWeighted gs idx.val

/-- Pair each branch with its runtime weight from `θ` starting at `offset` and recursion `depth`. -/
def tunedBranches (θ : Tuning) (offset depth : Nat) (gs : List β) : List (Nat × β) :=
  gs.zipIdx.map fun (g, i) => (θ.weight (offset + i) depth, g)

theorem tunedBranches_exists_pos (θ : Tuning) (offset depth : Nat) {gs : List β} (h : gs ≠ []) :
    ∃ p ∈ tunedBranches θ offset depth gs, 0 < p.1 := by
  cases gs with
  | nil => contradiction
  | cons g rest =>
    refine ⟨(θ.weight (offset + 0) depth, g), ?_, Tuning.weight_pos θ (offset + 0) depth⟩
    simp [tunedBranches]

/-- Choose among `gs` using runtime `Tuning` weights at `(offset, depth)`.
Every weight is provably positive, so the support is invariant under all `θ : Tuning`. -/
def frequencyTuned [MonadChoice m] (θ : Tuning) (offset depth : Nat)
    (gs : List (m α)) (h : gs ≠ []) : m α :=
  frequency (tunedBranches θ offset depth gs) (tunedBranches_exists_pos θ offset depth h)

/-- Choose among `gs` using a named `Tuning.Site` from a `Tuning.Schema`. -/
def frequencyAt [MonadChoice m] (θ : Tuning) (site : Tuning.Site) (depth : Nat)
    (gs : List (m α)) (h : gs ≠ []) : m α :=
  frequencyTuned θ site.offset depth gs h

/-- Generate `none` or `some` value from `g`. -/
def optionOf [MonadChoice m] (g : m α) : m (Option α) :=
  oneOf [pure none, some <$> g] (List.cons_ne_nil _ _)

/-- Reject the current draw unless `cond` holds. -/
def guard [MonadChoice m] (cond : Bool) : m Unit :=
  if cond then pure () else MonadChoice.fail

/-- Draw from `g` and reject unless `p` holds. -/
def filter [MonadChoice m] (p : α → Bool) (g : m α) : m α := do
  let x ← g
  guard (p x)
  return x

/-- Generate a list of exactly `n` independent draws from `g`. -/
def replicateM [MonadChoice m] : Nat → m α → m (List α)
  | 0, _ => pure []
  | n + 1, g => do
    let x ← g
    let xs ← replicateM n g
    return x :: xs

/-- Generate a list of length in `0..maxLen` with elements drawn from `g`. -/
def listOf [MonadChoice m] (maxLen : Nat) (g : m α) : m (List α) := do
  let len ← MonadChoice.chooseNat 0 maxLen (Nat.zero_le _)
  replicateM len.val g

/-- Structurally terminating bounded recursion for polymorphic generators.
Recursive edges are delayed with `MonadChoice.defer` so strict monads (`Hegel.Gen`, `StatGen`)
never eagerly build exponential branch trees before drawing. -/
def boundedFix [MonadChoice m] (step : (Nat → m α) → Nat → m α) : Nat → m α
  | 0 => step (fun _ => MonadChoice.fail) 0
  | n + 1 => step (fun k => MonadChoice.defer fun _ => boundedFix step (min k n)) (n + 1)

/-! ### Swarm Testing Combinators (Groce et al., ISSTA 2012) -/

/-- Filter `xs` starting at index `idx`, unconditionally keeping `anchor` and flipping a fair coin
(`chooseBool`, which shrinks toward `false` in `libhegel`) for every other index. -/
def swarmFilterWith [MonadChoice m] (anchor : Nat) : (idx : Nat) → (xs : List α) →
    m { sub : List α // (∀ x ∈ sub, x ∈ xs) ∧ (idx ≤ anchor → anchor < idx + xs.length → sub ≠ []) }
  | _, [] => pure ⟨[], by simp, fun _ h => by simp at h; omega⟩
  | idx, x :: rest =>
    if hEq : idx = anchor then do
      let tl ← swarmFilterWith anchor (idx + 1) rest
      return ⟨x :: tl.val,
        fun y hy => by
          cases hy with
          | head => exact List.mem_cons_self
          | tail _ hmem => exact List.mem_cons_of_mem _ (tl.property.1 y hmem),
        fun _ _ => List.cons_ne_nil _ _⟩
    else do
      let keep ← chooseBool
      let tl ← swarmFilterWith anchor (idx + 1) rest
      if keep then
        return ⟨x :: tl.val,
          fun y hy => by
            cases hy with
            | head => exact List.mem_cons_self
            | tail _ hmem => exact List.mem_cons_of_mem _ (tl.property.1 y hmem),
          fun _ _ => List.cons_ne_nil _ _⟩
      else
        return ⟨tl.val,
          fun y hy => List.mem_cons_of_mem _ (tl.property.1 y hy),
          fun hle hlt => tl.property.2 (by omega) (by simp only [List.length_cons] at hlt; omega)⟩

/-- Draw a nonempty per-case feature subset of `xs` for swarm testing.
One anchor element is always enabled; every other element is toggled by `chooseBool`, so native
`libhegel` automatically shrinks active feature masks toward minimal triggering subsets. -/
def swarmSubset [MonadChoice m] (xs : List α) (h : xs ≠ []) :
    m { sub : List α // sub ≠ [] ∧ ∀ x ∈ sub, x ∈ xs } := do
  let anchor ← chooseFin xs.length (List.length_pos_iff.mpr h)
  let res ← swarmFilterWith anchor.val 0 xs
  return ⟨res.val, res.property.2 (Nat.zero_le _) (by simp [anchor.isLt]), res.property.1⟩

/-- Run `body` using a per-case nonempty swarm subset of `gs` as the active branch generator. -/
def swarmWith [MonadChoice m] (gs : List (m α)) (h : gs ≠ []) (body : m α → m β) : m β := do
  let active ← swarmSubset gs h
  body (oneOf active.val active.property.1)

/-- Draw one value from a per-case nonempty swarm subset of `gs`. -/
def swarmOneOf [MonadChoice m] (gs : List (m α)) (h : gs ≠ []) : m α :=
  swarmWith gs h id

/-- Draw `n` values using a single per-case nonempty swarm subset of `gs`. -/
def swarmReplicateM [MonadChoice m] (n : Nat) (gs : List (m α)) (h : gs ≠ []) : m (List α) :=
  swarmWith gs h (replicateM n)

/-- Draw a list of length `0..maxLen` using a single per-case nonempty swarm subset of `gs`. -/
def swarmList [MonadChoice m] (maxLen : Nat) (gs : List (m α)) (h : gs ≠ []) : m (List α) :=
  swarmWith gs h (listOf maxLen)

/-- Run `body` using a per-case nonempty swarm subset of `gs`, preserving each branch's runtime
`Tuning` weight from `(θ, offset, depth)`. -/
def swarmWithTuned [MonadChoice m] (θ : Tuning) (offset depth : Nat)
    (gs : List (m α)) (h : gs ≠ []) (body : m α → m β) : m β := do
  let weighted := tunedBranches θ offset depth gs
  have hne : weighted ≠ [] := by
    cases gs with
    | nil => contradiction
    | cons _ _ => simp [weighted, tunedBranches]
  let active ← swarmSubset weighted hne
  have hpos : ∃ p ∈ active.val, 0 < p.1 := by
    cases hsub : active.val with
    | nil => exact absurd hsub active.property.1
    | cons p rest =>
      have hmem : p ∈ weighted := active.property.2 p (by simp [hsub])
      simp only [weighted, tunedBranches, List.mem_map] at hmem
      rcases hmem with ⟨⟨_, i⟩, _, rfl⟩
      exact ⟨_, List.mem_cons_self, Tuning.weight_pos θ (offset + i) depth⟩
  body (frequency active.val hpos)

namespace Syntax
open Lean Elab Term Meta

syntax tunedBranch := "| " term

/-- Declarative multi-site tuned branch choice over any `[MonadChoice m]`.
Checks at compile time that the number of branches matches `site.arity` whenever `site` reduces
to a concrete `Tuning.Site` (such as one generated by `tuning_schema`), then expands directly to
`Choice.frequencyAt` so all `Model.Support`, `Dist`, and `CostDist` theorems apply unchanged.

```lean
tuned_choice% θ, ArithTuning.kind, (k + 1) =>
  | litBranch
  | negBranch
  | binopBranch
```
-/
elab "tuned_choice% " θ:term ", " siteStx:term ", " depthStx:term " => " branches:tunedBranch+ : term <= expectedType? => do
  let branchTerms : Array Term ← branches.mapM fun b =>
    match b with
    | `(tunedBranch| | $t:term) => pure t
    | _ => throwUnsupportedSyntax
  let siteExpr ← elabTermEnsuringType siteStx (mkConst ``Hegel.Tuning.Site)
  synthesizeSyntheticMVarsNoPostponing
  let siteExpr ← instantiateMVars siteExpr
  let arityExpr ← whnf (mkProj ``Hegel.Tuning.Site 2 siteExpr)
  if let some expectedArity := arityExpr.rawNatLit? then
    if branchTerms.size != expectedArity then
      throwErrorAt siteStx
        "tuned_choice%: site expects {expectedArity} branches, got {branchTerms.size}"
  let listStx ← `([$branchTerms,*])
  elabTerm (← `(_root_.Hegel.Choice.frequencyAt $θ $siteStx $depthStx $listStx (List.cons_ne_nil _ _)))
    expectedType?

end Syntax
end Choice

namespace Model

/-! ## 1. Possibilistic Support Semantics (`Support`) -/

/-- Support semantics of a generator: the predicate characterizing values it can produce. -/
structure Support (α : Type) where
  pred : α → Prop

instance : Monad Support where
  pure a := ⟨fun x => x = a⟩
  bind g f := ⟨fun b => ∃ a, g.pred a ∧ (f a).pred b⟩
  map f g := ⟨fun b => ∃ a, g.pred a ∧ f a = b⟩

instance : MonadChoice Support where
  chooseNat lo hi _ := ⟨fun x => lo ≤ x.val ∧ x.val ≤ hi⟩
  fail := ⟨fun _ => False⟩
  defer f := f ()

/-- Every value in the generator's support satisfies `P`. -/
def IsSoundFor (g : Support α) (P : α → Prop) : Prop :=
  ∀ x, g.pred x → P x

/-- Every value satisfying `P` is in the generator's support. -/
def IsCompleteFor (g : Support α) (P : α → Prop) : Prop :=
  ∀ x, P x → g.pred x

/-- The generator's support is exactly `P` (sound and complete). -/
def IsSoundAndComplete (g : Support α) (P : α → Prop) : Prop :=
  ∀ x, g.pred x ↔ P x

theorem isSoundAndComplete_iff {g : Support α} {P : α → Prop} :
    IsSoundAndComplete g P ↔ IsSoundFor g P ∧ IsCompleteFor g P := by
  constructor
  · intro h
    exact ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩
  · rintro ⟨hs, hc⟩ x
    exact ⟨hs x, hc x⟩

@[simp] theorem support_pure (a x : α) :
    (pure a : Support α).pred x ↔ x = a := Iff.rfl

@[simp] theorem support_bind (g : Support α) (f : α → Support β) (b : β) :
    (g >>= f).pred b ↔ ∃ a, g.pred a ∧ (f a).pred b := Iff.rfl

@[simp] theorem support_map (f : α → β) (g : Support α) (b : β) :
    (f <$> g).pred b ↔ ∃ a, g.pred a ∧ f a = b := Iff.rfl

@[simp] theorem support_fail (x : α) :
    (MonadChoice.fail : Support α).pred x ↔ False := Iff.rfl

@[simp] theorem support_chooseNat (lo hi : Nat) (h : lo ≤ hi) (x : {n : Nat // lo ≤ n ∧ n ≤ hi}) :
    (MonadChoice.chooseNat lo hi h : Support _).pred x ↔ True := by
  simp [MonadChoice.chooseNat, x.property.1, x.property.2]

@[simp] theorem support_chooseBool (b : Bool) :
    (Choice.chooseBool : Support Bool).pred b ↔ True := by
  simp only [Choice.chooseBool, support_bind, support_chooseNat, support_pure, true_and, iff_true]
  cases b with
  | false => exact ⟨⟨0, by decide⟩, rfl⟩
  | true => exact ⟨⟨1, by decide⟩, rfl⟩

@[simp] theorem support_chooseFin (n : Nat) (h : 0 < n) (i : Fin n) :
    (Choice.chooseFin n h : Support (Fin n)).pred i ↔ True := by
  simp only [Choice.chooseFin, support_bind, support_chooseNat, support_pure, true_and, iff_true]
  refine ⟨⟨i.val, Nat.zero_le _, by have := i.isLt; omega⟩, ?_⟩
  cases i; rfl

@[simp] theorem support_elements (xs : List α) (h : xs ≠ []) (x : α) :
    (Choice.elements xs h : Support α).pred x ↔ x ∈ xs := by
  simp only [Choice.elements, support_bind, support_chooseFin, support_pure, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem i.isLt
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i, hi⟩, rfl⟩

@[simp] theorem support_oneOf (gs : List (Support α)) (h : gs ≠ []) (x : α) :
    (Choice.oneOf gs h : Support α).pred x ↔ ∃ g ∈ gs, g.pred x := by
  simp [Choice.oneOf]

@[simp] theorem support_guard (c : Bool) (u : Unit) :
    (Choice.guard c : Support Unit).pred u ↔ c = true := by
  cases c <;> simp [Choice.guard]

@[simp] theorem support_filter (p : α → Bool) (g : Support α) (x : α) :
    (Choice.filter p g : Support α).pred x ↔ g.pred x ∧ p x = true := by
  simp [Choice.filter]

@[simp] theorem support_optionOf (g : Support α) (x : Option α) :
    (Choice.optionOf g : Support (Option α)).pred x ↔
      x = none ∨ ∃ a, g.pred a ∧ some a = x := by
  simp [Choice.optionOf]

private theorem support_pickWeighted (gs : List (Nat × Support α)) (x : α) :
    (∃ idx, idx < (gs.map Prod.fst).sum ∧ (Choice.pickWeighted gs idx).pred x) ↔
      ∃ p ∈ gs, 0 < p.1 ∧ p.2.pred x := by
  induction gs with
  | nil => simp [Choice.pickWeighted]
  | cons hd tl ih =>
    rcases hd with ⟨w, g⟩
    simp only [List.map_cons, List.sum_cons, Choice.pickWeighted]
    constructor
    · rintro ⟨idx, hlt, hpred⟩
      by_cases hidx : idx < w
      · simp only [hidx, ↓reduceIte] at hpred
        exact ⟨(w, g), List.mem_cons_self, by omega, hpred⟩
      · simp only [hidx, ↓reduceIte] at hpred
        have htl : ∃ k, k < (tl.map Prod.fst).sum ∧ (Choice.pickWeighted tl k).pred x :=
          ⟨idx - w, by omega, hpred⟩
        obtain ⟨p, hp, hpos, hpx⟩ := ih.mp htl
        exact ⟨p, List.mem_cons_of_mem _ hp, hpos, hpx⟩
    · rintro ⟨p, hp, hpos, hpx⟩
      cases hp with
      | head =>
        refine ⟨0, by omega, ?_⟩
        simp only [hpos, ↓reduceIte]
        exact hpx
      | tail _ hmem =>
        obtain ⟨k, hlt, hk⟩ := ih.mpr ⟨p, hmem, hpos, hpx⟩
        refine ⟨w + k, by omega, ?_⟩
        have hnot : ¬ (w + k < w) := by omega
        simp [hnot, hk]

@[simp] theorem support_frequency (gs : List (Nat × Support α)) (h : ∃ p ∈ gs, 0 < p.1) (x : α) :
    (Choice.frequency gs h : Support α).pred x ↔ ∃ p ∈ gs, 0 < p.1 ∧ p.2.pred x := by
  have hpos : 0 < (gs.map Prod.fst).sum := Choice.list_sum_weights_pos h
  simp only [Choice.frequency, support_bind, support_chooseNat, true_and]
  rw [← support_pickWeighted]
  constructor
  · rintro ⟨⟨idx, _, hle⟩, hp⟩
    exact ⟨idx, by omega, hp⟩
  · rintro ⟨idx, hlt, hp⟩
    exact ⟨⟨idx, Nat.zero_le _, by omega⟩, hp⟩

@[simp] theorem support_frequencyTuned (θ : Tuning) (offset depth : Nat)
    (gs : List (Support α)) (h : gs ≠ []) (x : α) :
    (Choice.frequencyTuned θ offset depth gs h : Support α).pred x ↔ ∃ g ∈ gs, g.pred x := by
  rw [Choice.frequencyTuned, support_frequency]
  constructor
  · rintro ⟨⟨w, g⟩, hmem, _, hgx⟩
    simp only [Choice.tunedBranches, List.mem_map] at hmem
    rcases hmem with ⟨⟨g', i⟩, hzip, hpair⟩
    cases hpair
    rw [List.mem_zipIdx_iff_getElem?] at hzip
    simp only [List.getElem?_eq_some_iff] at hzip
    obtain ⟨hlt, rfl⟩ := hzip
    exact ⟨gs[i], List.getElem_mem hlt, hgx⟩
  · rintro ⟨g, hmem, hgx⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    refine ⟨(θ.weight (offset + i) depth, gs[i]), ?_, Tuning.weight_pos θ (offset + i) depth, hgx⟩
    simp only [Choice.tunedBranches, List.mem_map]
    refine ⟨(gs[i], i), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]

/-- Runtime `Tuning` invariance theorem: every weight schedule `θ` preserves the exact support
of `Choice.oneOf`. An agentic optimizer can freely tune weights without breaking soundness or
completeness proofs. -/
theorem support_frequencyTuned_eq_oneOf (θ : Tuning) (offset depth : Nat)
    (gs : List (Support α)) (h : gs ≠ []) :
    (Choice.frequencyTuned θ offset depth gs h).pred = (Choice.oneOf gs h).pred := by
  funext x
  exact propext ((support_frequencyTuned θ offset depth gs h x).trans (support_oneOf gs h x).symm)

@[simp] theorem support_frequencyAt (θ : Tuning) (site : Tuning.Site) (depth : Nat)
    (gs : List (Support α)) (h : gs ≠ []) (x : α) :
    (Choice.frequencyAt θ site depth gs h : Support α).pred x ↔ ∃ g ∈ gs, g.pred x :=
  support_frequencyTuned θ site.offset depth gs h x

@[simp] theorem support_defer (f : Unit → Support α) (x : α) :
    (MonadChoice.defer f : Support α).pred x ↔ (f ()).pred x := Iff.rfl

@[simp] theorem support_replicateM (n : Nat) (g : Support α) (xs : List α) :
    (Choice.replicateM n g : Support (List α)).pred xs ↔
      xs.length = n ∧ ∀ x ∈ xs, g.pred x := by
  induction n generalizing xs with
  | zero =>
    simp only [Choice.replicateM, support_pure]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ n ih =>
    simp only [Choice.replicateM, support_bind, support_pure]
    constructor
    · rintro ⟨hd, hhd, tl, htl, rfl⟩
      obtain ⟨hlen, hall⟩ := (ih tl).mp htl
      refine ⟨by simp [hlen], ?_⟩
      intro y hy
      cases hy with
      | head => exact hhd
      | tail _ hmem => exact hall y hmem
    · rintro ⟨hlen, hall⟩
      cases xs with
      | nil => simp at hlen
      | cons hd tl =>
        refine ⟨hd, hall hd List.mem_cons_self, tl, ?_, rfl⟩
        exact (ih tl).mpr ⟨by simpa using hlen, fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩

@[simp] theorem support_listOf (maxLen : Nat) (g : Support α) (xs : List α) :
    (Choice.listOf maxLen g : Support (List α)).pred xs ↔
      xs.length ≤ maxLen ∧ ∀ x ∈ xs, g.pred x := by
  simp only [Choice.listOf, support_bind, support_chooseNat, support_replicateM, true_and]
  constructor
  · rintro ⟨len, hlen, hall⟩
    exact ⟨hlen ▸ len.property.2, hall⟩
  · rintro ⟨hle, hall⟩
    exact ⟨⟨xs.length, Nat.zero_le _, hle⟩, rfl, hall⟩

/-! ### Swarm Testing Support Invariance Proofs -/

private theorem support_swarmFilterWith_self (anchor idx : Nat) (xs : List α) :
    ∃ res, (Choice.swarmFilterWith anchor idx xs : Support _).pred res ∧ res.val = xs := by
  induction xs generalizing idx with
  | nil =>
    exact ⟨⟨[], by simp, fun _ h => by simp at h; omega⟩, rfl, rfl⟩
  | cons x rest ih =>
    unfold Choice.swarmFilterWith
    obtain ⟨tl, htl, hval⟩ := ih (idx + 1)
    by_cases hEq : idx = anchor
    · simp only [hEq, ↓reduceDIte, support_bind, support_pure]
      refine ⟨⟨x :: tl.val,
        fun y hy => by
          cases hy with
          | head => exact List.mem_cons_self
          | tail _ hm => exact List.mem_cons_of_mem _ (tl.property.1 y hm),
        fun _ _ => List.cons_ne_nil _ _⟩, ⟨tl, htl, rfl⟩, by simp [hval]⟩
    · simp only [hEq, ↓reduceDIte, support_bind, support_chooseBool, true_and]
      refine ⟨⟨x :: tl.val,
        fun y hy => by
          cases hy with
          | head => exact List.mem_cons_self
          | tail _ hm => exact List.mem_cons_of_mem _ (tl.property.1 y hm),
        fun _ _ => List.cons_ne_nil _ _⟩, ⟨true, tl, htl, by simp⟩, by simp [hval]⟩

private theorem support_swarmFilterWith_only_anchor (anchor idx : Nat) (xs : List α) :
    ∃ res, (Choice.swarmFilterWith anchor idx xs : Support _).pred res ∧
      res.val = if h : idx ≤ anchor ∧ anchor < idx + xs.length then [xs[anchor - idx]'(by omega)] else [] := by
  induction xs generalizing idx with
  | nil =>
    refine ⟨⟨[], by simp, fun _ h => by simp at h; omega⟩, rfl, ?_⟩
    split
    · rename_i h; simp at h; omega
    · rfl
  | cons x rest ih =>
    unfold Choice.swarmFilterWith
    obtain ⟨tl, htl, hval⟩ := ih (idx + 1)
    by_cases hEq : idx = anchor
    · subst hEq
      have htl_empty : tl.val = [] := by
        rw [hval]
        split
        · omega
        · rfl
      simp only [↓reduceDIte, support_bind, support_pure]
      refine ⟨⟨x :: tl.val,
        fun y hy => by
          cases hy with
          | head => exact List.mem_cons_self
          | tail _ hm => exact List.mem_cons_of_mem _ (tl.property.1 y hm),
        fun _ _ => List.cons_ne_nil _ _⟩, ⟨tl, htl, rfl⟩, ?_⟩
      split
      · simp [htl_empty]
      · rename_i hnot; exfalso; apply hnot; simp
    · simp only [hEq, ↓reduceDIte, support_bind, support_chooseBool, true_and]
      refine ⟨⟨tl.val,
        fun y hy => List.mem_cons_of_mem _ (tl.property.1 y hy),
        fun hle hlt => tl.property.2 (by omega) (by simp only [List.length_cons] at hlt; omega)⟩,
        ⟨false, tl, htl, by simp⟩, ?_⟩
      rw [hval]
      split
      · split
        · congr 1
          have hsub : anchor - idx = (anchor - (idx + 1)) + 1 := by omega
          simp [hsub]
        · rename_i h1 h2; exfalso; apply h2; simp only [List.length_cons]; omega
      · split
        · rename_i h1 h2; exfalso; apply h1; simp only [List.length_cons] at h2; omega
        · rfl

/-- The full list `xs` is always in the support of `Choice.swarmSubset xs h`. -/
theorem support_swarmSubset_self (xs : List α) (h : xs ≠ []) :
    (Choice.swarmSubset xs h : Support _).pred ⟨xs, h, fun _ hx => hx⟩ := by
  unfold Choice.swarmSubset
  simp only [support_bind, support_chooseFin, support_pure, true_and]
  have hpos : 0 < xs.length := List.length_pos_iff.mpr h
  obtain ⟨res, hres, hval⟩ := support_swarmFilterWith_self 0 0 xs
  refine ⟨⟨0, hpos⟩, res, hres, ?_⟩
  apply Subtype.ext
  exact hval.symm

/-- Every singleton `[x]` for `x ∈ xs` is in the support of `Choice.swarmSubset xs h`, proving
that swarm configurations can isolate any individual feature without suppressors. -/
theorem support_swarmSubset_singleton (xs : List α) (h : xs ≠ []) {x : α} (hx : x ∈ xs) :
    ∃ hp, (Choice.swarmSubset xs h : Support _).pred ⟨[x], hp⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  unfold Choice.swarmSubset
  obtain ⟨res, hres, hval⟩ := support_swarmFilterWith_only_anchor i 0 xs
  have hval' : res.val = [xs[i]] := by
    rw [hval]
    split
    · simp
    · rename_i hnot; exfalso; apply hnot; exact ⟨Nat.zero_le _, by omega⟩
  refine ⟨⟨List.cons_ne_nil _ _, fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact List.getElem_mem hi⟩, ?_⟩
  simp only [support_bind, support_chooseFin, support_pure, true_and]
  refine ⟨⟨i, hi⟩, res, hres, ?_⟩
  apply Subtype.ext
  exact hval'.symm

private theorem support_swarmFilterWith_sublist_past_anchor {sub xs : List α} (hsub : List.Sublist sub xs)
    (anchor idx : Nat) (hlt : anchor < idx) :
    ∃ res, (Choice.swarmFilterWith anchor idx xs : Support _).pred res ∧ res.val = sub := by
  induction hsub generalizing idx with
  | slnil =>
    exact ⟨⟨[], by simp, fun hle _ => by omega⟩, rfl, rfl⟩
  | cons x _ ih =>
    unfold Choice.swarmFilterWith
    have hne : idx ≠ anchor := by omega
    obtain ⟨tl, htl, hval⟩ := ih (idx + 1) (by omega)
    simp only [hne, ↓reduceDIte, support_bind, support_chooseBool, true_and]
    exact ⟨⟨tl.val, fun y hy => List.mem_cons_of_mem _ (tl.property.1 y hy),
      fun hle _ => by omega⟩, ⟨false, tl, htl, by simp⟩, hval⟩
  | cons_cons x _ ih =>
    unfold Choice.swarmFilterWith
    have hne : idx ≠ anchor := by omega
    obtain ⟨tl, htl, hval⟩ := ih (idx + 1) (by omega)
    simp only [hne, ↓reduceDIte, support_bind, support_chooseBool, true_and]
    refine ⟨⟨x :: tl.val,
      fun y hy => by
        cases hy with
        | head => exact List.mem_cons_self
        | tail _ hm => exact List.mem_cons_of_mem _ (tl.property.1 y hm),
      fun _ _ => List.cons_ne_nil _ _⟩, ⟨true, tl, htl, by simp⟩, by simp [hval]⟩

private theorem support_swarmFilterWith_sublist_nonempty {sub xs : List α} (hsub : List.Sublist sub xs)
    (hne : sub ≠ []) (idx : Nat) :
    ∃ anchor res, idx ≤ anchor ∧ anchor < idx + xs.length ∧
      (Choice.swarmFilterWith anchor idx xs : Support _).pred res ∧ res.val = sub := by
  induction hsub generalizing idx with
  | slnil => exact absurd rfl hne
  | cons x _ ih =>
    obtain ⟨anchor, tl, hle, hlt, htl, hval⟩ := ih hne (idx + 1)
    have hidxNe : idx ≠ anchor := by omega
    refine ⟨anchor,
      ⟨tl.val, fun y hy => List.mem_cons_of_mem _ (tl.property.1 y hy),
        fun _ _ => tl.property.2 (by omega) (by omega)⟩,
      by omega, by simp only [List.length_cons]; omega, ?_, hval⟩
    unfold Choice.swarmFilterWith
    simp only [hidxNe, ↓reduceDIte, support_bind, support_chooseBool, true_and]
    exact ⟨false, tl, htl, by simp⟩
  | @cons_cons _ _ x htl =>
    obtain ⟨tlRes, htlRes, hval⟩ := support_swarmFilterWith_sublist_past_anchor htl idx (idx + 1) (by omega)
    refine ⟨idx,
      ⟨x :: tlRes.val,
        fun y hy => by
          cases hy with
          | head => exact List.mem_cons_self
          | tail _ hm => exact List.mem_cons_of_mem _ (tlRes.property.1 y hm),
        fun _ _ => List.cons_ne_nil _ _⟩,
      Nat.le_refl idx, by simp only [List.length_cons]; omega, ?_, by simp [hval]⟩
    unfold Choice.swarmFilterWith
    simp only [↓reduceDIte, support_bind, support_pure]
    exact ⟨tlRes, htlRes, rfl⟩

/-- Every nonempty ordered sublist of `xs` is in the support of `Choice.swarmSubset xs h`:
swarm configurations can enable any nonempty subset of cooperating features while disabling
every suppressor outside that subset. -/
theorem support_swarmSubset_sublist (xs : List α) (h : xs ≠ []) {sub : List α}
    (hne : sub ≠ []) (hsub : List.Sublist sub xs) :
    ∃ hp, (Choice.swarmSubset xs h : Support _).pred ⟨sub, hp⟩ := by
  obtain ⟨anchor, res, _, hlt, hres, hval⟩ := support_swarmFilterWith_sublist_nonempty hsub hne 0
  have hlt' : anchor < xs.length := by simpa using hlt
  refine ⟨⟨hne, fun y hy => hsub.subset hy⟩, ?_⟩
  unfold Choice.swarmSubset
  simp only [support_bind, support_chooseFin, support_pure, true_and]
  refine ⟨⟨anchor, hlt'⟩, res, hres, ?_⟩
  apply Subtype.ext
  exact hval.symm

/-- Support invariance for `Choice.swarmWith`: for any support-monotone combinator `body`, running
over per-case nonempty swarm subsets preserves the exact support of `body (Choice.oneOf gs h)`. -/
theorem support_swarmWith (gs : List (Support α)) (h : gs ≠ []) (body : Support α → Support β)
    (hmono : ∀ g₁ g₂ : Support α, (∀ x, g₁.pred x → g₂.pred x) → ∀ y, (body g₁).pred y → (body g₂).pred y)
    (y : β) :
    (Choice.swarmWith gs h body : Support β).pred y ↔ (body (Choice.oneOf gs h)).pred y := by
  unfold Choice.swarmWith
  simp only [support_bind]
  constructor
  · rintro ⟨active, _, hbody⟩
    refine hmono (Choice.oneOf active.val active.property.1) (Choice.oneOf gs h) ?_ y hbody
    intro x hx
    rw [support_oneOf] at hx ⊢
    rcases hx with ⟨g, hg, hgx⟩
    exact ⟨g, active.property.2 g hg, hgx⟩
  · intro hbody
    exact ⟨⟨gs, h, fun _ hx => hx⟩, support_swarmSubset_self gs h, hbody⟩

/-- Support invariance for `Choice.swarmWithTuned`: combining runtime `Tuning` weights with
per-case swarm masks still preserves the exact support of `body (Choice.oneOf gs h)`. -/
theorem support_swarmWithTuned (θ : Tuning) (offset depth : Nat)
    (gs : List (Support α)) (h : gs ≠ []) (body : Support α → Support β)
    (hmono : ∀ g₁ g₂ : Support α, (∀ x, g₁.pred x → g₂.pred x) → ∀ y, (body g₁).pred y → (body g₂).pred y)
    (y : β) :
    (Choice.swarmWithTuned θ offset depth gs h body : Support β).pred y ↔
      (body (Choice.oneOf gs h)).pred y := by
  unfold Choice.swarmWithTuned
  dsimp only
  simp only [support_bind]
  have hne : Choice.tunedBranches θ offset depth gs ≠ [] := by
    cases gs with
    | nil => contradiction
    | cons _ _ => simp [Choice.tunedBranches]
  constructor
  · rintro ⟨active, _, hbody⟩
    refine hmono _ (Choice.oneOf gs h) ?_ y hbody
    intro x hx
    rw [support_frequency] at hx
    rw [support_oneOf]
    rcases hx with ⟨p, hp, _, hpx⟩
    have hmem := active.property.2 p hp
    simp only [Choice.tunedBranches, List.mem_map] at hmem
    rcases hmem with ⟨⟨g', i⟩, hzip, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hzip
    simp only [List.getElem?_eq_some_iff] at hzip
    obtain ⟨hlt, rfl⟩ := hzip
    exact ⟨gs[i], List.getElem_mem hlt, hpx⟩
  · intro hbody
    refine ⟨⟨Choice.tunedBranches θ offset depth gs, hne, fun _ hx => hx⟩,
      support_swarmSubset_self _ hne, ?_⟩
    refine hmono (Choice.oneOf gs h) _ ?_ y hbody
    intro x hx
    have heq := support_frequencyTuned θ offset depth gs h x
    rw [Choice.frequencyTuned] at heq
    rw [heq]
    exact (support_oneOf gs h x).mp hx

@[simp] theorem support_swarmOneOf (gs : List (Support α)) (h : gs ≠ []) (x : α) :
    (Choice.swarmOneOf gs h : Support α).pred x ↔ (Choice.oneOf gs h).pred x :=
  support_swarmWith gs h id (fun _ _ hsub y hy => hsub y hy) x

@[simp] theorem support_swarmReplicateM (n : Nat) (gs : List (Support α)) (h : gs ≠ []) (xs : List α) :
    (Choice.swarmReplicateM n gs h : Support (List α)).pred xs ↔
      (Choice.replicateM n (Choice.oneOf gs h)).pred xs :=
  support_swarmWith gs h (Choice.replicateM n)
    (fun _ _ hsub ys hys => by
      rw [support_replicateM] at hys ⊢
      exact ⟨hys.1, fun x hx => hsub x (hys.2 x hx)⟩)
    xs

@[simp] theorem support_swarmList (maxLen : Nat) (gs : List (Support α)) (h : gs ≠ []) (xs : List α) :
    (Choice.swarmList maxLen gs h : Support (List α)).pred xs ↔
      (Choice.listOf maxLen (Choice.oneOf gs h)).pred xs :=
  support_swarmWith gs h (Choice.listOf maxLen)
    (fun _ _ hsub ys hys => by
      rw [support_listOf] at hys ⊢
      exact ⟨hys.1, fun x hx => hsub x (hys.2 x hx)⟩)
    xs

/-! ## 2. Exact Finite Rational Sub-Probability Mass Functions (`Dist` and `CostDist`) -/

/-- Exact discrete sub-probability mass function over Lean core `Rat` (zero Mathlib). -/
structure Dist (α : Type) where
  entries : List (α × Rat)
  deriving Repr

namespace Dist

def totalMass (d : Dist α) : Rat :=
  d.entries.foldl (fun acc e => acc + e.2) 0

def prob [BEq α] (d : Dist α) (target : α) : Rat :=
  d.entries.foldl (fun acc e => if e.1 == target then acc + e.2 else acc) 0

def expect (d : Dist α) (f : α → Rat) : Rat :=
  d.entries.foldl (fun acc e => acc + e.2 * f e.1) 0

def isAlmostSure (d : Dist α) : Prop := d.totalMass = 1

/-- Almost-sure termination predicate (`totalMass = 1`, zero rejection mass). -/
abbrev IsAlmostSure (d : Dist α) : Prop := d.totalMass = 1

/-- Uniformity predicate: total mass is 1, every outcome has non-negative probability, and every
positively-weighted outcome has equal mass. -/
def IsUniform [BEq α] (d : Dist α) : Prop :=
  d.totalMass = 1 ∧ (∀ a, (0 : Rat) ≤ d.prob a) ∧
    ∀ a b, (0 : Rat) < d.prob a → (0 : Rat) < d.prob b → d.prob a = d.prob b

/-- Every entry in `d` has non-negative rational mass. -/
def Nonneg (d : Dist α) : Prop := ∀ e ∈ d.entries, (0 : Rat) ≤ e.2

def toSupport (d : Dist α) : Support α :=
  ⟨fun a => ∃ p, (a, p) ∈ d.entries ∧ 0 < p⟩

private def addEntry {α : Type} [BEq α] (a : α) (p : Rat) : List (α × Rat) → List (α × Rat)
  | [] => if p == 0 then [] else [(a, p)]
  | (b, q) :: rest =>
    if b == a then
      let s := q + p
      if s == 0 then rest else (b, s) :: rest
    else
      (b, q) :: addEntry a p rest

/-- Merge duplicate outcomes and drop zero-mass entries. Preserves `totalMass`, `prob`, and
`expect` (proved in Lean's kernel below), keeping medium-depth recursive distributions tractable. -/
def compress [BEq α] (d : Dist α) : Dist α :=
  ⟨d.entries.foldl (fun acc (a, p) => addEntry a p acc) []⟩

private def rangeEntries (lo hi : Nat) (h : lo ≤ hi) : List ({x : Nat // lo ≤ x ∧ x ≤ hi} × Rat) :=
  let count := hi - lo + 1
  let w : Rat := (1 : Rat) / (count : Rat)
  (List.finRange count).map fun i =>
    (⟨lo + i.val, by omega, by have := i.isLt; omega⟩, w)

instance : Monad Dist where
  pure a := ⟨[(a, 1)]⟩
  bind d f := ⟨d.entries.flatMap fun (a, p) => (f a).entries.map fun (b, q) => (b, p * q)⟩
  map f d := ⟨d.entries.map fun (a, p) => (f a, p)⟩

instance : MonadChoice Dist where
  chooseNat lo hi h := ⟨rangeEntries lo hi h⟩
  fail := ⟨[]⟩
  defer f := f ()

private theorem foldl_add_shift {β : Type} (xs : List β) (g : β → Rat) (init : Rat) :
    xs.foldl (fun acc x => acc + g x) init = init + xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs generalizing init with
  | nil => simp [Rat.add_zero]
  | cons hd tl ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + g hd), ih (g hd), Rat.add_assoc]

private theorem rat_ofNat_succ (n : Nat) : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
  rw [Rat.add_def]
  simp [Rat.normalize]
  rfl

private theorem rat_ofNat_add (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  induction b with
  | zero => simp [Rat.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, rat_ofNat_succ, rat_ofNat_succ, ih, Rat.add_assoc]

private theorem foldl_const_rat {β : Type} (xs : List β) (w : Rat) :
    xs.foldl (fun acc _ => acc + w) 0 = (xs.length : Rat) * w := by
  induction xs with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.foldl_cons, List.length_cons, Rat.zero_add]
    rw [foldl_add_shift tl (fun _ => w) w, ih, rat_ofNat_succ, Rat.add_mul, Rat.one_mul, Rat.add_comm]

private theorem foldl_append_rat {β : Type} (xs ys : List β) (g : β → Rat) :
    (xs ++ ys).foldl (fun acc x => acc + g x) 0 =
      xs.foldl (fun acc x => acc + g x) 0 + ys.foldl (fun acc x => acc + g x) 0 := by
  rw [List.foldl_append, foldl_add_shift]

private theorem foldl_scale_rat {β : Type} (xs : List β) (p : Rat) (g : β → Rat) :
    xs.foldl (fun acc x => acc + p * g x) 0 = p * xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => simp [Rat.mul_zero]
  | cons hd tl ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [foldl_add_shift tl (fun x => p * g x) (p * g hd),
        foldl_add_shift tl g (g hd), ih, Rat.mul_add]

private theorem foldl_map_rat {β γ : Type} (xs : List β) (m : β → γ) (g : γ → Rat) :
    (xs.map m).foldl (fun acc x => acc + g x) 0 = xs.foldl (fun acc x => acc + g (m x)) 0 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons, Rat.zero_add]
    rw [foldl_add_shift (tl.map m) g (g (m hd)), foldl_add_shift tl (fun x => g (m x)) (g (m hd)), ih]

private theorem foldl_add_rat {β : Type} (xs : List β) (g h : β → Rat) :
    xs.foldl (fun acc x => acc + (g x + h x)) 0 =
      xs.foldl (fun acc x => acc + g x) 0 + xs.foldl (fun acc x => acc + h x) 0 := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons hd tl ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [foldl_add_shift tl (fun x => g x + h x) (g hd + h hd),
        foldl_add_shift tl g (g hd), foldl_add_shift tl h (h hd), ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (h hd), Rat.add_comm (h hd), Rat.add_assoc, Rat.add_assoc]

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_div_one_pos (n : Nat) : (0 : Rat) < (1 : Rat) / ((n + 1 : Nat) : Rat) := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos n))

theorem totalMass_pure (a : α) : (pure a : Dist α).totalMass = 1 := by
  simp [totalMass, pure, Rat.zero_add]

theorem totalMass_fail : (MonadChoice.fail : Dist α).totalMass = 0 := by
  simp [totalMass, MonadChoice.fail]

theorem totalMass_chooseNat (lo hi : Nat) (h : lo ≤ hi) :
    (MonadChoice.chooseNat lo hi h : Dist _).totalMass = 1 := by
  simp only [MonadChoice.chooseNat, totalMass, rangeEntries]
  rw [foldl_map_rat, foldl_const_rat, List.length_finRange]
  have hne : ((hi - lo + 1 : Nat) : Rat) ≠ 0 := by
    intro hc
    have hnum : Int.ofNat (hi - lo + 1) = 0 := congrArg Rat.num hc
    exact absurd (Int.ofNat.inj hnum) (Nat.succ_ne_zero _)
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ hne]

theorem totalMass_map (f : α → β) (d : Dist α) : (f <$> d).totalMass = d.totalMass := by
  cases d with
  | mk entries =>
    simp only [Functor.map, totalMass]
    exact foldl_map_rat entries (fun e => (f e.1, e.2)) Prod.snd

theorem expect_pure (a : α) (f : α → Rat) : (pure a : Dist α).expect f = f a := by
  simp [expect, pure, Rat.zero_add, Rat.one_mul]

theorem expect_fail (f : α → Rat) : (MonadChoice.fail : Dist α).expect f = 0 := by
  simp [expect, MonadChoice.fail]

theorem expect_map (g : α → β) (d : Dist α) (f : β → Rat) :
    (g <$> d).expect f = d.expect (fun a => f (g a)) := by
  cases d with
  | mk entries =>
    simp only [Functor.map, expect]
    exact foldl_map_rat entries (fun e => (g e.1, e.2)) (fun e => e.2 * f e.1)

theorem expect_const (d : Dist α) (c : Rat) : d.expect (fun _ => c) = d.totalMass * c := by
  cases d with
  | mk entries =>
    simp only [expect, totalMass]
    have hcomm : entries.foldl (fun acc e => acc + e.2 * c) 0 =
        entries.foldl (fun acc e => acc + c * e.2) 0 := by
      congr 1; funext acc e; rw [Rat.mul_comm]
    rw [hcomm, foldl_scale_rat, Rat.mul_comm]

theorem expect_add (d : Dist α) (f g : α → Rat) :
    d.expect (fun a => f a + g a) = d.expect f + d.expect g := by
  cases d with
  | mk entries =>
    simp only [expect]
    have hdist : entries.foldl (fun acc e => acc + e.2 * (f e.1 + g e.1)) 0 =
        entries.foldl (fun acc e => acc + (e.2 * f e.1 + e.2 * g e.1)) 0 := by
      congr 1; funext acc e; rw [Rat.mul_add]
    rw [hdist, foldl_add_rat]

theorem expect_bind (d : Dist α) (f : α → Dist β) (g : β → Rat) :
    (d >>= f).expect g = d.expect (fun a => (f a).expect g) := by
  cases d with
  | mk entries =>
    simp only [Bind.bind, expect]
    induction entries with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, p⟩
      simp only [List.flatMap_cons, List.foldl_cons, Rat.zero_add]
      rw [foldl_append_rat, ih,
          foldl_add_shift tl (fun e => e.2 * (f e.1).entries.foldl (fun acc x => acc + x.2 * g x.1) 0)
            (p * (f a).entries.foldl (fun acc x => acc + x.2 * g x.1) 0)]
      congr 1
      rw [foldl_map_rat]
      have hassoc : (f a).entries.foldl (fun acc e => acc + (p * e.2) * g e.1) 0 =
          (f a).entries.foldl (fun acc e => acc + p * (e.2 * g e.1)) 0 := by
        congr 1; funext acc e; rw [Rat.mul_assoc]
      rw [hassoc, foldl_scale_rat]

/-- Exact acceptance-rate / total-mass equation for monadic composition in `Dist`. -/
theorem totalMass_bind_eq_expect (d : Dist α) (f : α → Dist β) :
    (d >>= f).totalMass = d.expect (fun a => (f a).totalMass) := by
  cases d with
  | mk entries =>
    simp only [Bind.bind, totalMass, expect]
    induction entries with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, p⟩
      simp only [List.flatMap_cons, List.foldl_cons, Rat.zero_add]
      rw [foldl_append_rat, ih,
          foldl_add_shift tl (fun e => e.2 * (f e.1).entries.foldl (fun acc x => acc + x.2) 0)
            (p * (f a).entries.foldl (fun acc x => acc + x.2) 0)]
      congr 1
      rw [foldl_map_rat, foldl_scale_rat]

theorem totalMass_bind (d : Dist α) (f : α → Dist β) (h : ∀ a, (f a).totalMass = 1) :
    (d >>= f).totalMass = d.totalMass := by
  rw [totalMass_bind_eq_expect]
  have h1 : d.expect (fun a => (f a).totalMass) = d.expect (fun _ => 1) := by
    simp only [expect]
    congr 1; funext acc e; rw [h e.1]
  rw [h1, expect_const, Rat.mul_one]

theorem expect_congr_mem (d : Dist α) {f g : α → Rat} (h : ∀ e ∈ d.entries, f e.1 = g e.1) :
    d.expect f = d.expect g := by
  cases d with
  | mk entries =>
    simp only [expect] at *
    induction entries with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.foldl_cons, Rat.zero_add]
      rw [h hd List.mem_cons_self,
          foldl_add_shift tl (fun e => e.2 * f e.1) (hd.2 * g hd.1),
          foldl_add_shift tl (fun e => e.2 * g e.1) (hd.2 * g hd.1),
          ih (fun e he => h e (List.mem_cons_of_mem _ he))]

theorem expect_congr (d : Dist α) {f g : α → Rat} (h : ∀ a, f a = g a) :
    d.expect f = d.expect g :=
  expect_congr_mem d (fun e _ => h e.1)

theorem expect_le_expect_mem (d : Dist α) (f g : α → Rat) (hnn : d.Nonneg)
    (hle : ∀ e ∈ d.entries, f e.1 ≤ g e.1) :
    d.expect f ≤ d.expect g := by
  cases d with
  | mk entries =>
    simp only [expect, Nonneg] at *
    induction entries with
    | nil => exact Rat.le_refl
    | cons hd tl ih =>
      rcases hd with ⟨a, p⟩
      simp only [List.foldl_cons, Rat.zero_add]
      rw [foldl_add_shift tl (fun e => e.2 * f e.1) (p * f a),
          foldl_add_shift tl (fun e => e.2 * g e.1) (p * g a)]
      have hp : (0 : Rat) ≤ p := hnn (a, p) List.mem_cons_self
      have hhead : p * f a ≤ p * g a :=
        Rat.mul_le_mul_of_nonneg_left (hle (a, p) List.mem_cons_self) hp
      have htail := ih (fun e he => hnn e (List.mem_cons_of_mem _ he))
        (fun e he => hle e (List.mem_cons_of_mem _ he))
      exact rat_add_le_add hhead htail

theorem expect_le_expect (d : Dist α) (f g : α → Rat) (hnn : d.Nonneg) (hle : ∀ a, f a ≤ g a) :
    d.expect f ≤ d.expect g :=
  expect_le_expect_mem d f g hnn (fun e _ => hle e.1)

theorem expect_nonneg (d : Dist α) (f : α → Rat) (hnn : d.Nonneg) (hf : ∀ a, (0 : Rat) ≤ f a) :
    (0 : Rat) ≤ d.expect f := by
  have h0 : d.expect (fun _ => 0) = 0 := by rw [expect_const, Rat.mul_zero]
  rw [← h0]
  exact expect_le_expect d (fun _ => 0) f hnn hf

theorem expect_le_totalMass (d : Dist α) (f : α → Rat) (hnn : d.Nonneg) (hle : ∀ a, f a ≤ 1) :
    d.expect f ≤ d.totalMass := by
  have h1 : d.expect (fun _ => 1) = d.totalMass := by rw [expect_const, Rat.mul_one]
  rw [← h1]
  exact expect_le_expect d f (fun _ => 1) hnn hle

/-- Sub-probability preservation: binding a sub-probability kernel never increases total mass. -/
theorem totalMass_bind_le (d : Dist α) (f : α → Dist β) (hnn : d.Nonneg)
    (h : ∀ a, (f a).totalMass ≤ 1) :
    (d >>= f).totalMass ≤ d.totalMass := by
  rw [totalMass_bind_eq_expect]
  exact expect_le_totalMass d (fun a => (f a).totalMass) hnn h

theorem nonneg_pure (a : α) : (pure a : Dist α).Nonneg := by
  intro e he
  simp only [pure, List.mem_singleton] at he
  subst he
  change (0 : Rat) ≤ 1
  decide

theorem nonneg_fail : (MonadChoice.fail : Dist α).Nonneg := by
  intro e he; cases he

theorem nonneg_chooseNat (lo hi : Nat) (h : lo ≤ hi) :
    (MonadChoice.chooseNat lo hi h : Dist _).Nonneg := by
  intro e he
  simp only [MonadChoice.chooseNat, rangeEntries, List.mem_map] at he
  rcases he with ⟨_, _, rfl⟩
  exact Rat.le_of_lt (rat_div_one_pos (hi - lo))

theorem nonneg_map (f : α → β) {d : Dist α} (h : d.Nonneg) : (f <$> d).Nonneg := by
  intro e he
  simp only [Functor.map, List.mem_map] at he
  rcases he with ⟨x, hx, rfl⟩
  exact h x hx

theorem nonneg_bind {d : Dist α} {f : α → Dist β} (hd : d.Nonneg) (hf : ∀ a, (f a).Nonneg) :
    (d >>= f).Nonneg := by
  intro e he
  simp only [Bind.bind, List.mem_flatMap, List.mem_map] at he
  rcases he with ⟨⟨a, p⟩, hap, ⟨b, q⟩, hbq, rfl⟩
  exact Rat.mul_nonneg (hd (a, p) hap) (hf a (b, q) hbq)

/-! ### Compression invariance proofs (`compress` preserves `totalMass`, `prob`, and `expect`) -/

private theorem addEntry_mass {α : Type} [BEq α] (a : α) (p : Rat) (xs : List (α × Rat)) :
    (addEntry a p xs).foldl (fun acc e => acc + e.2) 0 =
      xs.foldl (fun acc e => acc + e.2) 0 + p := by
  induction xs with
  | nil =>
    simp only [addEntry, List.foldl_nil, Rat.zero_add]
    split
    · rename_i hp
      have hp0 : p = 0 := beq_iff_eq.mp hp
      simp [hp0]
    · simp [Rat.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨b, q⟩
    simp only [addEntry, List.foldl_cons, Rat.zero_add]
    split
    · split
      · rename_i hs
        have hs0 : q + p = 0 := beq_iff_eq.mp hs
        rw [foldl_add_shift tl Prod.snd q, Rat.add_assoc, Rat.add_comm (tl.foldl _ 0) p,
            ← Rat.add_assoc, hs0, Rat.zero_add]
      · simp only [List.foldl_cons, Rat.zero_add]
        rw [foldl_add_shift tl Prod.snd (q + p), foldl_add_shift tl Prod.snd q,
            Rat.add_assoc, Rat.add_comm p, ← Rat.add_assoc]
    · simp only [List.foldl_cons, Rat.zero_add]
      rw [foldl_add_shift (addEntry a p tl) Prod.snd q, foldl_add_shift tl Prod.snd q, ih, Rat.add_assoc]

theorem totalMass_compress {α : Type} [BEq α] (d : Dist α) : d.compress.totalMass = d.totalMass := by
  cases d with
  | mk entries =>
    simp only [compress, totalMass]
    suffices ∀ (xs acc : List (α × Rat)),
        (xs.foldl (fun acc e => addEntry e.1 e.2 acc) acc).foldl (fun s e => s + e.2) 0 =
          acc.foldl (fun s e => s + e.2) 0 + xs.foldl (fun s e => s + e.2) 0 by
      simpa [Rat.zero_add] using this entries []
    intro xs
    induction xs with
    | nil => intro acc; simp [Rat.add_zero]
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, Rat.zero_add]
      rw [ih (addEntry hd.1 hd.2 acc), addEntry_mass,
          foldl_add_shift tl Prod.snd hd.2, Rat.add_assoc]

private theorem addEntry_prob {α : Type} [BEq α] [LawfulBEq α] (a target : α) (p : Rat)
    (xs : List (α × Rat)) :
    (addEntry a p xs).foldl (fun acc e => if e.1 == target then acc + e.2 else acc) 0 =
      xs.foldl (fun acc e => if e.1 == target then acc + e.2 else acc) 0 +
        if a == target then p else 0 := by
  have hshift : ∀ (ys : List (α × Rat)) (init : Rat),
      ys.foldl (fun acc e => if e.1 == target then acc + e.2 else acc) init =
        init + ys.foldl (fun acc e => if e.1 == target then acc + e.2 else acc) 0 := by
    intro ys init
    have hfn : (fun acc (e : α × Rat) => if e.1 == target then acc + e.2 else acc) =
        (fun acc (e : α × Rat) => acc + if e.1 == target then e.2 else 0) := by
      funext acc e; split <;> simp [Rat.add_zero]
    rw [hfn]
    exact foldl_add_shift ys (fun e => if e.1 == target then e.2 else 0) init
  induction xs with
  | nil =>
    simp only [addEntry, List.foldl_nil, Rat.zero_add]
    split
    · rename_i hp
      have hp0 : p = 0 := beq_iff_eq.mp hp
      subst hp0
      simp
    · simp only [List.foldl_cons, List.foldl_nil, Rat.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨b, q⟩
    simp only [addEntry]
    by_cases hba : (b == a) = true
    · have hbeq : b = a := eq_of_beq hba
      subst hbeq
      simp only [hba, ↓reduceIte]
      by_cases hat : (b == target) = true
      · simp only [List.foldl_cons, hat, ↓reduceIte, Rat.zero_add]
        split
        · rename_i hs
          have hs0 : q + p = 0 := beq_iff_eq.mp hs
          rw [hshift tl q, Rat.add_assoc, Rat.add_comm _ p, ← Rat.add_assoc, hs0, Rat.zero_add]
        · simp only [List.foldl_cons, hat, ↓reduceIte, Rat.zero_add]
          rw [hshift tl (q + p), hshift tl q, Rat.add_assoc, Rat.add_comm p, ← Rat.add_assoc]
      · have hbf : (b == target) = false := Bool.eq_false_iff.mpr hat
        simp only [List.foldl_cons, hbf, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
        split
        · rfl
        · simp [List.foldl_cons, hbf]
    · have hbf : (b == a) = false := Bool.eq_false_iff.mpr hba
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
      by_cases hbt : (b == target) = true
      · simp only [hbt, ↓reduceIte, Rat.zero_add]
        rw [hshift (addEntry a p tl) q, hshift tl q, ih, Rat.add_assoc]
      · have hbtf : (b == target) = false := Bool.eq_false_iff.mpr hbt
        simp only [hbtf, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem prob_compress {α : Type} [BEq α] [LawfulBEq α] (d : Dist α) (target : α) :
    d.compress.prob target = d.prob target := by
  cases d with
  | mk entries =>
    simp only [compress, prob]
    have hshift : ∀ (ys : List (α × Rat)) (init : Rat),
        ys.foldl (fun acc e => if e.1 == target then acc + e.2 else acc) init =
          init + ys.foldl (fun acc e => if e.1 == target then acc + e.2 else acc) 0 := by
      intro ys init
      have hfn : (fun acc (e : α × Rat) => if e.1 == target then acc + e.2 else acc) =
          (fun acc (e : α × Rat) => acc + if e.1 == target then e.2 else 0) := by
        funext acc e; split <;> simp [Rat.add_zero]
      rw [hfn]
      exact foldl_add_shift ys (fun e => if e.1 == target then e.2 else 0) init
    suffices ∀ (xs acc : List (α × Rat)),
        (xs.foldl (fun acc e => addEntry e.1 e.2 acc) acc).foldl
            (fun s e => if e.1 == target then s + e.2 else s) 0 =
          acc.foldl (fun s e => if e.1 == target then s + e.2 else s) 0 +
            xs.foldl (fun s e => if e.1 == target then s + e.2 else s) 0 by
      simpa [Rat.zero_add] using this entries []
    intro xs
    induction xs with
    | nil => intro acc; simp [Rat.add_zero]
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (addEntry hd.1 hd.2 acc), addEntry_prob]
      by_cases hht : (hd.1 == target) = true
      · simp only [hht, ↓reduceIte, Rat.zero_add]
        rw [hshift tl hd.2, Rat.add_assoc]
      · have hhtf : (hd.1 == target) = false := Bool.eq_false_iff.mpr hht
        simp only [hhtf, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]

private theorem addEntry_expect {α : Type} [BEq α] [LawfulBEq α] (a : α) (p : Rat)
    (xs : List (α × Rat)) (f : α → Rat) :
    (addEntry a p xs).foldl (fun acc e => acc + e.2 * f e.1) 0 =
      xs.foldl (fun acc e => acc + e.2 * f e.1) 0 + p * f a := by
  induction xs with
  | nil =>
    simp only [addEntry, List.foldl_nil, Rat.zero_add]
    split
    · rename_i hp
      have hp0 : p = 0 := beq_iff_eq.mp hp
      simp [hp0, Rat.zero_mul]
    · simp [Rat.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨b, q⟩
    simp only [addEntry]
    by_cases hba : (b == a) = true
    · have hbeq : b = a := eq_of_beq hba
      subst hbeq
      simp only [hba, ↓reduceIte, List.foldl_cons, Rat.zero_add]
      split
      · rename_i hs
        have hs0 : q + p = 0 := beq_iff_eq.mp hs
        rw [foldl_add_shift tl (fun e => e.2 * f e.1) (q * f b), Rat.add_assoc,
            Rat.add_comm _ (p * f b), ← Rat.add_assoc, ← Rat.add_mul, hs0, Rat.zero_mul, Rat.zero_add]
      · simp only [List.foldl_cons, Rat.zero_add]
        rw [foldl_add_shift tl (fun e => e.2 * f e.1) ((q + p) * f b),
            foldl_add_shift tl (fun e => e.2 * f e.1) (q * f b),
            Rat.add_mul, Rat.add_assoc, Rat.add_comm (p * f b), ← Rat.add_assoc]
    · have hbf : (b == a) = false := Bool.eq_false_iff.mpr hba
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, Rat.zero_add]
      rw [foldl_add_shift (addEntry a p tl) (fun e => e.2 * f e.1) (q * f b),
          foldl_add_shift tl (fun e => e.2 * f e.1) (q * f b), ih, Rat.add_assoc]

theorem expect_compress {α : Type} [BEq α] [LawfulBEq α] (d : Dist α) (f : α → Rat) :
    d.compress.expect f = d.expect f := by
  cases d with
  | mk entries =>
    simp only [compress, expect]
    suffices ∀ (xs acc : List (α × Rat)),
        (xs.foldl (fun acc e => addEntry e.1 e.2 acc) acc).foldl (fun s e => s + e.2 * f e.1) 0 =
          acc.foldl (fun s e => s + e.2 * f e.1) 0 + xs.foldl (fun s e => s + e.2 * f e.1) 0 by
      simpa [Rat.zero_add] using this entries []
    intro xs
    induction xs with
    | nil => intro acc; simp [Rat.add_zero]
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, Rat.zero_add]
      rw [ih (addEntry hd.1 hd.2 acc), addEntry_expect,
          foldl_add_shift tl (fun e => e.2 * f e.1) (hd.2 * f hd.1), Rat.add_assoc]

/-! ### Combinator mass theorems & Support–Dist bridge -/

theorem prob_chooseBool_true : (Choice.chooseBool : Dist Bool).prob true = 1 / 2 := by
  simp [Choice.chooseBool, prob, MonadChoice.chooseNat, rangeEntries, bind, pure,
    List.finRange, List.ofFn, Fin.foldr_succ, Fin.foldr_zero, Rat.zero_add, Rat.mul_one]

theorem prob_chooseBool_false : (Choice.chooseBool : Dist Bool).prob false = 1 / 2 := by
  simp [Choice.chooseBool, prob, MonadChoice.chooseNat, rangeEntries, bind, pure,
    List.finRange, List.ofFn, Fin.foldr_succ, Fin.foldr_zero, Rat.zero_add, Rat.mul_one]

theorem totalMass_chooseBool : (Choice.chooseBool : Dist Bool).totalMass = 1 := by
  unfold Choice.chooseBool
  rw [totalMass_bind _ _ (fun _ => totalMass_pure _), totalMass_chooseNat]

theorem totalMass_chooseFin (n : Nat) (h : 0 < n) : (Choice.chooseFin n h : Dist (Fin n)).totalMass = 1 := by
  unfold Choice.chooseFin
  rw [totalMass_bind _ _ (fun _ => totalMass_pure _), totalMass_chooseNat]

theorem totalMass_elements (xs : List α) (h : xs ≠ []) : (Choice.elements xs h : Dist α).totalMass = 1 := by
  unfold Choice.elements
  rw [totalMass_bind _ _ (fun _ => totalMass_pure _), totalMass_chooseFin]

theorem totalMass_guard (c : Bool) : (Choice.guard c : Dist Unit).totalMass = if c then 1 else 0 := by
  cases c <;> simp [Choice.guard, totalMass_pure, totalMass_fail]

/-- Exact acceptance probability of `Choice.filter p g`. -/
theorem totalMass_filter (p : α → Bool) (g : Dist α) :
    (Choice.filter p g : Dist α).totalMass = g.expect (fun a => if p a then 1 else 0) := by
  unfold Choice.filter
  rw [totalMass_bind_eq_expect]
  simp only [expect]
  congr 1; funext acc e
  cases hp : p e.1 <;> simp [Choice.guard, totalMass_bind_eq_expect, totalMass_pure, expect_pure, expect_fail]

theorem totalMass_oneOf (gs : List (Dist α)) (h : gs ≠ []) (hm : ∀ g ∈ gs, g.totalMass = 1) :
    (Choice.oneOf gs h : Dist α).totalMass = 1 := by
  unfold Choice.oneOf Choice.elements
  rw [totalMass_bind_eq_expect]
  have h1 : (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) >>= fun idx => pure gs[idx] : Dist (Dist α)).expect
      (fun g => g.totalMass) =
      (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) : Dist _).expect (fun _ => 1) := by
    rw [expect_bind]
    simp only [expect_pure]
    simp only [expect]
    congr 1; funext acc e
    rw [hm gs[e.1] (List.getElem_mem e.1.isLt)]
  rw [h1, expect_const, totalMass_chooseFin, Rat.one_mul]

private theorem totalMass_pickWeighted (gs : List (Nat × Dist α)) (idx : Nat)
    (hlt : idx < (gs.map Prod.fst).sum) (hm : ∀ p ∈ gs, 0 < p.1 → p.2.totalMass = 1) :
    (Choice.pickWeighted gs idx).totalMass = 1 := by
  induction gs generalizing idx with
  | nil => simp at hlt
  | cons hd tl ih =>
    rcases hd with ⟨w, g⟩
    simp only [List.map_cons, List.sum_cons] at hlt
    simp only [Choice.pickWeighted]
    split
    · rename_i hidx
      exact hm (w, g) List.mem_cons_self (by omega)
    · rename_i hnot
      exact ih (idx - w) (by omega) (fun p hp => hm p (List.mem_cons_of_mem _ hp))

theorem totalMass_frequency (gs : List (Nat × Dist α)) (h : ∃ p ∈ gs, 0 < p.1)
    (hm : ∀ p ∈ gs, 0 < p.1 → p.2.totalMass = 1) :
    (Choice.frequency gs h : Dist α).totalMass = 1 := by
  have hpos : 0 < (gs.map Prod.fst).sum := Choice.list_sum_weights_pos h
  unfold Choice.frequency
  dsimp only
  rw [totalMass_bind (MonadChoice.chooseNat 0 ((gs.map Prod.fst).sum - 1) (Nat.zero_le _))
      (fun idx => Choice.pickWeighted gs idx.val)
      (fun idx => totalMass_pickWeighted gs idx.val (by have := idx.property.2; omega) hm)]
  exact totalMass_chooseNat 0 _ (Nat.zero_le _)

theorem totalMass_frequencyTuned (θ : Tuning) (offset depth : Nat)
    (gs : List (Dist α)) (h : gs ≠ []) (hm : ∀ g ∈ gs, g.totalMass = 1) :
    (Choice.frequencyTuned θ offset depth gs h : Dist α).totalMass = 1 := by
  unfold Choice.frequencyTuned
  apply totalMass_frequency
  intro p hp _
  simp only [Choice.tunedBranches, List.mem_map] at hp
  rcases hp with ⟨⟨g, i⟩, hzip, rfl⟩
  rw [List.mem_zipIdx_iff_getElem?] at hzip
  simp only [List.getElem?_eq_some_iff] at hzip
  obtain ⟨hlt, rfl⟩ := hzip
  exact hm gs[i] (List.getElem_mem hlt)

theorem totalMass_frequencyAt (θ : Tuning) (site : Tuning.Site) (depth : Nat)
    (gs : List (Dist α)) (h : gs ≠ []) (hm : ∀ g ∈ gs, g.totalMass = 1) :
    (Choice.frequencyAt θ site depth gs h : Dist α).totalMass = 1 :=
  totalMass_frequencyTuned θ site.offset depth gs h hm

theorem totalMass_optionOf (g : Dist α) (hm : g.totalMass = 1) :
    (Choice.optionOf g : Dist (Option α)).totalMass = 1 := by
  unfold Choice.optionOf
  apply totalMass_oneOf
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact totalMass_pure none
  · rw [totalMass_map, hm]

theorem totalMass_replicateM (n : Nat) (g : Dist α) (hm : g.totalMass = 1) :
    (Choice.replicateM n g : Dist (List α)).totalMass = 1 := by
  induction n with
  | zero => exact totalMass_pure []
  | succ n ih =>
    simp only [Choice.replicateM]
    rw [totalMass_bind _ _ (fun _ => (totalMass_bind _ _ (fun _ => totalMass_pure _)).trans ih), hm]

theorem totalMass_listOf (maxLen : Nat) (g : Dist α) (hm : g.totalMass = 1) :
    (Choice.listOf maxLen g : Dist (List α)).totalMass = 1 := by
  unfold Choice.listOf
  rw [totalMass_bind (MonadChoice.chooseNat 0 maxLen (Nat.zero_le _))
      (fun len => Choice.replicateM len.val g) (fun len => totalMass_replicateM len.val g hm)]
  exact totalMass_chooseNat 0 maxLen (Nat.zero_le _)

theorem totalMass_swarmFilterWith (anchor idx : Nat) (xs : List α) :
    (Choice.swarmFilterWith anchor idx xs : Dist _).totalMass = 1 := by
  induction xs generalizing idx with
  | nil => exact totalMass_pure _
  | cons x rest ih =>
    unfold Choice.swarmFilterWith
    by_cases hEq : idx = anchor
    · simp only [hEq, ↓reduceDIte]
      rw [totalMass_bind _ _ (fun _ => totalMass_pure _)]
      exact ih (idx + 1)
    · simp only [hEq, ↓reduceDIte]
      rw [totalMass_bind (Choice.chooseBool : Dist Bool) _ (fun keep => by
        rw [totalMass_bind _ _ (fun _ => by split <;> exact totalMass_pure _)]
        exact ih (idx + 1))]
      exact totalMass_chooseBool

theorem totalMass_swarmSubset (xs : List α) (h : xs ≠ []) :
    (Choice.swarmSubset xs h : Dist _).totalMass = 1 := by
  unfold Choice.swarmSubset
  rw [totalMass_bind _ _ (fun anchor => by
    rw [totalMass_bind _ _ (fun _ => totalMass_pure _)]
    exact totalMass_swarmFilterWith anchor.val 0 xs)]
  exact totalMass_chooseFin xs.length (List.length_pos_iff.mpr h)

theorem totalMass_swarmWith (gs : List (Dist α)) (h : gs ≠ []) (body : Dist α → Dist β)
    (hb : ∀ sub (hs : sub ≠ []), (∀ g ∈ sub, g ∈ gs) → (body (Choice.oneOf sub hs)).totalMass = 1) :
    (Choice.swarmWith gs h body : Dist β).totalMass = 1 := by
  unfold Choice.swarmWith
  rw [totalMass_bind (Choice.swarmSubset gs h : Dist _) _
      (fun active => hb active.val active.property.1 active.property.2)]
  exact totalMass_swarmSubset gs h

theorem totalMass_swarmOneOf (gs : List (Dist α)) (h : gs ≠ []) (hm : ∀ g ∈ gs, g.totalMass = 1) :
    (Choice.swarmOneOf gs h : Dist α).totalMass = 1 :=
  totalMass_swarmWith gs h id (fun sub hs hsub =>
    totalMass_oneOf sub hs (fun g hg => hm g (hsub g hg)))

theorem totalMass_swarmReplicateM (n : Nat) (gs : List (Dist α)) (h : gs ≠ [])
    (hm : ∀ g ∈ gs, g.totalMass = 1) :
    (Choice.swarmReplicateM n gs h : Dist (List α)).totalMass = 1 :=
  totalMass_swarmWith gs h (Choice.replicateM n) (fun sub hs hsub =>
    totalMass_replicateM n _ (totalMass_oneOf sub hs (fun g hg => hm g (hsub g hg))))

theorem totalMass_swarmList (maxLen : Nat) (gs : List (Dist α)) (h : gs ≠ [])
    (hm : ∀ g ∈ gs, g.totalMass = 1) :
    (Choice.swarmList maxLen gs h : Dist (List α)).totalMass = 1 :=
  totalMass_swarmWith gs h (Choice.listOf maxLen) (fun sub hs hsub =>
    totalMass_listOf maxLen _ (totalMass_oneOf sub hs (fun g hg => hm g (hsub g hg))))

theorem totalMass_swarmWithTuned (θ : Tuning) (offset depth : Nat)
    (gs : List (Dist α)) (h : gs ≠ []) (body : Dist α → Dist β)
    (hb : ∀ (sub : List (Nat × Dist α)) (hp : ∃ p ∈ sub, 0 < p.1),
      (∀ p ∈ sub, p.2 ∈ gs) → (body (Choice.frequency sub hp)).totalMass = 1) :
    (Choice.swarmWithTuned θ offset depth gs h body : Dist β).totalMass = 1 := by
  unfold Choice.swarmWithTuned
  dsimp only
  have hne : Choice.tunedBranches θ offset depth gs ≠ [] := by
    cases gs with
    | nil => contradiction
    | cons _ _ => simp [Choice.tunedBranches]
  rw [totalMass_bind _ _ (fun active => by
    apply hb
    intro p hp
    have hmem := active.property.2 p hp
    simp only [Choice.tunedBranches, List.mem_map] at hmem
    rcases hmem with ⟨⟨g', i⟩, hzip, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hzip
    simp only [List.getElem?_eq_some_iff] at hzip
    obtain ⟨hlt, rfl⟩ := hzip
    exact List.getElem_mem hlt)]
  exact totalMass_swarmSubset _ hne

/-! ### Exact Probabilities & Uniformity Laws (`IsUniform`) -/

private theorem prob_eq_expect_indicator [BEq α] (d : Dist α) (target : α) :
    d.prob target = d.expect (fun a => if a == target then 1 else 0) := by
  cases d with
  | mk entries =>
    simp only [prob, expect]
    congr 1; funext acc e
    split <;> simp [Rat.mul_one, Rat.mul_zero, Rat.add_zero]

theorem prob_nonneg [BEq α] {d : Dist α} (h : d.Nonneg) (a : α) : (0 : Rat) ≤ d.prob a := by
  rw [prob_eq_expect_indicator]
  exact expect_nonneg d _ h (fun x => by split <;> decide)

theorem prob_pure [BEq α] (a target : α) :
    (pure a : Dist α).prob target = if a == target then 1 else 0 := by
  rw [prob_eq_expect_indicator, expect_pure]

theorem prob_map_inj [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (d : Dist α) (a : α) :
    (f <$> d).prob (f a) = d.prob a := by
  rw [prob_eq_expect_indicator, expect_map, prob_eq_expect_indicator]
  apply expect_congr
  intro x
  by_cases h : x = a
  · subst h; simp
  · have hne : f x ≠ f a := fun heq => h (hinj heq)
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem prob_map_eq_zero_of_no_preimage [BEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (d : Dist α) (b : β) (hnone : ∀ a, f a ≠ b) :
    (f <$> d).prob b = 0 := by
  rw [prob_eq_expect_indicator, expect_map]
  have hz : d.expect (fun a => if (f a == b) = true then (1 : Rat) else 0) = d.expect (fun _ => 0) :=
    expect_congr d (fun a => by simp [beq_false_of_ne (hnone a)])
  rw [hz, expect_const, Rat.mul_zero]

private theorem exists_preimage_of_prob_map_pos [BEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (d : Dist α) (b : β) (hpos : (0 : Rat) < (f <$> d).prob b) :
    ∃ a, f a = b := by
  cases d with
  | mk entries =>
    simp only [Functor.map, prob] at hpos
    induction entries with
    | nil =>
      simp only [List.map_nil, List.foldl_nil] at hpos
      exact absurd hpos Rat.lt_irrefl
    | cons hd tl ih =>
      rcases hd with ⟨a, p⟩
      simp only [List.map_cons, List.foldl_cons] at hpos
      by_cases hfa : (f a == b) = true
      · exact ⟨a, eq_of_beq hfa⟩
      · have hfaf : (f a == b) = false := Bool.eq_false_iff.mpr hfa
        simp only [hfaf, Bool.false_eq_true, ↓reduceIte] at hpos
        exact ih hpos

theorem isUniform_pure [BEq α] [LawfulBEq α] (a : α) : (pure a : Dist α).IsUniform := by
  refine ⟨totalMass_pure a, fun x => by rw [prob_pure]; split <;> decide, fun x y hx hy => ?_⟩
  rw [prob_pure] at hx
  rw [prob_pure] at hy
  rw [prob_pure, prob_pure]
  by_cases hax : (a == x) = true
  · by_cases hay : (a == y) = true
    · simp [hax, hay]
    · have hayf : (a == y) = false := Bool.eq_false_iff.mpr hay
      simp only [hayf, Bool.false_eq_true, ↓reduceIte] at hy
      exact absurd hy Rat.lt_irrefl
  · have haxf : (a == x) = false := Bool.eq_false_iff.mpr hax
    simp only [haxf, Bool.false_eq_true, ↓reduceIte] at hx
    exact absurd hx Rat.lt_irrefl

theorem isUniform_map_inj [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (d : Dist α) (hu : d.IsUniform) :
    (f <$> d).IsUniform := by
  refine ⟨(totalMass_map f d).trans hu.1, fun b => ?_, fun b₁ b₂ h₁ h₂ => ?_⟩
  · by_cases hpre : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := hpre
      rw [prob_map_inj f hinj d a]
      exact hu.2.1 a
    · have hnone : ∀ a, f a ≠ b := fun a ha => hpre ⟨a, ha⟩
      rw [prob_map_eq_zero_of_no_preimage f d b hnone]
      exact Rat.le_refl
  · obtain ⟨a₁, rfl⟩ := exists_preimage_of_prob_map_pos f d b₁ h₁
    obtain ⟨a₂, rfl⟩ := exists_preimage_of_prob_map_pos f d b₂ h₂
    rw [prob_map_inj f hinj d a₁] at h₁ ⊢
    rw [prob_map_inj f hinj d a₂] at h₂ ⊢
    exact hu.2.2 a₁ a₂ h₁ h₂

theorem isUniform_compress [BEq α] [LawfulBEq α] (d : Dist α) :
    d.compress.IsUniform ↔ d.IsUniform := by
  simp only [IsUniform, totalMass_compress, prob_compress]

private theorem foldl_prob_nodup {α β : Type} [BEq α] [LawfulBEq α] (xs : List β) (f : β → α) (w : Rat)
    (target : α) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (hnodup : xs.Nodup) :
    (xs.map fun b => (f b, w)).foldl (fun acc e => if e.1 == target then acc + e.2 else acc) 0 =
      if xs.any (fun b => f b == target) then w else 0 := by
  have hshift : ∀ (ys : List (α × Rat)) (init : Rat),
      ys.foldl (fun acc e => if e.1 == target then acc + e.2 else acc) init =
        init + ys.foldl (fun acc e => if e.1 == target then acc + e.2 else acc) 0 := by
    intro ys init
    have hfn : (fun acc (e : α × Rat) => if e.1 == target then acc + e.2 else acc) =
        (fun acc (e : α × Rat) => acc + if e.1 == target then e.2 else 0) := by
      funext acc e; split <;> simp [Rat.add_zero]
    rw [hfn]
    exact foldl_add_shift ys (fun e => if e.1 == target then e.2 else 0) init
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hnotmem, htl_nodup⟩ := hnodup
    have htl_inj : ∀ x ∈ tl, ∀ y ∈ tl, f x = f y → x = y :=
      fun x hx y hy h => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h
    simp only [List.map_cons, List.foldl_cons, List.any_cons]
    by_cases hhd : f hd = target
    · have hbeq : (f hd == target) = true := beq_iff_eq.mpr hhd
      have hno_tl : tl.any (fun b => f b == target) = false := by
        cases h : tl.any (fun b => f b == target)
        · rfl
        · rw [List.any_eq_true] at h
          rcases h with ⟨b, hb, hfb⟩
          have heq : b = hd :=
            hinj b (List.mem_cons_of_mem _ hb) hd List.mem_cons_self ((eq_of_beq hfb).trans hhd.symm)
          exact absurd (heq ▸ hb) hnotmem
      simp only [hbeq, Bool.true_or, ↓reduceIte, Rat.zero_add]
      rw [hshift, ih htl_inj htl_nodup, hno_tl]
      simp [Rat.add_zero]
    · have hbeq : (f hd == target) = false := beq_false_of_ne hhd
      simp only [hbeq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact ih htl_inj htl_nodup

theorem prob_chooseNat (lo hi : Nat) (h : lo ≤ hi) (x : {n : Nat // lo ≤ n ∧ n ≤ hi}) :
    (MonadChoice.chooseNat lo hi h : Dist _).prob x = 1 / ((hi - lo + 1 : Nat) : Rat) := by
  simp only [MonadChoice.chooseNat, prob, rangeEntries]
  let f : Fin (hi - lo + 1) → {n : Nat // lo ≤ n ∧ n ≤ hi} :=
    fun i => ⟨lo + i.val, by omega, by have := i.isLt; omega⟩
  have hinj : ∀ i ∈ List.finRange (hi - lo + 1), ∀ j ∈ List.finRange (hi - lo + 1),
      f i = f j → i = j := by
    intro i _ j _ heq
    have hval : lo + i.val = lo + j.val := congrArg Subtype.val heq
    exact Fin.ext (by omega)
  change ((List.finRange (hi - lo + 1)).map fun b => (f b, (1 : Rat) / ((hi - lo + 1 : Nat) : Rat))).foldl
      (fun acc e => if e.1 == x then acc + e.2 else acc) 0 = _
  rw [foldl_prob_nodup (List.finRange (hi - lo + 1)) f ((1 : Rat) / ((hi - lo + 1 : Nat) : Rat)) x hinj
      (List.nodup_finRange _)]
  have hany : (List.finRange (hi - lo + 1)).any (fun b => f b == x) = true := by
    rw [List.any_eq_true]
    refine ⟨⟨x.val - lo, by have := x.property.1; have := x.property.2; omega⟩, List.mem_finRange _, ?_⟩
    rw [beq_iff_eq]
    apply Subtype.ext
    dsimp only [f]
    have := x.property.1
    omega
  rw [hany]
  simp

theorem isUniform_chooseNat (lo hi : Nat) (h : lo ≤ hi) :
    (MonadChoice.chooseNat lo hi h : Dist _).IsUniform := by
  refine ⟨totalMass_chooseNat lo hi h, fun a => by
      rw [prob_chooseNat]; exact Rat.le_of_lt (rat_div_one_pos _),
    fun a b _ _ => by rw [prob_chooseNat, prob_chooseNat]⟩

theorem isUniform_chooseBool : (Choice.chooseBool : Dist Bool).IsUniform := by
  refine ⟨totalMass_chooseBool, fun a => by
      cases a <;> simp only [prob_chooseBool_true, prob_chooseBool_false] <;>
        exact Rat.le_of_lt (rat_div_one_pos 1),
    fun a b _ _ => by cases a <;> cases b <;> simp [prob_chooseBool_true, prob_chooseBool_false]⟩

private theorem bind_pure_eq_map (d : Dist α) (f : α → β) :
    (d >>= fun a => pure (f a)) = (f <$> d) := by
  cases d with
  | mk entries =>
    simp only [Bind.bind, Functor.map, pure]
    congr 1
    induction entries with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, p⟩
      rw [List.flatMap_cons, List.map_cons, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, Rat.mul_one, ih]

theorem prob_chooseFin (n : Nat) (h : 0 < n) (i : Fin n) :
    (Choice.chooseFin n h : Dist (Fin n)).prob i = 1 / (n : Rat) := by
  unfold Choice.chooseFin
  rw [bind_pure_eq_map]
  have hinj : Function.Injective (fun x : {x : Nat // 0 ≤ x ∧ x ≤ n - 1} =>
      (⟨x.val, by have := x.property.2; omega⟩ : Fin n)) := by
    intro a b heq
    exact Subtype.ext (congrArg Fin.val heq)
  let x : {x : Nat // 0 ≤ x ∧ x ≤ n - 1} := ⟨i.val, Nat.zero_le _, by have := i.isLt; omega⟩
  have hfx : (⟨x.val, by have := x.property.2; omega⟩ : Fin n) = i := Fin.ext rfl
  rw [← hfx, prob_map_inj _ hinj _ x, prob_chooseNat]
  have hlen : n - 1 - 0 + 1 = n := by omega
  rw [hlen]

theorem isUniform_chooseFin (n : Nat) (h : 0 < n) :
    (Choice.chooseFin n h : Dist (Fin n)).IsUniform := by
  refine ⟨totalMass_chooseFin n h, fun a => by
      rw [prob_chooseFin]
      have hn : n = (n - 1) + 1 := by omega
      rw [hn]
      exact Rat.le_of_lt (rat_div_one_pos (n - 1)),
    fun a b _ _ => by rw [prob_chooseFin, prob_chooseFin]⟩

private theorem nodup_getElem_inj {xs : List α} (h : xs.Nodup) {i j : Fin xs.length}
    (heq : xs[i] = xs[j]) : i = j := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons hd tl ih =>
    rw [List.nodup_cons] at h
    obtain ⟨hnotmem, htl⟩ := h
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    cases iv with
    | zero =>
      cases jv with
      | zero => rfl
      | succ j' =>
        simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hnotmem
    | succ i' =>
      cases jv with
      | zero =>
        simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hnotmem
      | succ j' =>
        simp only [Fin.getElem_fin, List.getElem_cons_succ] at heq
        have hsub : (⟨i', Nat.lt_of_succ_lt_succ hi⟩ : Fin tl.length) = ⟨j', Nat.lt_of_succ_lt_succ hj⟩ :=
          ih htl heq
        exact Fin.ext (congrArg (·.val + 1) hsub)

theorem prob_elements_of_nodup [BEq α] [LawfulBEq α] (xs : List α) (h : xs ≠ [])
    (hnodup : xs.Nodup) {x : α} (hx : x ∈ xs) :
    (Choice.elements xs h : Dist α).prob x = 1 / (xs.length : Rat) := by
  unfold Choice.elements
  rw [bind_pure_eq_map]
  have hinj : Function.Injective (fun idx : Fin xs.length => xs[idx]) :=
    fun _ _ heq => nodup_getElem_inj hnodup heq
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have h1 := prob_map_inj (fun idx : Fin xs.length => xs[idx]) hinj
    (Choice.chooseFin xs.length (List.length_pos_iff.mpr h) : Dist (Fin xs.length)) ⟨k, hk⟩
  exact h1.trans (prob_chooseFin xs.length (List.length_pos_iff.mpr h) ⟨k, hk⟩)

theorem isUniform_elements [BEq α] [LawfulBEq α] (xs : List α) (h : xs ≠ []) (hnodup : xs.Nodup) :
    (Choice.elements xs h : Dist α).IsUniform := by
  unfold Choice.elements
  rw [bind_pure_eq_map]
  have hinj : Function.Injective (fun idx : Fin xs.length => xs[idx]) :=
    fun _ _ heq => nodup_getElem_inj hnodup heq
  exact isUniform_map_inj _ hinj _ (isUniform_chooseFin xs.length (List.length_pos_iff.mpr h))

theorem nonneg_chooseBool : (Choice.chooseBool : Dist Bool).Nonneg :=
  nonneg_bind (nonneg_chooseNat 0 1 (Nat.zero_le 1)) (fun _ => nonneg_pure _)

theorem nonneg_chooseFin (n : Nat) (h : 0 < n) : (Choice.chooseFin n h : Dist (Fin n)).Nonneg :=
  nonneg_bind (nonneg_chooseNat 0 (n - 1) (Nat.zero_le _)) (fun _ => nonneg_pure _)

theorem nonneg_elements (xs : List α) (h : xs ≠ []) : (Choice.elements xs h : Dist α).Nonneg :=
  nonneg_bind (nonneg_chooseFin xs.length (List.length_pos_iff.mpr h)) (fun _ => nonneg_pure _)

theorem toSupport_pure (a x : α) :
    (pure a : Dist α).toSupport.pred x ↔ (pure a : Support α).pred x := by
  simp only [toSupport, pure, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨p, ⟨rfl, _⟩, _⟩; rfl
  · rintro rfl; exact ⟨1, ⟨rfl, rfl⟩, by decide⟩

theorem toSupport_fail (x : α) :
    (MonadChoice.fail : Dist α).toSupport.pred x ↔ False := by
  simp [toSupport, MonadChoice.fail]

theorem toSupport_chooseNat (lo hi : Nat) (h : lo ≤ hi) (x : {n : Nat // lo ≤ n ∧ n ≤ hi}) :
    (MonadChoice.chooseNat lo hi h : Dist _).toSupport.pred x ↔ True := by
  simp only [toSupport, MonadChoice.chooseNat, rangeEntries, List.mem_map, iff_true]
  refine ⟨(1 : Rat) / ((hi - lo + 1 : Nat) : Rat), ?_, rat_div_one_pos (hi - lo)⟩
  refine ⟨⟨x.val - lo, by have := x.property.1; have := x.property.2; omega⟩,
    List.mem_finRange _, ?_⟩
  ext
  · simp; have := x.property.1; omega
  · rfl

theorem toSupport_map (f : α → β) (d : Dist α) (y : β) :
    (f <$> d : Dist β).toSupport.pred y ↔ (f <$> d.toSupport).pred y := by
  simp only [toSupport, Functor.map, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨p, ⟨⟨a, q⟩, haq, rfl, rfl⟩, hp⟩
    exact ⟨a, ⟨q, haq, hp⟩, rfl⟩
  · rintro ⟨a, ⟨p, hap, hp⟩, rfl⟩
    exact ⟨p, ⟨(a, p), hap, rfl, rfl⟩, hp⟩

theorem toSupport_bind (d : Dist α) (f : α → Dist β) (hd : d.Nonneg) (hf : ∀ a, (f a).Nonneg) (b : β) :
    (d >>= f : Dist β).toSupport.pred b ↔ (d.toSupport >>= fun a => (f a).toSupport).pred b := by
  simp only [toSupport, Bind.bind, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨r, ⟨⟨a, p⟩, hap, ⟨b', q⟩, hbq, rfl, rfl⟩, hpos⟩
    have hp0 : (0 : Rat) ≤ p := hd (a, p) hap
    have hq0 : (0 : Rat) ≤ q := hf a (b', q) hbq
    have hp : (0 : Rat) < p := by
      cases Rat.le_iff_lt_or_eq.mp hp0 with
      | inl hlt => exact hlt
      | inr heq =>
        rw [← heq, Rat.zero_mul] at hpos
        exact absurd hpos Rat.lt_irrefl
    have hq : (0 : Rat) < q := by
      cases Rat.le_iff_lt_or_eq.mp hq0 with
      | inl hlt => exact hlt
      | inr heq =>
        rw [← heq, Rat.mul_zero] at hpos
        exact absurd hpos Rat.lt_irrefl
    exact ⟨a, ⟨p, hap, hp⟩, ⟨q, hbq, hq⟩⟩
  · rintro ⟨a, ⟨p, hap, hp⟩, ⟨q, hbq, hq⟩⟩
    exact ⟨p * q, ⟨(a, p), hap, (b, q), hbq, rfl, rfl⟩, Rat.mul_pos hp hq⟩

end Dist

/-- Exact choice-cost distribution: tracks `(value, randomChoicesMade)` with rational weights. -/
structure CostDist (α : Type) where
  dist : Dist (α × Nat)
  deriving Repr

namespace CostDist

def totalMass (d : CostDist α) : Rat := d.dist.totalMass
def expectedChoices (d : CostDist α) : Rat := d.dist.expect fun p => (p.2 : Rat)
def maxChoices (d : CostDist α) : Nat := d.dist.entries.foldl (fun acc e => max acc e.1.2) 0
def dropCost (d : CostDist α) : Dist α := Prod.fst <$> d.dist

/-- Expected random-choice cost of `d` is bounded above by `bound`. -/
def IsCostBounded (d : CostDist α) (bound : Rat) : Prop :=
  d.expectedChoices ≤ bound

/-- Worst-case random-choice count of `d` is bounded above by `bound`. -/
def IsMaxCostBounded (d : CostDist α) (bound : Nat) : Prop :=
  d.maxChoices ≤ bound

/-- Every entry in `d` has non-negative rational mass. -/
def Nonneg (d : CostDist α) : Prop := d.dist.Nonneg

instance : Monad CostDist where
  pure a := ⟨pure (a, 0)⟩
  bind d f := ⟨d.dist >>= fun (a, c₁) => (fun (b, c₂) => (b, c₁ + c₂)) <$> (f a).dist⟩
  map f d := ⟨(fun (a, c) => (f a, c)) <$> d.dist⟩

instance : MonadChoice CostDist where
  chooseNat lo hi h := ⟨(fun x => (x, 1)) <$> MonadChoice.chooseNat lo hi h⟩
  fail := ⟨MonadChoice.fail⟩
  defer f := f ()

theorem totalMass_dropCost (d : CostDist α) : d.dropCost.totalMass = d.totalMass :=
  Dist.totalMass_map Prod.fst d.dist

theorem totalMass_pure (a : α) : (pure a : CostDist α).totalMass = 1 :=
  Dist.totalMass_pure (a, 0)

theorem totalMass_fail : (MonadChoice.fail : CostDist α).totalMass = 0 :=
  Dist.totalMass_fail

theorem totalMass_chooseNat (lo hi : Nat) (h : lo ≤ hi) :
    (MonadChoice.chooseNat lo hi h : CostDist _).totalMass = 1 := by
  change ((fun x => (x, 1)) <$> (MonadChoice.chooseNat lo hi h : Dist _)).totalMass = 1
  rw [Dist.totalMass_map, Dist.totalMass_chooseNat]

theorem totalMass_map (f : α → β) (d : CostDist α) : (f <$> d).totalMass = d.totalMass :=
  Dist.totalMass_map _ d.dist

theorem totalMass_bind (d : CostDist α) (f : α → CostDist β) (h : ∀ a, (f a).totalMass = 1) :
    (d >>= f).totalMass = d.totalMass := by
  change (d.dist >>= fun (a, c₁) => (fun (b, c₂) => (b, c₁ + c₂)) <$> (f a).dist).totalMass = d.dist.totalMass
  apply Dist.totalMass_bind
  rintro ⟨a, c⟩
  rw [Dist.totalMass_map]
  exact h a

theorem expectedChoices_pure (a : α) : (pure a : CostDist α).expectedChoices = 0 := by
  change (pure (a, 0) : Dist (α × Nat)).expect (fun p => (p.2 : Rat)) = 0
  rw [Dist.expect_pure]
  rfl

theorem expectedChoices_chooseNat (lo hi : Nat) (h : lo ≤ hi) :
    (MonadChoice.chooseNat lo hi h : CostDist _).expectedChoices = 1 := by
  change ((fun (x : {x : Nat // lo ≤ x ∧ x ≤ hi}) => (x, (1 : Nat))) <$>
      (MonadChoice.chooseNat lo hi h : Dist _)).expect (fun p => (p.2 : Rat)) = 1
  rw [Dist.expect_map]
  dsimp only
  rw [Dist.expect_const, Dist.totalMass_chooseNat, Rat.one_mul]
  rfl

/-- Exact linearity of expected choice count under monadic bind for almost-sure continuations. -/
theorem expectedChoices_bind (d : CostDist α) (f : α → CostDist β) (h : ∀ a, (f a).totalMass = 1) :
    (d >>= f).expectedChoices = d.expectedChoices + d.dropCost.expect (fun a => (f a).expectedChoices) := by
  change (d.dist >>= fun (a, c₁) => (fun (b, c₂) => (b, c₁ + c₂)) <$> (f a).dist).expect (fun p => (p.2 : Rat)) =
    d.dist.expect (fun p => (p.2 : Rat)) + (Prod.fst <$> d.dist).expect (fun a => (f a).expectedChoices)
  rw [Dist.expect_bind, Dist.expect_map]
  have hinner : d.dist.expect (fun p => ((fun q => (q.1, p.2 + q.2)) <$> (f p.1).dist).expect (fun q => (q.2 : Rat))) =
      d.dist.expect (fun p => (p.2 : Rat) + (f p.1).expectedChoices) := by
    simp only [Dist.expect]
    congr 1; funext acc e
    congr 2
    change ((fun q => (q.1, e.1.2 + q.2)) <$> (f e.1.1).dist).expect (fun q => (q.2 : Rat)) =
      (e.1.2 : Rat) + (f e.1.1).expectedChoices
    rw [Dist.expect_map]
    have hsplit : (f e.1.1).dist.expect (fun q => ((e.1.2 + q.2 : Nat) : Rat)) =
        (f e.1.1).dist.expect (fun q => (e.1.2 : Rat) + (q.2 : Rat)) := by
      simp only [Dist.expect]
      congr 1; funext acc' e'
      rw [Dist.rat_ofNat_add]
    have hm : (f e.1.1).dist.totalMass = 1 := h e.1.1
    rw [hsplit, Dist.expect_add, Dist.expect_const, hm, Rat.one_mul]
    rfl
  rw [hinner, Dist.expect_add]

theorem expectedChoices_fail : (MonadChoice.fail : CostDist α).expectedChoices = 0 :=
  Dist.expect_fail _

theorem expectedChoices_map (f : α → β) (d : CostDist α) :
    (f <$> d).expectedChoices = d.expectedChoices := by
  change ((fun p : α × Nat => (f p.1, p.2)) <$> d.dist).expect (fun p => (p.2 : Rat)) =
    d.dist.expect (fun p => (p.2 : Rat))
  rw [Dist.expect_map]

theorem nonneg_dropCost {d : CostDist α} (h : d.Nonneg) : d.dropCost.Nonneg :=
  Dist.nonneg_map Prod.fst h

theorem nonneg_pure (a : α) : (pure a : CostDist α).Nonneg :=
  Dist.nonneg_pure (a, 0)

theorem nonneg_fail : (MonadChoice.fail : CostDist α).Nonneg :=
  Dist.nonneg_fail

theorem nonneg_chooseNat (lo hi : Nat) (h : lo ≤ hi) :
    (MonadChoice.chooseNat lo hi h : CostDist _).Nonneg :=
  Dist.nonneg_map _ (Dist.nonneg_chooseNat lo hi h)

theorem nonneg_map (f : α → β) {d : CostDist α} (h : d.Nonneg) : (f <$> d).Nonneg :=
  Dist.nonneg_map _ h

theorem nonneg_bind {d : CostDist α} {f : α → CostDist β} (hd : d.Nonneg) (hf : ∀ a, (f a).Nonneg) :
    (d >>= f).Nonneg :=
  Dist.nonneg_bind hd (fun p => Dist.nonneg_map _ (hf p.1))

private theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [Dist.rat_ofNat_succ]
    have h01 : (0 : Rat) ≤ 1 := by decide
    simpa [Rat.add_zero] using Dist.rat_add_le_add ih h01

private theorem rat_natCast_mono {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hsub : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  rw [hsub, Dist.rat_ofNat_add]
  have hnn : (0 : Rat) ≤ ((b - a : Nat) : Rat) := rat_natCast_nonneg (b - a)
  simpa [Rat.add_zero] using Dist.rat_add_le_add (Rat.le_refl (a := (a : Rat))) hnn

theorem expectedChoices_nonneg {d : CostDist α} (h : d.Nonneg) : (0 : Rat) ≤ d.expectedChoices :=
  Dist.expect_nonneg d.dist (fun p => (p.2 : Rat)) h (fun p => rat_natCast_nonneg p.2)

theorem totalMass_chooseBool : (Choice.chooseBool : CostDist Bool).totalMass = 1 := by
  unfold Choice.chooseBool
  rw [totalMass_bind _ _ (fun _ => totalMass_pure _), totalMass_chooseNat]

theorem totalMass_chooseFin (n : Nat) (h : 0 < n) : (Choice.chooseFin n h : CostDist (Fin n)).totalMass = 1 := by
  unfold Choice.chooseFin
  rw [totalMass_bind _ _ (fun _ => totalMass_pure _), totalMass_chooseNat]

theorem totalMass_elements (xs : List α) (h : xs ≠ []) : (Choice.elements xs h : CostDist α).totalMass = 1 := by
  unfold Choice.elements
  rw [totalMass_bind _ _ (fun _ => totalMass_pure _), totalMass_chooseFin]

theorem dropCost_pure (a : α) : (pure a : CostDist α).dropCost = pure a := rfl

theorem dropCost_map (f : α → β) (d : CostDist α) : (f <$> d).dropCost = f <$> d.dropCost := by
  cases d with
  | mk dist =>
    cases dist with
    | mk entries =>
      simp only [dropCost, Functor.map, List.map_map]
      rfl

theorem dropCost_chooseNat (lo hi : Nat) (h : lo ≤ hi) :
    (MonadChoice.chooseNat lo hi h : CostDist _).dropCost = MonadChoice.chooseNat lo hi h := by
  simp only [dropCost, MonadChoice.chooseNat, Functor.map, List.map_map]
  congr 1
  induction (Dist.rangeEntries lo hi h) with
  | nil => rfl
  | cons hd tl ih => simp [ih]

theorem dropCost_bind (d : CostDist α) (f : α → CostDist β) :
    (d >>= f).dropCost = d.dropCost >>= fun a => (f a).dropCost := by
  cases d with
  | mk dist =>
    cases dist with
    | mk entries =>
      simp only [dropCost, Bind.bind, Functor.map]
      congr 1
      induction entries with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨⟨a, c⟩, p⟩
        simp only [List.flatMap_cons, List.map_cons, List.map_append]
        rw [ih]
        congr 1
        cases hfa : (f a).dist with
        | mk ys =>
          simp only [List.map_map]
          rfl

theorem dropCost_chooseBool : (Choice.chooseBool : CostDist Bool).dropCost = Choice.chooseBool := by
  unfold Choice.chooseBool
  rw [dropCost_bind, dropCost_chooseNat]
  rfl

theorem dropCost_chooseFin (n : Nat) (h : 0 < n) :
    (Choice.chooseFin n h : CostDist (Fin n)).dropCost = Choice.chooseFin n h := by
  unfold Choice.chooseFin
  rw [dropCost_bind, dropCost_chooseNat]
  rfl

theorem totalMass_bind_eq_expect (d : CostDist α) (f : α → CostDist β) :
    (d >>= f).totalMass = d.dropCost.expect (fun a => (f a).totalMass) := by
  rw [← totalMass_dropCost, dropCost_bind, Dist.totalMass_bind_eq_expect]
  simp only [Dist.expect]
  congr 1; funext acc e
  rw [totalMass_dropCost]

theorem totalMass_oneOf (gs : List (CostDist α)) (h : gs ≠ []) (hm : ∀ g ∈ gs, g.totalMass = 1) :
    (Choice.oneOf gs h : CostDist α).totalMass = 1 := by
  unfold Choice.oneOf Choice.elements
  rw [totalMass_bind_eq_expect, dropCost_bind, dropCost_chooseFin, Dist.expect_bind]
  have h1 : (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) : Dist _).expect
      (fun idx => (pure gs[idx] : CostDist _).dropCost.expect (fun g => g.totalMass)) =
      (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) : Dist _).expect (fun _ => 1) := by
    apply Dist.expect_congr
    intro idx
    rw [dropCost_pure, Dist.expect_pure, hm gs[idx] (List.getElem_mem idx.isLt)]
  rw [h1, Dist.expect_const, Dist.totalMass_chooseFin, Rat.one_mul]

private theorem totalMass_pickWeighted (gs : List (Nat × CostDist α)) (idx : Nat)
    (hlt : idx < (gs.map Prod.fst).sum) (hm : ∀ p ∈ gs, 0 < p.1 → p.2.totalMass = 1) :
    (Choice.pickWeighted gs idx).totalMass = 1 := by
  induction gs generalizing idx with
  | nil => simp at hlt
  | cons hd tl ih =>
    rcases hd with ⟨w, g⟩
    simp only [List.map_cons, List.sum_cons] at hlt
    simp only [Choice.pickWeighted]
    split
    · rename_i hidx
      exact hm (w, g) List.mem_cons_self (by omega)
    · exact ih (idx - w) (by omega) (fun p hp => hm p (List.mem_cons_of_mem _ hp))

theorem totalMass_frequency (gs : List (Nat × CostDist α)) (h : ∃ p ∈ gs, 0 < p.1)
    (hm : ∀ p ∈ gs, 0 < p.1 → p.2.totalMass = 1) :
    (Choice.frequency gs h : CostDist α).totalMass = 1 := by
  have hpos : 0 < (gs.map Prod.fst).sum := Choice.list_sum_weights_pos h
  unfold Choice.frequency
  dsimp only
  rw [totalMass_bind (MonadChoice.chooseNat 0 ((gs.map Prod.fst).sum - 1) (Nat.zero_le _) : CostDist _)
      (fun idx => Choice.pickWeighted gs idx.val)
      (fun idx => totalMass_pickWeighted gs idx.val (by have := idx.property.2; omega) hm)]
  exact totalMass_chooseNat 0 _ (Nat.zero_le _)

theorem totalMass_frequencyTuned (θ : Tuning) (offset depth : Nat)
    (gs : List (CostDist α)) (h : gs ≠ []) (hm : ∀ g ∈ gs, g.totalMass = 1) :
    (Choice.frequencyTuned θ offset depth gs h : CostDist α).totalMass = 1 := by
  unfold Choice.frequencyTuned
  apply totalMass_frequency
  intro p hp _
  simp only [Choice.tunedBranches, List.mem_map] at hp
  rcases hp with ⟨⟨g, i⟩, hzip, rfl⟩
  rw [List.mem_zipIdx_iff_getElem?] at hzip
  simp only [List.getElem?_eq_some_iff] at hzip
  obtain ⟨hlt, rfl⟩ := hzip
  exact hm gs[i] (List.getElem_mem hlt)

theorem totalMass_replicateM (n : Nat) (g : CostDist α) (hm : g.totalMass = 1) :
    (Choice.replicateM n g : CostDist (List α)).totalMass = 1 := by
  induction n with
  | zero => exact totalMass_pure []
  | succ n ih =>
    simp only [Choice.replicateM]
    rw [totalMass_bind _ _ (fun _ => (totalMass_bind _ _ (fun _ => totalMass_pure _)).trans ih), hm]

theorem totalMass_listOf (maxLen : Nat) (g : CostDist α) (hm : g.totalMass = 1) :
    (Choice.listOf maxLen g : CostDist (List α)).totalMass = 1 := by
  unfold Choice.listOf
  rw [totalMass_bind (MonadChoice.chooseNat 0 maxLen (Nat.zero_le maxLen) : CostDist _)
      (fun len => Choice.replicateM len.val g) (fun len => totalMass_replicateM len.val g hm)]
  exact totalMass_chooseNat 0 maxLen (Nat.zero_le _)

theorem totalMass_swarmFilterWith (anchor idx : Nat) (xs : List α) :
    (Choice.swarmFilterWith anchor idx xs : CostDist _).totalMass = 1 := by
  induction xs generalizing idx with
  | nil => exact totalMass_pure _
  | cons x rest ih =>
    unfold Choice.swarmFilterWith
    by_cases hEq : idx = anchor
    · simp only [hEq, ↓reduceDIte]
      rw [totalMass_bind _ _ (fun _ => totalMass_pure _)]
      exact ih (idx + 1)
    · simp only [hEq, ↓reduceDIte]
      rw [totalMass_bind (Choice.chooseBool : CostDist Bool) _ (fun keep => by
        rw [totalMass_bind _ _ (fun _ => by split <;> exact totalMass_pure _)]
        exact ih (idx + 1))]
      exact totalMass_chooseBool

theorem totalMass_swarmSubset (xs : List α) (h : xs ≠ []) :
    (Choice.swarmSubset xs h : CostDist _).totalMass = 1 := by
  unfold Choice.swarmSubset
  rw [totalMass_bind _ _ (fun anchor => by
    rw [totalMass_bind _ _ (fun _ => totalMass_pure _)]
    exact totalMass_swarmFilterWith anchor.val 0 xs)]
  exact totalMass_chooseFin xs.length (List.length_pos_iff.mpr h)

/-! ### Compositional Expected-Cost Laws (`expectedChoices` and `IsCostBounded`) -/

private theorem expectedChoices_bind_pure (d : CostDist α) (f : α → β) :
    (d >>= fun a => pure (f a)).expectedChoices = d.expectedChoices := by
  rw [expectedChoices_bind _ _ (fun _ => totalMass_pure _)]
  have hz : d.dropCost.expect (fun a => (pure (f a) : CostDist β).expectedChoices) = 0 := by
    simp only [expectedChoices_pure, Dist.expect_const, Rat.mul_zero]
  rw [hz, Rat.add_zero]

theorem expectedChoices_chooseBool : (Choice.chooseBool : CostDist Bool).expectedChoices = 1 := by
  unfold Choice.chooseBool
  rw [expectedChoices_bind_pure, expectedChoices_chooseNat]

theorem expectedChoices_chooseFin (n : Nat) (h : 0 < n) :
    (Choice.chooseFin n h : CostDist (Fin n)).expectedChoices = 1 := by
  unfold Choice.chooseFin
  rw [expectedChoices_bind_pure, expectedChoices_chooseNat]

theorem expectedChoices_elements (xs : List α) (h : xs ≠ []) :
    (Choice.elements xs h : CostDist α).expectedChoices = 1 := by
  unfold Choice.elements
  rw [expectedChoices_bind_pure, expectedChoices_chooseFin]

theorem expectedChoices_guard (c : Bool) : (Choice.guard c : CostDist Unit).expectedChoices = 0 := by
  cases c <;> simp [Choice.guard, expectedChoices_pure, expectedChoices_fail]

theorem expectedChoices_oneOf_le (gs : List (CostDist α)) (h : gs ≠ [])
    (hm : ∀ g ∈ gs, g.totalMass = 1) (B : Rat) (hb : ∀ g ∈ gs, g.expectedChoices ≤ B) :
    (Choice.oneOf gs h : CostDist α).expectedChoices ≤ 1 + B := by
  unfold Choice.oneOf Choice.elements
  have h1 : ((Choice.chooseFin gs.length (List.length_pos_iff.mpr h) >>= fun idx => pure gs[idx]) >>=
      fun g => g : CostDist α).expectedChoices =
      1 + (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) : Dist _).expect
        (fun idx => gs[idx].expectedChoices) := by
    have helem : (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) >>= fun idx => pure gs[idx] : CostDist _).expectedChoices = 1 := by
      rw [expectedChoices_bind_pure, expectedChoices_chooseFin]
    have hdrop : (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) >>= fun idx => pure gs[idx] : CostDist _).dropCost =
        (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) : Dist _) >>= fun idx => pure gs[idx] := by
      rw [dropCost_bind, dropCost_chooseFin]; rfl
    have hbind : ((Choice.chooseFin gs.length (List.length_pos_iff.mpr h) >>= fun idx => pure gs[idx]) >>=
        fun g => g : CostDist α).expectedChoices =
        (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) >>= fun idx => pure gs[idx] : CostDist _).expectedChoices +
        (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) >>= fun idx => pure gs[idx] : CostDist _).dropCost.expect
          (fun g => g.expectedChoices) := by
      change (((Choice.chooseFin gs.length (List.length_pos_iff.mpr h) >>= fun idx => pure gs[idx]) : CostDist _).dist >>=
          fun (a, c₁) => (fun (b, c₂) => (b, c₁ + c₂)) <$> a.dist).expect (fun p => (p.2 : Rat)) =
        ((Choice.chooseFin gs.length (List.length_pos_iff.mpr h) >>= fun idx => pure gs[idx]) : CostDist _).dist.expect (fun p => (p.2 : Rat)) +
        (Prod.fst <$> ((Choice.chooseFin gs.length (List.length_pos_iff.mpr h) >>= fun idx => pure gs[idx]) : CostDist _).dist).expect
          (fun g => g.expectedChoices)
      rw [Dist.expect_bind, Dist.expect_map]
      rw [Dist.expect_congr_mem _ (g := fun p => (p.2 : Rat) + p.1.expectedChoices) (fun e he => by
        rcases e with ⟨⟨g, c⟩, p⟩
        have hgmem : g ∈ gs := by
          simp only [Bind.bind, pure, Functor.map, List.mem_flatMap, List.mem_map] at he
          rcases he with ⟨⟨⟨idx, c₀⟩, p₀⟩, _, ⟨⟨g', c'⟩, q⟩, hg, hEq⟩
          simp only [List.mem_singleton] at hg
          rcases hg with ⟨⟨⟨g₀, c₁⟩, q₀⟩, hEq1, hmap⟩
          cases hEq1
          cases hmap
          cases hEq
          exact List.getElem_mem idx.isLt
        dsimp only
        rw [Dist.expect_map]
        have hsplit : g.dist.expect (fun q => ((c + q.2 : Nat) : Rat)) =
            g.dist.expect (fun q => (c : Rat) + (q.2 : Rat)) :=
          Dist.expect_congr _ (fun q => Dist.rat_ofNat_add c q.2)
        have htm : g.dist.totalMass = 1 := hm g hgmem
        rw [hsplit, Dist.expect_add, Dist.expect_const, htm, Rat.one_mul]
        rfl)]
      exact Dist.expect_add _ _ _
    rw [hbind, helem, hdrop, Dist.expect_bind]
    congr 1
    apply Dist.expect_congr
    intro idx
    rw [Dist.expect_pure]
  rw [h1]
  have hle : (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) : Dist _).expect
      (fun idx => gs[idx].expectedChoices) ≤ B := by
    have hconst : (Choice.chooseFin gs.length (List.length_pos_iff.mpr h) : Dist _).expect (fun _ => B) = B := by
      rw [Dist.expect_const, Dist.totalMass_chooseFin, Rat.one_mul]
    rw [← hconst]
    exact Dist.expect_le_expect _ _ _ (Dist.nonneg_chooseFin _ _) (fun idx => hb gs[idx] (List.getElem_mem idx.isLt))
  exact Rat.add_le_add_left.mpr hle

private theorem expectedChoices_pickWeighted_le (gs : List (Nat × CostDist α)) (idx : Nat)
    (hlt : idx < (gs.map Prod.fst).sum) (B : Rat) (hb : ∀ p ∈ gs, 0 < p.1 → p.2.expectedChoices ≤ B) :
    (Choice.pickWeighted gs idx).expectedChoices ≤ B := by
  induction gs generalizing idx with
  | nil => simp at hlt
  | cons hd tl ih =>
    rcases hd with ⟨w, g⟩
    simp only [List.map_cons, List.sum_cons] at hlt
    simp only [Choice.pickWeighted]
    split
    · rename_i hidx
      exact hb (w, g) List.mem_cons_self (by omega)
    · exact ih (idx - w) (by omega) (fun p hp => hb p (List.mem_cons_of_mem _ hp))

theorem expectedChoices_frequency_le (gs : List (Nat × CostDist α)) (h : ∃ p ∈ gs, 0 < p.1)
    (hm : ∀ p ∈ gs, 0 < p.1 → p.2.totalMass = 1) (B : Rat)
    (hb : ∀ p ∈ gs, 0 < p.1 → p.2.expectedChoices ≤ B) :
    (Choice.frequency gs h : CostDist α).expectedChoices ≤ 1 + B := by
  have hpos : 0 < (gs.map Prod.fst).sum := Choice.list_sum_weights_pos h
  unfold Choice.frequency
  dsimp only
  rw [expectedChoices_bind (MonadChoice.chooseNat 0 ((gs.map Prod.fst).sum - 1) (Nat.zero_le _) : CostDist _)
      (fun idx => Choice.pickWeighted gs idx.val)
      (fun idx => totalMass_pickWeighted gs idx.val (by have := idx.property.2; omega) hm),
      expectedChoices_chooseNat, dropCost_chooseNat]
  have hle : (MonadChoice.chooseNat 0 ((gs.map Prod.fst).sum - 1) (Nat.zero_le _) : Dist _).expect
      (fun idx => (Choice.pickWeighted gs idx.val).expectedChoices) ≤ B := by
    have hconst : (MonadChoice.chooseNat 0 ((gs.map Prod.fst).sum - 1) (Nat.zero_le _) : Dist _).expect
        (fun _ => B) = B := by
      rw [Dist.expect_const, Dist.totalMass_chooseNat, Rat.one_mul]
    rw [← hconst]
    exact Dist.expect_le_expect _ _ _ (Dist.nonneg_chooseNat _ _ _)
      (fun idx => expectedChoices_pickWeighted_le gs idx.val (by have := idx.property.2; omega) B hb)
  exact Rat.add_le_add_left.mpr hle

theorem expectedChoices_frequencyTuned_le (θ : Tuning) (offset depth : Nat)
    (gs : List (CostDist α)) (h : gs ≠ []) (hm : ∀ g ∈ gs, g.totalMass = 1)
    (B : Rat) (hb : ∀ g ∈ gs, g.expectedChoices ≤ B) :
    (Choice.frequencyTuned θ offset depth gs h : CostDist α).expectedChoices ≤ 1 + B := by
  unfold Choice.frequencyTuned
  apply expectedChoices_frequency_le
  · intro p hp _
    simp only [Choice.tunedBranches, List.mem_map] at hp
    rcases hp with ⟨⟨g, i⟩, hzip, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hzip
    simp only [List.getElem?_eq_some_iff] at hzip
    obtain ⟨hlt, rfl⟩ := hzip
    exact hm gs[i] (List.getElem_mem hlt)
  · intro p hp _
    simp only [Choice.tunedBranches, List.mem_map] at hp
    rcases hp with ⟨⟨g, i⟩, hzip, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hzip
    simp only [List.getElem?_eq_some_iff] at hzip
    obtain ⟨hlt, rfl⟩ := hzip
    exact hb gs[i] (List.getElem_mem hlt)

theorem expectedChoices_frequencyAt_le (θ : Tuning) (site : Tuning.Site) (depth : Nat)
    (gs : List (CostDist α)) (h : gs ≠ []) (hm : ∀ g ∈ gs, g.totalMass = 1)
    (B : Rat) (hb : ∀ g ∈ gs, g.expectedChoices ≤ B) :
    (Choice.frequencyAt θ site depth gs h : CostDist α).expectedChoices ≤ 1 + B :=
  expectedChoices_frequencyTuned_le θ site.offset depth gs h hm B hb

theorem expectedChoices_replicateM (n : Nat) (g : CostDist α) (hm : g.totalMass = 1) :
    (Choice.replicateM n g : CostDist (List α)).expectedChoices = (n : Rat) * g.expectedChoices := by
  induction n with
  | zero =>
    simp [Choice.replicateM, expectedChoices_pure, Rat.zero_mul]
  | succ n ih =>
    simp only [Choice.replicateM]
    rw [expectedChoices_bind g _ (fun _ => (totalMass_bind _ _ (fun _ => totalMass_pure _)).trans (totalMass_replicateM n g hm))]
    have hconst : g.dropCost.expect (fun a => (Choice.replicateM n g >>= fun xs => pure (a :: xs) : CostDist (List α)).expectedChoices) =
        (n : Rat) * g.expectedChoices := by
      rw [Dist.expect_congr _ (fun a => by rw [expectedChoices_bind_pure, ih]),
          Dist.expect_const, totalMass_dropCost, hm, Rat.one_mul]
    rw [hconst, Dist.rat_ofNat_succ, Rat.add_mul, Rat.one_mul, Rat.add_comm]

theorem expectedChoices_listOf_le (maxLen : Nat) (g : CostDist α) (hm : g.totalMass = 1)
    (hnn : (0 : Rat) ≤ g.expectedChoices) :
    (Choice.listOf maxLen g : CostDist (List α)).expectedChoices ≤
      1 + (maxLen : Rat) * g.expectedChoices := by
  unfold Choice.listOf
  rw [expectedChoices_bind (MonadChoice.chooseNat 0 maxLen (Nat.zero_le maxLen) : CostDist _)
      (fun len => Choice.replicateM len.val g) (fun len => totalMass_replicateM len.val g hm),
      expectedChoices_chooseNat, dropCost_chooseNat]
  have hle : (MonadChoice.chooseNat 0 maxLen (Nat.zero_le maxLen) : Dist _).expect
      (fun len => (Choice.replicateM len.val g : CostDist (List α)).expectedChoices) ≤
      (maxLen : Rat) * g.expectedChoices := by
    have hconst : (MonadChoice.chooseNat 0 maxLen (Nat.zero_le maxLen) : Dist _).expect
        (fun _ => (maxLen : Rat) * g.expectedChoices) = (maxLen : Rat) * g.expectedChoices := by
      rw [Dist.expect_const, Dist.totalMass_chooseNat, Rat.one_mul]
    rw [← hconst]
    apply Dist.expect_le_expect _ _ _ (Dist.nonneg_chooseNat _ _ _)
    intro len
    rw [expectedChoices_replicateM len.val g hm]
    rw [Rat.mul_comm (len.val : Rat), Rat.mul_comm (maxLen : Rat)]
    exact Rat.mul_le_mul_of_nonneg_left (rat_natCast_mono len.property.2) hnn
  exact Rat.add_le_add_left.mpr hle

theorem expectedChoices_optionOf_le (g : CostDist α) (hm : g.totalMass = 1)
    (hnn : (0 : Rat) ≤ g.expectedChoices) :
    (Choice.optionOf g : CostDist (Option α)).expectedChoices ≤ 1 + g.expectedChoices := by
  unfold Choice.optionOf
  apply expectedChoices_oneOf_le
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact totalMass_pure none
    · rw [totalMass_map, hm]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [expectedChoices_pure]; exact hnn
    · rw [expectedChoices_map]; exact Rat.le_refl

theorem expectedChoices_swarmFilterWith (anchor idx : Nat) (xs : List α) :
    (Choice.swarmFilterWith anchor idx xs : CostDist _).expectedChoices =
      if idx ≤ anchor ∧ anchor < idx + xs.length then ((xs.length - 1 : Nat) : Rat) else (xs.length : Rat) := by
  induction xs generalizing idx with
  | nil =>
    simp [Choice.swarmFilterWith, expectedChoices_pure]
  | cons x rest ih =>
    unfold Choice.swarmFilterWith
    by_cases hEq : idx = anchor
    · subst hEq
      simp only [↓reduceDIte]
      rw [expectedChoices_bind_pure, ih (idx + 1)]
      have hnot : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + rest.length) := by omega
      simp [hnot]
    · simp only [hEq, ↓reduceDIte]
      rw [expectedChoices_bind (Choice.chooseBool : CostDist Bool) _ (fun keep => by
            rw [totalMass_bind _ _ (fun _ => by split <;> exact totalMass_pure _)]
            exact totalMass_swarmFilterWith anchor (idx + 1) rest),
          expectedChoices_chooseBool, dropCost_chooseBool]
      rw [Dist.expect_congr _ (g := fun _ => (Choice.swarmFilterWith anchor (idx + 1) rest : CostDist _).expectedChoices)
            (fun keep => by
              cases keep
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact expectedChoices_bind_pure _ _
              · simp only [↓reduceIte]
                exact expectedChoices_bind_pure _ _),
          Dist.expect_const, Dist.totalMass_chooseBool, Rat.one_mul, ih (idx + 1)]
      split
      · split
        · rename_i h1 _
          have hlen : rest.length ≥ 1 := by omega
          simp only [List.length_cons, Nat.add_sub_cancel]
          rw [Rat.add_comm, ← Dist.rat_ofNat_succ, Nat.sub_add_cancel hlen]
        · rename_i h1 h2
          exfalso; apply h2; simp only [List.length_cons]; omega
      · split
        · rename_i h1 h2
          exfalso; apply h1; simp only [List.length_cons] at h2; omega
        · simp only [List.length_cons]
          rw [Rat.add_comm, ← Dist.rat_ofNat_succ]

/-- Exact random-choice cost of `Choice.swarmSubset xs h`: 1 choice for the anchor plus
`xs.length - 1` coin flips = `xs.length` total choices. -/
theorem expectedChoices_swarmSubset (xs : List α) (h : xs ≠ []) :
    (Choice.swarmSubset xs h : CostDist _).expectedChoices = (xs.length : Rat) := by
  unfold Choice.swarmSubset
  rw [expectedChoices_bind (Choice.chooseFin xs.length (List.length_pos_iff.mpr h) : CostDist _)
        _ (fun anchor => by
          rw [totalMass_bind _ _ (fun _ => totalMass_pure _)]
          exact totalMass_swarmFilterWith anchor.val 0 xs),
      expectedChoices_chooseFin, dropCost_chooseFin]
  have hpos : 0 < xs.length := List.length_pos_iff.mpr h
  rw [Dist.expect_congr _ (g := fun _ => ((xs.length - 1 : Nat) : Rat)) (fun anchor => by
        rw [expectedChoices_bind_pure, expectedChoices_swarmFilterWith]
        have hcond : 0 ≤ anchor.val ∧ anchor.val < 0 + xs.length := ⟨Nat.zero_le _, by simp [anchor.isLt]⟩
        simp [hcond]),
      Dist.expect_const, Dist.totalMass_chooseFin, Rat.one_mul,
      Rat.add_comm, ← Dist.rat_ofNat_succ, Nat.sub_add_cancel hpos]

theorem isCostBounded_mono {d : CostDist α} {b₁ b₂ : Rat} (h : d.IsCostBounded b₁) (hle : b₁ ≤ b₂) :
    d.IsCostBounded b₂ := Rat.le_trans h hle

theorem isCostBounded_pure (a : α) : (pure a : CostDist α).IsCostBounded 0 := by
  simp [IsCostBounded, expectedChoices_pure]

theorem isCostBounded_fail : (MonadChoice.fail : CostDist α).IsCostBounded 0 := by
  simp [IsCostBounded, expectedChoices_fail]

theorem isCostBounded_chooseNat (lo hi : Nat) (h : lo ≤ hi) :
    (MonadChoice.chooseNat lo hi h : CostDist _).IsCostBounded 1 := by
  simp [IsCostBounded, expectedChoices_chooseNat]

theorem isCostBounded_chooseBool : (Choice.chooseBool : CostDist Bool).IsCostBounded 1 := by
  simp [IsCostBounded, expectedChoices_chooseBool]

theorem isCostBounded_chooseFin (n : Nat) (h : 0 < n) :
    (Choice.chooseFin n h : CostDist (Fin n)).IsCostBounded 1 := by
  simp [IsCostBounded, expectedChoices_chooseFin]

theorem isCostBounded_elements (xs : List α) (h : xs ≠ []) :
    (Choice.elements xs h : CostDist α).IsCostBounded 1 := by
  simp [IsCostBounded, expectedChoices_elements]

theorem isCostBounded_map (f : α → β) {d : CostDist α} {B : Rat} (h : d.IsCostBounded B) :
    (f <$> d).IsCostBounded B := by
  simpa [IsCostBounded, expectedChoices_map] using h

theorem isCostBounded_bind {d : CostDist α} {f : α → CostDist β} {B₁ B₂ : Rat}
    (hnn : d.Nonneg) (hdm : d.totalMass = 1) (hfm : ∀ a, (f a).totalMass = 1)
    (hd : d.IsCostBounded B₁) (hf : ∀ a, (f a).IsCostBounded B₂) :
    (d >>= f).IsCostBounded (B₁ + B₂) := by
  unfold IsCostBounded at *
  rw [expectedChoices_bind d f hfm]
  have h2 : d.dropCost.expect (fun a => (f a).expectedChoices) ≤ B₂ := by
    have hconst : d.dropCost.expect (fun _ => B₂) = B₂ := by
      rw [Dist.expect_const, totalMass_dropCost, hdm, Rat.one_mul]
    rw [← hconst]
    exact Dist.expect_le_expect _ _ _ (nonneg_dropCost hnn) hf
  exact Dist.rat_add_le_add hd h2

theorem isCostBounded_oneOf {gs : List (CostDist α)} (h : gs ≠ [])
    (hm : ∀ g ∈ gs, g.totalMass = 1) {B : Rat} (hb : ∀ g ∈ gs, g.IsCostBounded B) :
    (Choice.oneOf gs h : CostDist α).IsCostBounded (1 + B) :=
  expectedChoices_oneOf_le gs h hm B hb

theorem isCostBounded_frequencyTuned (θ : Tuning) (offset depth : Nat)
    {gs : List (CostDist α)} (h : gs ≠ []) (hm : ∀ g ∈ gs, g.totalMass = 1)
    {B : Rat} (hb : ∀ g ∈ gs, g.IsCostBounded B) :
    (Choice.frequencyTuned θ offset depth gs h : CostDist α).IsCostBounded (1 + B) :=
  expectedChoices_frequencyTuned_le θ offset depth gs h hm B hb

theorem isCostBounded_frequencyAt (θ : Tuning) (site : Tuning.Site) (depth : Nat)
    {gs : List (CostDist α)} (h : gs ≠ []) (hm : ∀ g ∈ gs, g.totalMass = 1)
    {B : Rat} (hb : ∀ g ∈ gs, g.IsCostBounded B) :
    (Choice.frequencyAt θ site depth gs h : CostDist α).IsCostBounded (1 + B) :=
  expectedChoices_frequencyAt_le θ site depth gs h hm B hb

theorem isCostBounded_replicateM (n : Nat) {g : CostDist α} (hm : g.totalMass = 1)
    {B : Rat} (hb : g.IsCostBounded B) :
    (Choice.replicateM n g : CostDist (List α)).IsCostBounded ((n : Rat) * B) := by
  unfold IsCostBounded at *
  rw [expectedChoices_replicateM n g hm]
  exact Rat.mul_le_mul_of_nonneg_left hb (rat_natCast_nonneg n)

theorem isCostBounded_listOf (maxLen : Nat) {g : CostDist α} (hm : g.totalMass = 1)
    (hnn : (0 : Rat) ≤ g.expectedChoices) {B : Rat} (hb : g.IsCostBounded B) :
    (Choice.listOf maxLen g : CostDist (List α)).IsCostBounded (1 + (maxLen : Rat) * B) := by
  unfold IsCostBounded at *
  have h1 := expectedChoices_listOf_le maxLen g hm hnn
  have h2 : (maxLen : Rat) * g.expectedChoices ≤ (maxLen : Rat) * B :=
    Rat.mul_le_mul_of_nonneg_left hb (rat_natCast_nonneg maxLen)
  exact Rat.le_trans h1 (Rat.add_le_add_left.mpr h2)

theorem isCostBounded_guard (c : Bool) : (Choice.guard c : CostDist Unit).IsCostBounded 0 := by
  simp [IsCostBounded, expectedChoices_guard]

theorem isCostBounded_optionOf {g : CostDist α} (hm : g.totalMass = 1)
    (hnn : (0 : Rat) ≤ g.expectedChoices) {B : Rat} (hb : g.IsCostBounded B) :
    (Choice.optionOf g : CostDist (Option α)).IsCostBounded (1 + B) :=
  Rat.le_trans (expectedChoices_optionOf_le g hm hnn) (Rat.add_le_add_left.mpr hb)

theorem isCostBounded_frequency {gs : List (Nat × CostDist α)} (h : ∃ p ∈ gs, 0 < p.1)
    (hm : ∀ p ∈ gs, 0 < p.1 → p.2.totalMass = 1) {B : Rat}
    (hb : ∀ p ∈ gs, 0 < p.1 → p.2.IsCostBounded B) :
    (Choice.frequency gs h : CostDist α).IsCostBounded (1 + B) :=
  expectedChoices_frequency_le gs h hm B hb

theorem nonneg_chooseBool : (Choice.chooseBool : CostDist Bool).Nonneg :=
  nonneg_bind (nonneg_chooseNat 0 1 (Nat.zero_le 1)) (fun _ => nonneg_pure _)

theorem nonneg_chooseFin (n : Nat) (h : 0 < n) : (Choice.chooseFin n h : CostDist (Fin n)).Nonneg :=
  nonneg_bind (nonneg_chooseNat 0 (n - 1) (Nat.zero_le _)) (fun _ => nonneg_pure _)

theorem nonneg_swarmFilterWith (anchor idx : Nat) (xs : List α) :
    (Choice.swarmFilterWith anchor idx xs : CostDist _).Nonneg := by
  induction xs generalizing idx with
  | nil => exact nonneg_pure _
  | cons x rest ih =>
    unfold Choice.swarmFilterWith
    by_cases hEq : idx = anchor
    · simp only [hEq, ↓reduceDIte]
      exact nonneg_bind (ih (idx + 1)) (fun _ => nonneg_pure _)
    · simp only [hEq, ↓reduceDIte]
      exact nonneg_bind nonneg_chooseBool (fun keep =>
        nonneg_bind (ih (idx + 1)) (fun _ => by split <;> exact nonneg_pure _))

theorem nonneg_swarmSubset (xs : List α) (h : xs ≠ []) :
    (Choice.swarmSubset xs h : CostDist _).Nonneg := by
  unfold Choice.swarmSubset
  exact nonneg_bind (nonneg_chooseFin xs.length (List.length_pos_iff.mpr h))
    (fun anchor => nonneg_bind (nonneg_swarmFilterWith anchor.val 0 xs) (fun _ => nonneg_pure _))

theorem isCostBounded_swarmSubset (xs : List α) (h : xs ≠ []) :
    (Choice.swarmSubset xs h : CostDist _).IsCostBounded (xs.length : Rat) := by
  simp [IsCostBounded, expectedChoices_swarmSubset]

theorem isCostBounded_swarmWith {gs : List (CostDist α)} (h : gs ≠ [])
    (body : CostDist α → CostDist β) {B : Rat}
    (hm : ∀ sub : List (CostDist α), (hne : sub ≠ []) → (∀ g ∈ sub, g ∈ gs) →
      (body (Choice.oneOf sub hne)).totalMass = 1)
    (hb : ∀ sub : List (CostDist α), (hne : sub ≠ []) → (∀ g ∈ sub, g ∈ gs) →
      (body (Choice.oneOf sub hne)).IsCostBounded B) :
    (Choice.swarmWith gs h body : CostDist β).IsCostBounded ((gs.length : Rat) + B) := by
  unfold Choice.swarmWith
  exact isCostBounded_bind (nonneg_swarmSubset gs h) (totalMass_swarmSubset gs h)
    (fun active => hm active.val active.property.1 active.property.2)
    (isCostBounded_swarmSubset gs h)
    (fun active => hb active.val active.property.1 active.property.2)

theorem isCostBounded_swarmOneOf {gs : List (CostDist α)} (h : gs ≠ [])
    (hm : ∀ g ∈ gs, g.totalMass = 1) {B : Rat} (hb : ∀ g ∈ gs, g.IsCostBounded B) :
    (Choice.swarmOneOf gs h : CostDist α).IsCostBounded ((gs.length : Rat) + (1 + B)) :=
  isCostBounded_swarmWith h id
    (fun _ hne hsub => totalMass_oneOf _ hne (fun g hg => hm g (hsub g hg)))
    (fun _ hne hsub => isCostBounded_oneOf hne (fun g hg => hm g (hsub g hg)) (fun g hg => hb g (hsub g hg)))

theorem isCostBounded_swarmReplicateM (n : Nat) {gs : List (CostDist α)} (h : gs ≠ [])
    (hm : ∀ g ∈ gs, g.totalMass = 1) {B : Rat} (hb : ∀ g ∈ gs, g.IsCostBounded B) :
    (Choice.swarmReplicateM n gs h : CostDist (List α)).IsCostBounded
      ((gs.length : Rat) + (n : Rat) * (1 + B)) :=
  isCostBounded_swarmWith h (Choice.replicateM n)
    (fun _ hne hsub => totalMass_replicateM n _ (totalMass_oneOf _ hne (fun g hg => hm g (hsub g hg))))
    (fun _ hne hsub => isCostBounded_replicateM n
      (totalMass_oneOf _ hne (fun g hg => hm g (hsub g hg)))
      (isCostBounded_oneOf hne (fun g hg => hm g (hsub g hg)) (fun g hg => hb g (hsub g hg))))

theorem nonneg_oneOf {gs : List (CostDist α)} (h : gs ≠ []) (hnn : ∀ g ∈ gs, g.Nonneg) :
    (Choice.oneOf gs h : CostDist α).Nonneg := by
  unfold Choice.oneOf Choice.elements
  intro e he
  simp only [Bind.bind, pure, Functor.map, List.mem_flatMap, List.mem_map] at he
  rcases he with ⟨⟨⟨g, c₁⟩, p₁⟩, h1, ⟨⟨b, c₂⟩, p₂⟩, h2, rfl⟩
  rcases h1 with ⟨⟨⟨idx, c₀⟩, p₀⟩, hidx, ⟨⟨g', c'⟩, q'⟩, hq, hEq1⟩
  simp only [List.mem_singleton] at hq
  rcases hq with ⟨⟨⟨g₀, c₀'⟩, q₀⟩, hEq2, hmap⟩
  cases hEq2
  cases hmap
  cases hEq1
  rcases h2 with ⟨⟨⟨b', c₂'⟩, p₂'⟩, hb, hEq3⟩
  cases hEq3
  have hp0 : (0 : Rat) ≤ p₀ := nonneg_chooseFin gs.length (List.length_pos_iff.mpr h) _ hidx
  have hp2 : (0 : Rat) ≤ p₂' := hnn gs[idx] (List.getElem_mem idx.isLt) _ hb
  rw [Rat.mul_one]
  exact Rat.mul_nonneg hp0 hp2

theorem isCostBounded_swarmList (maxLen : Nat) {gs : List (CostDist α)} (h : gs ≠ [])
    (hnn : ∀ g ∈ gs, g.Nonneg) (hm : ∀ g ∈ gs, g.totalMass = 1) {B : Rat}
    (hb : ∀ g ∈ gs, g.IsCostBounded B) :
    (Choice.swarmList maxLen gs h : CostDist (List α)).IsCostBounded
      ((gs.length : Rat) + (1 + (maxLen : Rat) * (1 + B))) := by
  refine isCostBounded_swarmWith h (Choice.listOf maxLen)
    (fun _ hne hsub => totalMass_listOf maxLen _ (totalMass_oneOf _ hne (fun g hg => hm g (hsub g hg))))
    (fun sub hne hsub => ?_)
  have h1m : (Choice.oneOf sub hne : CostDist α).totalMass = 1 :=
    totalMass_oneOf _ hne (fun g hg => hm g (hsub g hg))
  have h1nn : (Choice.oneOf sub hne : CostDist α).Nonneg :=
    nonneg_oneOf hne (fun g hg => hnn g (hsub g hg))
  exact isCostBounded_listOf maxLen h1m (expectedChoices_nonneg h1nn)
    (isCostBounded_oneOf hne (fun g hg => hm g (hsub g hg)) (fun g hg => hb g (hsub g hg)))

/-! ### Compositional Worst-Case Cost Laws (`maxChoices` and `IsMaxCostBounded`) -/

private theorem foldl_max_le {β : Type} (xs : List β) (f : β → Nat) (init B : Nat) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, f x ≤ B := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (max init (f hd)), Nat.max_le]
    constructor
    · rintro ⟨⟨hi, hhd⟩, htl⟩
      refine ⟨hi, fun x hx => ?_⟩
      rcases hx with rfl | hm
      · exact hhd
      · exact htl x hm
    · rintro ⟨hi, hall⟩
      exact ⟨⟨hi, hall hd (Or.inl rfl)⟩, fun x hx => hall x (Or.inr hx)⟩

theorem maxChoices_le_iff {d : CostDist α} {B : Nat} :
    d.maxChoices ≤ B ↔ ∀ e ∈ d.dist.entries, e.1.2 ≤ B := by
  unfold maxChoices
  rw [foldl_max_le]
  simp

theorem isMaxCostBounded_iff {d : CostDist α} {B : Nat} :
    d.IsMaxCostBounded B ↔ ∀ e ∈ d.dist.entries, e.1.2 ≤ B :=
  maxChoices_le_iff

/-- Worst-case choice cost bounds expected choice cost for any non-negative sub-probability distribution
with `totalMass ≤ 1`. -/
theorem expectedChoices_le_maxChoices {d : CostDist α} (hnn : d.Nonneg) (hm : d.totalMass ≤ 1) :
    d.expectedChoices ≤ (d.maxChoices : Rat) := by
  have hmem : ∀ e ∈ d.dist.entries, (e.1.2 : Rat) ≤ (d.maxChoices : Rat) :=
    fun e he => rat_natCast_mono (maxChoices_le_iff.mp (Nat.le_refl _) e he)
  have h1 : d.expectedChoices ≤ d.dist.expect (fun _ => (d.maxChoices : Rat)) := by
    unfold expectedChoices
    exact Dist.expect_le_expect_mem d.dist _ _ hnn hmem
  rw [Dist.expect_const] at h1
  have h2 : d.dist.totalMass * (d.maxChoices : Rat) ≤ 1 * (d.maxChoices : Rat) :=
    Rat.mul_le_mul_of_nonneg_right hm (rat_natCast_nonneg d.maxChoices)
  rw [Rat.one_mul] at h2
  exact Rat.le_trans h1 h2

/-- Any worst-case choice bound implies the same expected choice bound when `totalMass ≤ 1`. -/
theorem isCostBounded_of_isMaxCostBounded {d : CostDist α} {B : Nat}
    (hnn : d.Nonneg) (hm : d.totalMass ≤ 1) (hmax : d.IsMaxCostBounded B) :
    d.IsCostBounded (B : Rat) :=
  Rat.le_trans (expectedChoices_le_maxChoices hnn hm) (rat_natCast_mono hmax)

theorem isMaxCostBounded_mono {d : CostDist α} {B₁ B₂ : Nat}
    (h : d.IsMaxCostBounded B₁) (hle : B₁ ≤ B₂) : d.IsMaxCostBounded B₂ :=
  Nat.le_trans h hle

theorem isMaxCostBounded_pure (a : α) : (pure a : CostDist α).IsMaxCostBounded 0 := by
  rw [isMaxCostBounded_iff]
  intro e he
  simp only [pure, List.mem_singleton] at he
  subst he; exact Nat.le_refl 0

theorem isMaxCostBounded_fail : (MonadChoice.fail : CostDist α).IsMaxCostBounded 0 := by
  rw [isMaxCostBounded_iff]
  intro e he
  simp [MonadChoice.fail] at he

theorem isMaxCostBounded_chooseNat (lo hi : Nat) (h : lo ≤ hi) :
    (MonadChoice.chooseNat lo hi h : CostDist _).IsMaxCostBounded 1 := by
  rw [isMaxCostBounded_iff]
  intro e he
  simp only [MonadChoice.chooseNat, Functor.map, List.mem_map] at he
  rcases he with ⟨⟨_, _⟩, _, rfl⟩
  exact Nat.le_refl 1

theorem isMaxCostBounded_map (f : α → β) {d : CostDist α} {B : Nat} (h : d.IsMaxCostBounded B) :
    (f <$> d).IsMaxCostBounded B := by
  rw [isMaxCostBounded_iff] at h ⊢
  intro e he
  simp only [Functor.map, List.mem_map] at he
  rcases he with ⟨⟨⟨a, c⟩, p⟩, hm, rfl⟩
  exact h _ hm

theorem isMaxCostBounded_bind {d : CostDist α} {f : α → CostDist β} {B₁ B₂ : Nat}
    (hd : d.IsMaxCostBounded B₁) (hf : ∀ a, (f a).IsMaxCostBounded B₂) :
    (d >>= f).IsMaxCostBounded (B₁ + B₂) := by
  rw [isMaxCostBounded_iff] at hd ⊢
  intro e he
  simp only [Bind.bind, Functor.map, List.mem_flatMap, List.mem_map] at he
  rcases he with ⟨⟨⟨a, c₁⟩, p₁⟩, h1, ⟨⟨b, c₂⟩, p₂⟩, h2, rfl⟩
  rcases h2 with ⟨⟨⟨b', c₂'⟩, p₂'⟩, h3, hEq⟩
  cases hEq
  exact Nat.add_le_add (hd _ h1) ((isMaxCostBounded_iff.mp (hf a)) _ h3)

theorem isMaxCostBounded_chooseBool : (Choice.chooseBool : CostDist Bool).IsMaxCostBounded 1 := by
  unfold Choice.chooseBool
  simpa using isMaxCostBounded_bind (isMaxCostBounded_chooseNat 0 1 (Nat.zero_le 1))
    (fun _ => isMaxCostBounded_pure _)

theorem isMaxCostBounded_chooseFin (n : Nat) (h : 0 < n) :
    (Choice.chooseFin n h : CostDist (Fin n)).IsMaxCostBounded 1 := by
  unfold Choice.chooseFin
  simpa using isMaxCostBounded_bind (isMaxCostBounded_chooseNat 0 (n - 1) (Nat.zero_le _))
    (fun _ => isMaxCostBounded_pure _)

theorem isMaxCostBounded_elements (xs : List α) (h : xs ≠ []) :
    (Choice.elements xs h : CostDist α).IsMaxCostBounded 1 := by
  unfold Choice.elements
  simpa using isMaxCostBounded_bind (isMaxCostBounded_chooseFin xs.length (List.length_pos_iff.mpr h))
    (fun _ => isMaxCostBounded_pure _)

theorem isMaxCostBounded_guard (c : Bool) : (Choice.guard c : CostDist Unit).IsMaxCostBounded 0 := by
  cases c <;> simp [Choice.guard, isMaxCostBounded_pure, isMaxCostBounded_fail]

theorem isMaxCostBounded_oneOf {gs : List (CostDist α)} (h : gs ≠ [])
    {B : Nat} (hb : ∀ g ∈ gs, g.IsMaxCostBounded B) :
    (Choice.oneOf gs h : CostDist α).IsMaxCostBounded (1 + B) := by
  unfold Choice.oneOf Choice.elements
  rw [isMaxCostBounded_iff]
  intro e he
  simp only [Bind.bind, pure, Functor.map, List.mem_flatMap, List.mem_map] at he
  rcases he with ⟨⟨⟨g, c₁⟩, p₁⟩, h1, ⟨⟨b, c₂⟩, p₂⟩, h2, rfl⟩
  rcases h1 with ⟨⟨⟨idx, c₀⟩, p₀⟩, hidx, ⟨⟨g', c'⟩, q'⟩, hq, hEq1⟩
  simp only [List.mem_singleton] at hq
  rcases hq with ⟨⟨⟨g₀, c₀'⟩, q₀⟩, hEq2, hmap⟩
  cases hEq2; cases hmap; cases hEq1
  rcases h2 with ⟨⟨⟨b', c₂'⟩, p₂'⟩, h3, hEq3⟩
  cases hEq3
  have hc0 : c₀ ≤ 1 := isMaxCostBounded_iff.mp (isMaxCostBounded_chooseFin gs.length (List.length_pos_iff.mpr h)) _ hidx
  have hc2 : c₂' ≤ B := isMaxCostBounded_iff.mp (hb gs[idx] (List.getElem_mem idx.isLt)) _ h3
  dsimp only
  omega

private theorem isMaxCostBounded_pickWeighted {gs : List (Nat × CostDist α)} (idx : Nat)
    (hlt : idx < (gs.map Prod.fst).sum) {B : Nat}
    (hb : ∀ p ∈ gs, 0 < p.1 → p.2.IsMaxCostBounded B) :
    (Choice.pickWeighted gs idx).IsMaxCostBounded B := by
  induction gs generalizing idx with
  | nil => simp at hlt
  | cons hd tl ih =>
    rcases hd with ⟨w, g⟩
    simp only [List.map_cons, List.sum_cons] at hlt
    simp only [Choice.pickWeighted]
    split
    · rename_i hidx
      exact hb (w, g) List.mem_cons_self (by omega)
    · exact ih (idx - w) (by omega) (fun p hp => hb p (List.mem_cons_of_mem _ hp))

theorem isMaxCostBounded_frequency {gs : List (Nat × CostDist α)} (h : ∃ p ∈ gs, 0 < p.1)
    {B : Nat} (hb : ∀ p ∈ gs, 0 < p.1 → p.2.IsMaxCostBounded B) :
    (Choice.frequency gs h : CostDist α).IsMaxCostBounded (1 + B) := by
  have hpos : 0 < (gs.map Prod.fst).sum := Choice.list_sum_weights_pos h
  unfold Choice.frequency
  dsimp only
  exact isMaxCostBounded_bind (isMaxCostBounded_chooseNat 0 ((gs.map Prod.fst).sum - 1) (Nat.zero_le _))
    (fun idx => isMaxCostBounded_pickWeighted idx.val (by have := idx.property.2; omega) hb)

theorem isMaxCostBounded_frequencyTuned (θ : Tuning) (offset depth : Nat)
    {gs : List (CostDist α)} (h : gs ≠ []) {B : Nat} (hb : ∀ g ∈ gs, g.IsMaxCostBounded B) :
    (Choice.frequencyTuned θ offset depth gs h : CostDist α).IsMaxCostBounded (1 + B) := by
  unfold Choice.frequencyTuned
  apply isMaxCostBounded_frequency
  intro p hp _
  simp only [Choice.tunedBranches, List.mem_map] at hp
  rcases hp with ⟨⟨g, i⟩, hzip, rfl⟩
  rw [List.mem_zipIdx_iff_getElem?] at hzip
  simp only [List.getElem?_eq_some_iff] at hzip
  obtain ⟨hlt, rfl⟩ := hzip
  exact hb gs[i] (List.getElem_mem hlt)

theorem isMaxCostBounded_frequencyAt (θ : Tuning) (site : Tuning.Site) (depth : Nat)
    {gs : List (CostDist α)} (h : gs ≠ []) {B : Nat} (hb : ∀ g ∈ gs, g.IsMaxCostBounded B) :
    (Choice.frequencyAt θ site depth gs h : CostDist α).IsMaxCostBounded (1 + B) :=
  isMaxCostBounded_frequencyTuned θ site.offset depth h hb

theorem isMaxCostBounded_optionOf {g : CostDist α} {B : Nat} (hb : g.IsMaxCostBounded B) :
    (Choice.optionOf g : CostDist (Option α)).IsMaxCostBounded (1 + B) := by
  unfold Choice.optionOf
  apply isMaxCostBounded_oneOf
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact isMaxCostBounded_mono (isMaxCostBounded_pure none) (Nat.zero_le B)
  · exact isMaxCostBounded_map some hb

theorem isMaxCostBounded_replicateM (n : Nat) {g : CostDist α} {B : Nat} (hb : g.IsMaxCostBounded B) :
    (Choice.replicateM n g : CostDist (List α)).IsMaxCostBounded (n * B) := by
  induction n with
  | zero => simpa [Choice.replicateM] using isMaxCostBounded_pure ([] : List α)
  | succ n ih =>
    simp only [Choice.replicateM]
    have h1 := isMaxCostBounded_bind hb (fun a =>
      isMaxCostBounded_bind ih (fun xs => isMaxCostBounded_pure (a :: xs)))
    refine isMaxCostBounded_mono h1 ?_
    rw [Nat.add_zero, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_refl _

theorem isMaxCostBounded_listOf (maxLen : Nat) {g : CostDist α} {B : Nat} (hb : g.IsMaxCostBounded B) :
    (Choice.listOf maxLen g : CostDist (List α)).IsMaxCostBounded (1 + maxLen * B) := by
  unfold Choice.listOf
  exact isMaxCostBounded_bind (isMaxCostBounded_chooseNat 0 maxLen (Nat.zero_le maxLen))
    (fun len => isMaxCostBounded_mono (isMaxCostBounded_replicateM len.val hb)
      (Nat.mul_le_mul_right B len.property.2))

theorem isMaxCostBounded_swarmFilterWith (anchor idx : Nat) (xs : List α) :
    (Choice.swarmFilterWith anchor idx xs : CostDist _).IsMaxCostBounded
      (if idx ≤ anchor ∧ anchor < idx + xs.length then xs.length - 1 else xs.length) := by
  induction xs generalizing idx with
  | nil =>
    simp only [Choice.swarmFilterWith, List.length_nil, Nat.add_zero]
    split <;> exact isMaxCostBounded_pure _
  | cons x rest ih =>
    unfold Choice.swarmFilterWith
    by_cases hEq : idx = anchor
    · subst hEq
      simp only [↓reduceDIte]
      have hcond : idx ≤ idx ∧ idx < idx + (x :: rest).length := ⟨Nat.le_refl _, by simp⟩
      have hnot : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + rest.length) := by omega
      have hih := ih (idx + 1)
      simp only [hnot, ↓reduceIte] at hih
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      simp only [List.length_cons, Nat.add_sub_cancel]
      exact isMaxCostBounded_mono (isMaxCostBounded_bind hih (fun _ => isMaxCostBounded_pure _)) (by omega)
    · simp only [hEq, ↓reduceDIte]
      refine isMaxCostBounded_mono
        (isMaxCostBounded_bind isMaxCostBounded_chooseBool (fun keep =>
          isMaxCostBounded_bind (ih (idx + 1)) (fun _ => by
            cases keep <;> exact isMaxCostBounded_pure _))) ?_
      rw [Nat.add_zero]
      split
      · split
        · simp only [List.length_cons, Nat.add_sub_cancel]; omega
        · rename_i h1' h2'; exfalso; apply h2'; simp only [List.length_cons]; omega
      · split
        · rename_i h1' h2'; exfalso; apply h1'; simp only [List.length_cons] at h2'; omega
        · simp only [List.length_cons]; omega

theorem isMaxCostBounded_swarmSubset (xs : List α) (h : xs ≠ []) :
    (Choice.swarmSubset xs h : CostDist _).IsMaxCostBounded xs.length := by
  unfold Choice.swarmSubset
  have hpos : 0 < xs.length := List.length_pos_iff.mpr h
  refine isMaxCostBounded_mono (B₁ := 1 + (xs.length - 1))
    (isMaxCostBounded_bind (isMaxCostBounded_chooseFin xs.length hpos) (fun anchor =>
      isMaxCostBounded_mono (B₂ := xs.length - 1)
        (isMaxCostBounded_bind (isMaxCostBounded_swarmFilterWith anchor.val 0 xs)
          (fun _ => isMaxCostBounded_pure _))
        (by
          have hcond : 0 ≤ anchor.val ∧ anchor.val < 0 + xs.length := ⟨Nat.zero_le _, by simp [anchor.isLt]⟩
          simp only [hcond.1, hcond.2, and_self, ↓reduceIte, Nat.add_zero]
          exact Nat.le_refl _))) (by omega)

theorem isMaxCostBounded_swarmWith {gs : List (CostDist α)} (h : gs ≠ [])
    (body : CostDist α → CostDist β) {B : Nat}
    (hb : ∀ sub : List (CostDist α), (hne : sub ≠ []) → (∀ g ∈ sub, g ∈ gs) →
      (body (Choice.oneOf sub hne)).IsMaxCostBounded B) :
    (Choice.swarmWith gs h body : CostDist β).IsMaxCostBounded (gs.length + B) := by
  unfold Choice.swarmWith
  exact isMaxCostBounded_bind (isMaxCostBounded_swarmSubset gs h)
    (fun active => hb active.val active.property.1 active.property.2)

theorem isMaxCostBounded_swarmOneOf {gs : List (CostDist α)} (h : gs ≠ [])
    {B : Nat} (hb : ∀ g ∈ gs, g.IsMaxCostBounded B) :
    (Choice.swarmOneOf gs h : CostDist α).IsMaxCostBounded (gs.length + (1 + B)) :=
  isMaxCostBounded_swarmWith h id (fun _ hne hsub =>
    isMaxCostBounded_oneOf hne (fun g hg => hb g (hsub g hg)))

theorem isMaxCostBounded_swarmReplicateM (n : Nat) {gs : List (CostDist α)} (h : gs ≠ [])
    {B : Nat} (hb : ∀ g ∈ gs, g.IsMaxCostBounded B) :
    (Choice.swarmReplicateM n gs h : CostDist (List α)).IsMaxCostBounded (gs.length + n * (1 + B)) :=
  isMaxCostBounded_swarmWith h (Choice.replicateM n) (fun _ hne hsub =>
    isMaxCostBounded_replicateM n (isMaxCostBounded_oneOf hne (fun g hg => hb g (hsub g hg))))

theorem isMaxCostBounded_swarmList (maxLen : Nat) {gs : List (CostDist α)} (h : gs ≠ [])
    {B : Nat} (hb : ∀ g ∈ gs, g.IsMaxCostBounded B) :
    (Choice.swarmList maxLen gs h : CostDist (List α)).IsMaxCostBounded
      (gs.length + (1 + maxLen * (1 + B))) :=
  isMaxCostBounded_swarmWith h (Choice.listOf maxLen) (fun _ hne hsub =>
    isMaxCostBounded_listOf maxLen (isMaxCostBounded_oneOf hne (fun g hg => hb g (hsub g hg))))

end CostDist

/-- Top-level alias for `Dist.IsAlmostSure` (Basalt-style generator specification predicate). -/
abbrev IsAlmostSure (d : Dist α) : Prop := d.IsAlmostSure

/-- Top-level alias for `Dist.IsUniform` (Basalt-style generator specification predicate). -/
abbrev IsUniform [BEq α] (d : Dist α) : Prop := d.IsUniform

/-- Top-level alias for `CostDist.IsCostBounded` (Basalt-style generator cost specification). -/
abbrev IsCostBounded (d : CostDist α) (bound : Rat) : Prop := d.IsCostBounded bound

/-- Top-level alias for `CostDist.IsMaxCostBounded` (worst-case choice-cost specification). -/
abbrev IsMaxCostBounded (d : CostDist α) (bound : Nat) : Prop := d.IsMaxCostBounded bound

/-! ## 3. Pure Seeded Editor-Time Statistics Interpreter (`StatGen`) -/

inductive StatError where
  | outOfFuel
  | discarded
  deriving Repr, BEq, Inhabited

structure StatState where
  rng : StdGen
  fuel : Nat
  choices : Nat
  deriving Repr

/-- Seeded, fuel-guarded, choice-counting interpretation of `MonadChoice`.
Runs purely inside Lean's `#eval` process with no native C engine dependency. -/
abbrev StatGen (α : Type) := StateT StatState (Except StatError) α

/-- Bounded uniform draw in `[lo, hi]` with a kernel-checked bound proof. -/
def stdChoose (rng : StdGen) (lo hi : Nat) (h : lo ≤ hi) :
    {x : Nat // lo ≤ x ∧ x ≤ hi} × StdGen :=
  let (raw, next) := randNat rng lo hi
  if hbound : lo ≤ raw ∧ raw ≤ hi then
    (⟨raw, hbound⟩, next)
  else
    -- `randNat` always stays in `[lo, hi]` for `lo ≤ hi`; this fallback keeps the type total.
    (⟨lo, Nat.le_refl lo, h⟩, next)

instance : MonadChoice StatGen where
  chooseNat lo hi h := do
    let s ← get
    if s.fuel == 0 then
      throw .outOfFuel
    else
      let (v, next) := stdChoose s.rng lo hi h
      set ({ rng := next, fuel := s.fuel - 1, choices := s.choices + 1 } : StatState)
      return v
  fail := throw .discarded
  defer f := fun s => f () s

end Model
end Hegel

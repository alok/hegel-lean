import Hegel.Arbitrary
import Hegel.Tuning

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

theorem expect_le_totalMass (d : Dist α) (f : α → Rat) (hnn : d.Nonneg) (hle : ∀ a, f a ≤ 1) :
    d.expect f ≤ d.totalMass := by
  cases d with
  | mk entries =>
    simp only [expect, totalMass, Nonneg] at *
    induction entries with
    | nil => exact Rat.le_refl
    | cons hd tl ih =>
      rcases hd with ⟨a, p⟩
      simp only [List.foldl_cons, Rat.zero_add]
      rw [foldl_add_shift tl (fun e => e.2 * f e.1) (p * f a),
          foldl_add_shift tl Prod.snd p]
      have hp : (0 : Rat) ≤ p := hnn (a, p) List.mem_cons_self
      have hhead : p * f a ≤ p := by
        simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (hle a) hp
      have htail := ih (fun e he => hnn e (List.mem_cons_of_mem _ he))
      exact rat_add_le_add hhead htail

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

end CostDist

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

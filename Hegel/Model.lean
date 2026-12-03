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
`chooseNat` returns a kernel-checked bound proof `{x : Nat // lo ≤ x ∧ x ≤ hi}`. -/
class MonadChoice (m : Type → Type) extends Monad m where
  chooseNat : (lo hi : Nat) → (h : lo ≤ hi) → m {x : Nat // lo ≤ x ∧ x ≤ hi}
  fail : {α : Type} → m α

/-- Execute any polymorphic `[MonadChoice m]` generator on native `libhegel` with full shrinking. -/
instance : MonadChoice Gen where
  chooseNat lo hi _ := Gen.natRange lo hi
  fail := Gen.discard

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

/-- Structurally terminating bounded recursion for polymorphic generators. -/
def boundedFix [MonadChoice m] (step : (Nat → m α) → Nat → m α) : Nat → m α
  | 0 => step (fun _ => MonadChoice.fail) 0
  | n + 1 => step (fun k => boundedFix step (min k n)) (n + 1)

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

def toSupport (d : Dist α) : Support α :=
  ⟨fun a => ∃ p, (a, p) ∈ d.entries ∧ 0 < p⟩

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

theorem totalMass_pure (a : α) : (pure a : Dist α).totalMass = 1 := by
  simp [totalMass, pure, Rat.zero_add]

theorem totalMass_fail : (MonadChoice.fail : Dist α).totalMass = 0 := by
  simp [totalMass, MonadChoice.fail]

theorem totalMass_chooseNat (lo hi : Nat) (h : lo ≤ hi) :
    (MonadChoice.chooseNat lo hi h : Dist _).totalMass = 1 := by
  simp only [MonadChoice.chooseNat, totalMass, rangeEntries]
  have hmap : ∀ (xs : List (Fin (hi - lo + 1))) (f : Fin (hi - lo + 1) → {x : Nat // lo ≤ x ∧ x ≤ hi}) (w : Rat),
      (xs.map fun i => (f i, w)).foldl (fun acc e => acc + e.2) 0 =
        xs.foldl (fun acc _ => acc + w) 0 := by
    intro xs f w
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.foldl_cons, Rat.zero_add]
      rw [foldl_add_shift (tl.map fun i => (f i, w)) Prod.snd w,
          foldl_add_shift tl (fun _ => w) w, ih]
  rw [hmap, foldl_const_rat, List.length_finRange]
  have hne : ((hi - lo + 1 : Nat) : Rat) ≠ 0 := by
    intro hc
    have hnum : Int.ofNat (hi - lo + 1) = 0 := congrArg Rat.num hc
    exact absurd (Int.ofNat.inj hnum) (Nat.succ_ne_zero _)
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ hne]

theorem totalMass_map (f : α → β) (d : Dist α) : (f <$> d).totalMass = d.totalMass := by
  cases d with
  | mk entries =>
    simp only [Functor.map, totalMass]
    induction entries with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.foldl_cons, Rat.zero_add]
      rw [foldl_add_shift (tl.map _) Prod.snd hd.2,
          foldl_add_shift tl Prod.snd hd.2, ih]

theorem totalMass_bind (d : Dist α) (f : α → Dist β) (h : ∀ a, (f a).totalMass = 1) :
    (d >>= f).totalMass = d.totalMass := by
  cases d with
  | mk entries =>
    simp only [Bind.bind, totalMass]
    induction entries with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, p⟩
      simp only [List.flatMap_cons, List.foldl_cons, Rat.zero_add]
      rw [foldl_append_rat, ih, foldl_add_shift tl Prod.snd p]
      have hscale : ((f a).entries.map fun e => (e.1, p * e.2)).foldl (fun acc e => acc + e.2) 0 =
          p * (f a).totalMass := by
        simp only [totalMass]
        rw [← foldl_scale_rat (f a).entries p Prod.snd]
        induction (f a).entries with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.map_cons, List.foldl_cons, Rat.zero_add]
          rw [foldl_add_shift (xs.map _) Prod.snd (p * x.2),
              foldl_add_shift xs (fun e => p * e.2) (p * x.2), ihx]
      rw [hscale, h a, Rat.mul_one]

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

theorem totalMass_dropCost (d : CostDist α) : d.dropCost.totalMass = d.totalMass :=
  Dist.totalMass_map Prod.fst d.dist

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

end Model
end Hegel

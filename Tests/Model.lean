import Hegel
import Lean.Data.Json

namespace Tests.Model
open Hegel Hegel.Model Hegel.Choice

/-! ## 1. Worked Polymorphic Generators with Kernel Proofs (0 `sorry`, 0 Mathlib) -/

/-- Polymorphic generator for ordered intervals `(lo, hi)` with `lo ≤ hi ≤ bound`.
Runs on native `Hegel.Gen` (with shrinking), `Model.Support` (for proofs),
`Model.Dist` / `Model.CostDist` (for exact probabilities), and `Model.StatGen` (`#genstats`). -/
def genInterval [MonadChoice m] (bound : Nat) : m (Nat × Nat) := do
  let lo ← MonadChoice.chooseNat 0 bound (Nat.zero_le bound)
  let hi ← MonadChoice.chooseNat lo.val bound lo.property.2
  return (lo.val, hi.val)

theorem genInterval_soundAndComplete (bound : Nat) :
    IsSoundAndComplete (genInterval bound) (fun p => p.1 ≤ p.2 ∧ p.2 ≤ bound) := by
  intro ⟨a, b⟩
  simp only [genInterval, support_bind, support_chooseNat, support_pure, true_and]
  constructor
  · rintro ⟨lo, hi, hpair⟩
    cases hpair
    exact ⟨hi.property.1, hi.property.2⟩
  · rintro ⟨hle, hbd⟩
    refine ⟨⟨a, Nat.zero_le a, Nat.le_trans hle hbd⟩, ⟨b, hle, hbd⟩, rfl⟩

theorem genInterval_totalMass (bound : Nat) :
    (genInterval bound : Dist (Nat × Nat)).totalMass = 1 := by
  unfold genInterval
  rw [Dist.totalMass_bind _ _ (fun _ =>
    Dist.totalMass_bind _ _ (fun _ => Dist.totalMass_pure _) |>.trans (Dist.totalMass_chooseNat _ _ _))]
  exact Dist.totalMass_chooseNat 0 bound (Nat.zero_le bound)

/-- Exact symbolic expected choice count of `genInterval` for every `bound : Nat`. -/
theorem genInterval_expectedChoices (bound : Nat) :
    (genInterval bound : CostDist (Nat × Nat)).expectedChoices = 2 := by
  unfold genInterval
  have hinner : ∀ (lo : {x : Nat // 0 ≤ x ∧ x ≤ bound}),
      (do
        let hi ← MonadChoice.chooseNat lo.val bound lo.property.2
        return (lo.val, hi.val) : CostDist (Nat × Nat)).totalMass = 1 := fun lo => by
    rw [CostDist.totalMass_bind _ _ (fun _ => CostDist.totalMass_pure _), CostDist.totalMass_chooseNat]
  rw [CostDist.expectedChoices_bind _ _ hinner, CostDist.expectedChoices_chooseNat]
  have hstep : ((MonadChoice.chooseNat 0 bound (Nat.zero_le bound) : CostDist _).dropCost).expect
      (fun lo => (do
        let hi ← MonadChoice.chooseNat lo.val bound lo.property.2
        return (lo.val, hi.val) : CostDist (Nat × Nat)).expectedChoices) = 1 := by
    have h1 : ∀ (lo : {x : Nat // 0 ≤ x ∧ x ≤ bound}),
        (do
          let hi ← MonadChoice.chooseNat lo.val bound lo.property.2
          return (lo.val, hi.val) : CostDist (Nat × Nat)).expectedChoices = 1 := fun lo => by
      rw [CostDist.expectedChoices_bind _ _ (fun _ => CostDist.totalMass_pure _),
          CostDist.expectedChoices_chooseNat]
      have hz : ((MonadChoice.chooseNat lo.val bound lo.property.2 : CostDist _).dropCost).expect
          (fun hi => (pure (lo.val, hi.val) : CostDist _).expectedChoices) = 0 := by
        simp only [CostDist.expectedChoices_pure, Dist.expect_const, Rat.mul_zero]
      rw [hz, Rat.add_zero]
    have hconst : ((MonadChoice.chooseNat 0 bound (Nat.zero_le bound) : CostDist _).dropCost).expect
        (fun lo => (do
          let hi ← MonadChoice.chooseNat lo.val bound lo.property.2
          return (lo.val, hi.val) : CostDist (Nat × Nat)).expectedChoices) =
        ((MonadChoice.chooseNat 0 bound (Nat.zero_le bound) : CostDist _).dropCost).expect (fun _ => 1) := by
      simp only [Dist.expect]
      congr 1; funext acc e; rw [h1 e.1]
    rw [hconst, Dist.expect_const, CostDist.totalMass_dropCost, CostDist.totalMass_chooseNat, Rat.one_mul]
  rw [hstep]
  simp [Rat.add_def, Rat.normalize]

/-- Binary search tree with natural-number keys. -/
inductive BST where
  | leaf
  | node (left : BST) (key : Nat) (right : BST)
  deriving Repr, BEq, Inhabited

def BST.depth : BST → Nat
  | .leaf => 0
  | .node l _ r => 1 + max l.depth r.depth

def BST.nodes : BST → Nat
  | .leaf => 0
  | .node l _ r => 1 + l.nodes + r.nodes

/-- Strict BST invariant with all keys in `[lo, hi]` (inclusive). -/
def BST.isBST (lo hi : Nat) : BST → Prop
  | .leaf => True
  | .node l k r =>
    lo ≤ k ∧ k ≤ hi ∧
    (0 < k → l.isBST lo (k - 1)) ∧ (k = 0 → l = .leaf) ∧
    r.isBST (k + 1) hi

def BST.checkBST (lo hi : Nat) : BST → Bool
  | .leaf => true
  | .node l k r =>
    decide (lo ≤ k ∧ k ≤ hi) &&
    (if k == 0 then l == .leaf else l.checkBST lo (k - 1)) &&
    r.checkBST (k + 1) hi

/-- Runtime-tunable BST generator written ONCE polymorphically over `[MonadChoice m]`.
Uses `Choice.frequencyTuned` so an agentic loop can adjust branch weights without breaking
the soundness and completeness theorem below. -/
def genBST [MonadChoice m] (θ : Tuning) : Nat → Nat → Nat → m BST
  | 0, _, _ => pure .leaf
  | d + 1, lo, hi =>
    if h : lo ≤ hi then
      Choice.frequencyTuned θ 0 (d + 1)
        [ pure .leaf
        , do
            let k ← MonadChoice.chooseNat lo hi h
            let l ← if k.val == 0 then pure .leaf else genBST θ d lo (k.val - 1)
            let r ← genBST θ d (k.val + 1) hi
            return .node l k.val r ]
        (List.cons_ne_nil _ _)
    else
      pure .leaf

/-- Kernel-checked soundness and completeness of `genBST`, holding for EVERY runtime `Tuning` `θ`. -/
theorem genBST_soundAndComplete (θ : Tuning) (depth lo hi : Nat) :
    IsSoundAndComplete (genBST θ depth lo hi) (fun t => t.isBST lo hi ∧ t.depth ≤ depth) := by
  induction depth generalizing lo hi with
  | zero =>
    intro t
    cases t <;> simp [genBST, BST.isBST, BST.depth]
  | succ d ih =>
    intro t
    unfold genBST
    split
    · rename_i hle
      rw [support_frequencyTuned]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        support_pure, support_bind, support_chooseNat, true_and]
      cases t with
      | leaf =>
        simp [BST.isBST, BST.depth]
      | node l k r =>
        simp only [reduceCtorEq, false_or, BST.isBST, BST.depth]
        constructor
        · rintro ⟨⟨kv, hklo, hkhi⟩, hbody⟩
          by_cases hk0 : kv = 0
          · subst hk0
            simp only [beq_self_eq_true, ↓reduceIte, support_bind, support_pure] at hbody
            rcases hbody with ⟨lv, rfl, rv, hrv, hnode⟩
            cases hnode
            have hright := (ih 1 hi r).mp hrv
            refine ⟨⟨hklo, hkhi, fun hpos => by omega, fun _ => rfl, hright.1⟩, ?_⟩
            simp [BST.depth]
            omega
          · have hbeq : (kv == 0) = false := beq_false_of_ne hk0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, support_bind, support_pure] at hbody
            rcases hbody with ⟨lv, hlv, rv, hrv, hnode⟩
            cases hnode
            have hleft := (ih lo (k - 1) l).mp hlv
            have hright := (ih (k + 1) hi r).mp hrv
            refine ⟨⟨hklo, hkhi, fun _ => hleft.1, fun h => absurd h hk0, hright.1⟩, ?_⟩
            omega
        · rintro ⟨⟨hklo, hkhi, hlbst, hlzero, hrbst⟩, hdep⟩
          refine ⟨⟨k, hklo, hkhi⟩, ?_⟩
          by_cases hk0 : k = 0
          · subst hk0
            simp only [beq_self_eq_true, ↓reduceIte, support_bind, support_pure]
            refine ⟨.leaf, rfl, r, (ih 1 hi r).mpr ⟨hrbst, by omega⟩, ?_⟩
            rw [hlzero rfl]
          · have hbeq : (k == 0) = false := beq_false_of_ne hk0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, support_bind, support_pure]
            exact ⟨l, (ih lo (k - 1) l).mpr ⟨hlbst (by omega), by omega⟩,
              r, (ih (k + 1) hi r).mpr ⟨hrbst, by omega⟩, rfl⟩
    · rename_i hnot
      simp only [support_pure]
      cases t with
      | leaf => simp [BST.isBST, BST.depth]
      | node l k r =>
        simp only [reduceCtorEq, false_iff, BST.isBST, not_and]
        intro ⟨hklo, hkhi, _⟩ _
        omega

/-- Kernel-checked almost-sure termination (zero rejection) of `genBST` for EVERY `Tuning` `θ`. -/
theorem genBST_totalMass (θ : Tuning) (depth lo hi : Nat) :
    (genBST θ depth lo hi : Dist BST).totalMass = 1 := by
  induction depth generalizing lo hi with
  | zero => exact Dist.totalMass_pure .leaf
  | succ d ih =>
    unfold genBST
    split
    · rename_i hle
      apply Dist.totalMass_frequencyTuned
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact Dist.totalMass_pure .leaf
      · rw [Dist.totalMass_bind (MonadChoice.chooseNat lo hi hle) _ (fun k => by
          split
          · rw [Dist.totalMass_bind _ _ (fun _ =>
              (Dist.totalMass_bind _ _ (fun _ => Dist.totalMass_pure _)).trans (ih (k.val + 1) hi)),
              Dist.totalMass_pure]
          · rw [Dist.totalMass_bind _ _ (fun _ =>
              (Dist.totalMass_bind _ _ (fun _ => Dist.totalMass_pure _)).trans (ih (k.val + 1) hi)),
              ih lo (k.val - 1)])]
        exact Dist.totalMass_chooseNat lo hi hle
    · exact Dist.totalMass_pure .leaf

/-- Multi-site recursive expression AST for testing `Choice.boundedFix` laziness and `Tuning.Schema`. -/
inductive ArithExpr where
  | lit (n : Nat)
  | neg (e : ArithExpr)
  | add (l r : ArithExpr)
  | mul (l r : ArithExpr)
  deriving Repr, BEq, Inhabited

def ArithExpr.size : ArithExpr → Nat
  | .lit _ => 1
  | .neg e => 1 + e.size
  | .add l r | .mul l r => 1 + l.size + r.size

def ArithExpr.mulCount : ArithExpr → Nat
  | .lit _ => 0
  | .neg e => e.mulCount
  | .add l r => l.mulCount + r.mulCount
  | .mul l r => 1 + l.mulCount + r.mulCount

tuning_schema ArithTuning where
  | kind => (10, 0), (1, 0), (1, 0)
  | binop => (10, 0), (1, 0)

def arithSchemaAndInit : Tuning.Schema × Tuning :=
  (ArithTuning.schema, ArithTuning.initial)

def genArithExpr [MonadChoice m] (θ : Tuning) : Nat → m ArithExpr :=
  Choice.boundedFix fun rec d =>
    match d with
    | 0 => do
      let n ← MonadChoice.chooseNat 0 5 (Nat.zero_le 5)
      return .lit n.val
    | k + 1 =>
      tuned_choice% θ, ArithTuning.kind, (k + 1) =>
        | do
            let n ← MonadChoice.chooseNat 0 5 (Nat.zero_le 5)
            return .lit n.val
        | ArithExpr.neg <$> rec k
        | do
            let l ← rec (k - 1)
            let r ← rec k
            tuned_choice% θ, ArithTuning.binop, (k + 1) =>
              | pure (.add l r)
              | pure (.mul l r)

/--
error: tuned_choice%: site expects 3 branches, got 2
-/
#guard_msgs in
example [MonadChoice m] (θ : Tuning) : m Nat :=
  tuned_choice% θ, ArithTuning.kind, 1 =>
    | pure 0
    | pure 1

/-! ### Swarm Testing Workload + Kernel-Checked Soundness, Completeness, Mass, Uniformity, Cost -/

inductive CounterOp where
  | inc
  | inc2
  | reset
  deriving Repr, DecidableEq, Inhabited

def evalCounterOps (ops : List CounterOp) : Nat :=
  ops.foldl (fun acc op => match op with | .inc => acc + 1 | .inc2 => acc + 2 | .reset => 0) 0

abbrev counterOpBranches [MonadChoice m] : List (m CounterOp) :=
  [pure CounterOp.inc, pure CounterOp.inc2, pure CounterOp.reset]

def genSwarmOps [MonadChoice m] (len : Nat) : m (List CounterOp) :=
  Choice.swarmReplicateM len counterOpBranches (List.cons_ne_nil _ _)

theorem genSwarmOps_soundAndComplete (len : Nat) :
    IsSoundAndComplete (genSwarmOps len) (fun ops => ops.length = len) := by
  intro ops
  unfold genSwarmOps
  rw [support_swarmReplicateM, support_replicateM]
  simp only [support_oneOf, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, support_pure]
  exact ⟨fun h => h.1, fun h => ⟨h, fun op _ => by cases op <;> simp⟩⟩

theorem genSwarmOps_isAlmostSure (len : Nat) :
    IsAlmostSure (genSwarmOps len : Dist (List CounterOp)) := by
  unfold genSwarmOps
  apply Dist.totalMass_swarmReplicateM
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> exact Dist.totalMass_pure _

theorem counterOpChoices_isUniform :
    IsUniform (Choice.elements [CounterOp.inc, CounterOp.inc2, CounterOp.reset] (List.cons_ne_nil _ _) : Dist CounterOp) :=
  Dist.isUniform_elements _ (List.cons_ne_nil _ _) (by simp)

theorem genInterval_isCostBounded (bound : Nat) :
    IsCostBounded (genInterval bound) 2 := by
  simp [IsCostBounded, CostDist.IsCostBounded, genInterval_expectedChoices]

theorem swarmSubsetOps_expectedChoices :
    (Choice.swarmSubset [CounterOp.inc, CounterOp.inc2, CounterOp.reset] (List.cons_ne_nil _ _) : CostDist _).expectedChoices = 3 :=
  CostDist.expectedChoices_swarmSubset _ (List.cons_ne_nil _ _)

theorem listOfOps_isCostBounded (maxLen : Nat) :
    IsCostBounded (Choice.listOf maxLen (Choice.elements [CounterOp.inc, CounterOp.inc2, CounterOp.reset] (List.cons_ne_nil _ _)))
      (1 + (maxLen : Rat) * 1) :=
  CostDist.isCostBounded_listOf maxLen
    (CostDist.totalMass_elements _ _)
    (by rw [CostDist.expectedChoices_elements]; decide)
    (CostDist.isCostBounded_elements _ _)

/-- Negative control: a signed (invalid) distribution with negative entry mass cannot satisfy `IsUniform`. -/
theorem signedDist_not_isUniform :
    ¬ ({ entries := [(0, (2 : Rat)), (1, (-1 : Rat))] } : Dist Nat).IsUniform := by
  intro hu
  have h1 : (0 : Rat) ≤ ({ entries := [(0, (2 : Rat)), (1, (-1 : Rat))] } : Dist Nat).prob 1 := hu.2.1 1
  have hval : ({ entries := [(0, (2 : Rat)), (1, (-1 : Rat))] } : Dist Nat).prob 1 = (-1 : Rat) := by
    simp [Dist.prob, Rat.zero_add]
  rw [hval] at h1
  exact absurd h1 (by decide)

/-- General swarm sublist completeness: cooperating pair `[inc, inc2]` (excluding suppressor `reset`)
is provably in the support of `Choice.swarmSubset`. -/
theorem swarmSubsetOps_pair_reachable :
    ∃ hp, (Choice.swarmSubset [CounterOp.inc, CounterOp.inc2, CounterOp.reset] (List.cons_ne_nil _ _) : Support _).pred
      ⟨[CounterOp.inc, CounterOp.inc2], hp⟩ :=
  support_swarmSubset_sublist _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil)))

/-- Worst-case choice-cost bound (`IsMaxCostBounded`) for `genSwarmOps len`: at most `3 + len` choices. -/
theorem genSwarmOps_isMaxCostBounded (len : Nat) :
    IsMaxCostBounded (genSwarmOps len) (3 + len * (1 + 0)) := by
  unfold genSwarmOps
  apply CostDist.isMaxCostBounded_swarmReplicateM
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> exact CostDist.isMaxCostBounded_pure _

/-- Expected choice-cost bound for `Choice.swarmList maxLen` over `counterOpBranches`. -/
theorem swarmListOps_isCostBounded (maxLen : Nat) :
    IsCostBounded (Choice.swarmList maxLen counterOpBranches (List.cons_ne_nil _ _))
      ((3 : Rat) + (1 + (maxLen : Rat) * (1 + 0))) := by
  apply CostDist.isCostBounded_swarmList maxLen (List.cons_ne_nil _ _)
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact CostDist.nonneg_pure _
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact CostDist.totalMass_pure _
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact CostDist.isCostBounded_pure _

-- Verify `tuning_schema` and `tuned_choice%` remain hygienic even if a namespace shadows `Hegel`.
namespace ShadowHegelHygiene
def Hegel : Nat := 0
tuning_schema LocalSchema where
  | branch => (2, 0), (1, 0)
def useLocal [MonadChoice m] (θ : _root_.Hegel.Tuning) : m Nat :=
  tuned_choice% θ, LocalSchema.branch, 0 =>
    | pure 1
    | pure 2
end ShadowHegelHygiene

/-! ## 2. Editor-Time `#genstats` Deterministic Checks (No Native C Engine Required) -/

/--
info: #genstats (genBST (Tuning.ofWeights #[1, 3]) 4 0 20) (40 draws)
  outcomes: 40 ok (100.0%), 0 discarded, 0 out-of-fuel
  diversity: 30 unique (75.0%)
  choices:   min=1  p25=1  p50=11  p75=18  p90=20  max=22  mean=10.8
  size:      min=1  p25=1  p50=11  p75=17  p90=19  max=21  mean=10.3
  head constructor:
    node    72.5% (29)
    leaf    27.5% (11)
  most common:
     27.5% (11)  Tests.Model.BST.leaf
  samples:
    Tests.Model.BST.node (Tests.Model.BST.node (Tests.Model.BST.node (Tests…
    Tests.Model.BST.node (Tests.Model.BST.node (Tests.Model.BST.node (Tests…
    Tests.Model.BST.node (Tests.Model.BST.node (Tests.Model.BST.leaf) 1 (Te…
-/
#guard_msgs in
#genstats (draws := 40) (seed := 7) (genBST (Tuning.ofWeights #[1, 3]) 4 0 20)

/-! Edge-case `#genstats` regression checks: indexed inductives (must not fail LCNF on `SizeOf`),
huge `Nat` (O(1) size without Peano stack overflow), `Empty` (0 constructors), functions (no `Repr`),
and duplicate macro expansion (no top-level env pollution). -/
inductive IndexedFin : Nat → Type where
  | z : IndexedFin 0
  | s {n : Nat} : IndexedFin n → IndexedFin (n + 1)
  deriving Repr

/--
info: #genstats (pure (.s .z) : StatGen (IndexedFin 1)) (5 draws)
  outcomes: 5 ok (100.0%), 0 discarded, 0 out-of-fuel
  diversity: 1 unique (20.0%)
  choices:   min=0  p25=0  p50=0  p75=0  p90=0  max=0  mean=0.0
  most common:
    100.0% (5)  Tests.Model.IndexedFin.s (Tests.Model.IndexedFin.z)
  samples:
    Tests.Model.IndexedFin.s (Tests.Model.IndexedFin.z)
    Tests.Model.IndexedFin.s (Tests.Model.IndexedFin.z)
    Tests.Model.IndexedFin.s (Tests.Model.IndexedFin.z)
-/
#guard_msgs in
#genstats (draws := 5) (seed := 0) (pure (.s .z) : StatGen (IndexedFin 1))

private def genLargeNat [MonadChoice m] : m Nat := do
  let x ← MonadChoice.chooseNat 5000000 5000001 (by omega)
  return x.val

/--
info: #genstats genLargeNat (5 draws)
  outcomes: 5 ok (100.0%), 0 discarded, 0 out-of-fuel
  diversity: 2 unique (40.0%)
  choices:   min=1  p25=1  p50=1  p75=1  p90=1  max=1  mean=1.0
  size:      min=5000000  p25=5000000  p50=5000001  p75=5000001  p90=5000001  max=5000001  mean=5000000.6
  most common:
     60.0% (3)  5000001
     40.0% (2)  5000000
  samples:
    5000001
    5000000
    5000000
-/
#guard_msgs in
#genstats (draws := 5) (seed := 0) genLargeNat

/--
info: #genstats (MonadChoice.fail : StatGen Empty) (5 draws)
  outcomes: 0 ok (0.0%), 5 discarded, 0 out-of-fuel
  diversity: 0 unique (-)
-/
#guard_msgs in
#genstats (draws := 5) (seed := 0) (MonadChoice.fail : StatGen Empty)

private def genAdder [MonadChoice m] : m (Nat → Nat) := do
  let k ← MonadChoice.chooseNat 0 3 (Nat.zero_le 3)
  return (· + k.val)

/--
info: #genstats genAdder (5 draws)
  outcomes: 5 ok (100.0%), 0 discarded, 0 out-of-fuel
  choices:   min=1  p25=1  p50=1  p75=1  p90=1  max=1  mean=1.0
-/
#guard_msgs in
#genstats (draws := 5) (seed := 0) genAdder

/-- Type with a `private` constructor in the same module must work cleanly under `#genstats`. -/
structure LocalOpaque where
  private mk ::
  value : Nat
  deriving Repr

private def genLocalOpaque [MonadChoice m] : m LocalOpaque := do
  let n ← MonadChoice.chooseNat 0 3 (Nat.zero_le 3)
  return ⟨n.val⟩

/--
info: #genstats genLocalOpaque (5 draws)
  outcomes: 5 ok (100.0%), 0 discarded, 0 out-of-fuel
  diversity: 4 unique (80.0%)
  choices:   min=1  p25=1  p50=1  p75=1  p90=1  max=1  mean=1.0
  most common:
     40.0% (2)  { value := 1 }
  samples:
    { value := 1 }
    { value := 2 }
    { value := 0 }
-/
#guard_msgs in
#genstats (draws := 5) (seed := 0) genLocalOpaque

local elab "twice_genstats_test" : command => do
  Lean.Elab.Command.elabCommand (← `(#genstats (draws := 4) (seed := 0) chooseBool))
  Lean.Elab.Command.elabCommand (← `(#genstats (draws := 4) (seed := 0) chooseBool))

#guard_msgs (drop info) in
twice_genstats_test

/--
info: 'Tests.Model.genBST_soundAndComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms genBST_soundAndComplete

/--
info: 'Tests.Model.genInterval_totalMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms genInterval_totalMass

/--
info: 'Tests.Model.genBST_totalMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms genBST_totalMass

/--
info: 'Tests.Model.genInterval_expectedChoices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms genInterval_expectedChoices

/--
info: 'Hegel.Model.Dist.prob_compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Dist.prob_compress

/--
info: 'Hegel.Model.CostDist.expectedChoices_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CostDist.expectedChoices_bind

/--
info: 'Tests.Model.genSwarmOps_soundAndComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms genSwarmOps_soundAndComplete

/--
info: 'Tests.Model.genSwarmOps_isAlmostSure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms genSwarmOps_isAlmostSure

/--
info: 'Tests.Model.counterOpChoices_isUniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms counterOpChoices_isUniform

/--
info: 'Tests.Model.swarmSubsetOps_expectedChoices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms swarmSubsetOps_expectedChoices

/--
info: 'Tests.Model.listOfOps_isCostBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms listOfOps_isCostBounded

/--
info: 'Tests.Model.swarmSubsetOps_pair_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms swarmSubsetOps_pair_reachable

/--
info: 'Tests.Model.genSwarmOps_isMaxCostBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms genSwarmOps_isMaxCostBounded

/--
info: 'Tests.Model.swarmListOps_isCostBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms swarmListOps_isCostBounded

/--
info: 'Hegel.Model.CostDist.isCostBounded_of_isMaxCostBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CostDist.isCostBounded_of_isMaxCostBounded

/-! ## 3. Runtime Verification Suite -/

private def require (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def settings : Settings :=
  { seed := some 42, maxExamples := 120, database := none }

def run : IO Unit := do
  -- A. Exact rational distributions (`Dist`, `Dist.compress`, and `CostDist`)
  let intervalDist : Dist (Nat × Nat) := genInterval 2
  require (intervalDist.totalMass == 1) s!"Expected totalMass=1, got {reprStr intervalDist.totalMass}"
  require (intervalDist.prob (0, 0) == 1 / 9) s!"Expected P(0,0)=1/9, got {reprStr (intervalDist.prob (0, 0))}"
  require (intervalDist.prob (2, 2) == 1 / 3) s!"Expected P(2,2)=1/3, got {reprStr (intervalDist.prob (2, 2))}"
  require (intervalDist.prob (2, 0) == 0) "Invalid interval must have exact probability 0"

  let bstDist : Dist BST := genBST (Tuning.ofWeights #[1, 2]) 2 0 1
  let bstCompressed := bstDist.compress
  require (bstCompressed.entries.length < bstDist.entries.length)
    s!"Dist.compress did not deduplicate entries: {bstCompressed.entries.length} vs {bstDist.entries.length}"
  require (bstCompressed.totalMass == 1 && bstCompressed.prob .leaf == bstDist.prob .leaf)
    "Dist.compress changed totalMass or leaf probability"

  let intervalCost : CostDist (Nat × Nat) := genInterval 2
  require (intervalCost.totalMass == 1) "CostDist mass mismatch"
  require (intervalCost.expectedChoices == 2) s!"Expected 2 choices, got {reprStr intervalCost.expectedChoices}"
  require (intervalCost.maxChoices == 2) s!"Expected maxChoices=2, got {intervalCost.maxChoices}"
  IO.println s!"ok: model/Dist, Dist.compress ({bstDist.entries.length} -> {bstCompressed.entries.length} entries), and CostDist"

  -- B. Same polymorphic `genBST` runs natively on `libhegel`, shrinks, and replays
  let defaultTuning := Tuning.ofWeights #[1, 4]
  let bstGen : Gen BST := genBST defaultTuning 4 0 20
  let bstSound ← checkGenerator "genBST soundness" bstGen (BST.checkBST 0 20)
    (fun t => #[("nodes", t.nodes.toFloat), ("depth", t.depth.toFloat)]) settings
  require bstSound.isSuccess bstSound.render
  require (bstSound.features.any (·.name == "nodes")) "checkGenerator missing nodes feature"

  -- Deliberately false property on `genBST`: shrinks to a minimal 2-node valid BST and replays.
  let bstFailProp : Property Unit := do
    let t ← Property.forAll bstGen "tree"
    assertProp! (t.nodes < 2)
  let bstFail ← check "genBST shrinks" bstFailProp settings
  require (bstFail.outcome == .failed && !bstFail.failures.isEmpty) bstFail.render
  let again ← replay bstFail.failures[0]!.blob bstFailProp settings
  require (again.status == .failed && again.annotations == bstFail.failures[0]!.annotations)
    s!"BST replay diverged: {reprStr again}"
  IO.println "ok: model/polymorphic genBST native execution, shrinking, and replay"

  -- C. Negative control for `checkGenerator`: deliberately buggy generator fails and shrinks.
  let buggyGen : Gen Nat := Gen.nat 0 50
  let badReport ← checkGenerator "buggy support" buggyGen (fun n => n < 10)
    (fun n => #[("n", n.toFloat)]) settings
  require (badReport.outcome == .failed && !badReport.failures.isEmpty) badReport.render
  require (badReport.failures[0]!.annotations == #["generated = 10"])
    s!"Expected shrunk support violation 10, got {badReport.render}"
  IO.println "ok: model/checkGenerator detects, shrinks, and reports invalid generators"

  -- D. `checkStrategy`: passes healthy strategy (even when property fails), isolates inner context,
  -- runs inner finalizers, and rejects high discards.
  let finalizerRuns ← IO.mkRef (0 : Nat)
  let goodStrat ← checkStrategy "healthy strategy with buggy property" (Gen.nat 0 20) (fun n => do
    Property.registerFinalizer (finalizerRuns.modify (· + 1))
    Property.label "inner-label-must-not-leak"
    Property.featureNat "inner-feature" n
    Property.signature "inner-sig"
    Property.assume (n % 2 == 0)
    -- Deliberate property failure must NOT fail the strategy check (it's an in-domain input).
    assertProp! (n < 5)
  ) 30.0 settings
  require goodStrat.isSuccess goodStrat.render
  require (!goodStrat.labels.any (·.name == "inner-label-must-not-leak"))
    s!"Inner label leaked into checkStrategy report: {reprStr goodStrat.labels}"
  require (goodStrat.features.isEmpty)
    s!"Inner feature leaked into checkStrategy report: {reprStr goodStrat.features}"
  require ((← finalizerRuns.get) == goodStrat.evaluations)
    s!"Inner finalizers did not run on every evaluation: {← finalizerRuns.get} vs {goodStrat.evaluations}"

  let sparseStrat ← checkStrategy "sparse strategy rejected" (Gen.nat 0 100) (fun n => do
    Property.assume (n == 0)
    assertProp! (n == 0)
  ) 50.0 settings
  require (sparseStrat.outcome == .error && sparseStrat.message.contains "Coverage requirement not met")
    s!"Sparse strategy must be rejected: {sparseStrat.render}"
  IO.println "ok: model/checkStrategy passes healthy domains, isolates inner context, and rejects sparse generators"

  -- E. Pure `StatGen` report (including 0-draws and 0-fuel edge cases) and runtime native `genStats`.
  let zeroDraws := GenStats.runStatGen (genInterval 5) "empty" { draws := 0, seed := 0 }
  require (zeroDraws.succeeded == 0 && zeroDraws.draws == 0 && !zeroDraws.render.isEmpty)
    "0-draw GenStats failed"
  let zeroFuel := GenStats.runStatGen (genInterval 5) "starved" { draws := 10, fuel := 0, seed := 0 }
  require (zeroFuel.succeeded == 0 && zeroFuel.outOfFuel == 10)
    s!"0-fuel GenStats expected 10 out-of-fuel: {reprStr zeroFuel}"
  -- Verify huge-magnitude floats render cleanly without integer conversion overflow.
  require (!(Telemetry.formatFloat1 1.0e100).isEmpty && Telemetry.formatFloat1 (-0.0) == "0.0")
    "formatFloat1 edge case failed"
  let pureStats := GenStats.runStatGen (genBST defaultTuning 4 0 20) "genBST"
    { draws := 100, seed := 7 } (size? := some BST.nodes) (repr? := some GenStats.reprLine)
    (ctor? := some fun t => match t with | .leaf => "leaf" | .node .. => "node")
  require (pureStats.succeeded == 100 && pureStats.discarded == 0 && pureStats.outOfFuel == 0)
    s!"Unexpected pureStats: {pureStats.render}"
  let pureJson ← IO.ofExcept (Lean.Json.parse pureStats.toJson.compress)
  require ((pureJson.getObjValAs? Nat "succeeded").toOption == some 100) "pureStats JSON mismatch"

  let nativeStats ← genStats "native genBST" bstGen 100 (size? := some BST.nodes)
    (category? := some fun t => match t with | .leaf => "leaf" | .node .. => "node") settings
  require (nativeStats.succeeded > 0 && nativeStats.render.contains "head constructor:")
    s!"Unexpected nativeStats:\n{nativeStats.render}"
  let nativeJson ← IO.ofExcept (Lean.Json.parse nativeStats.toJson.compress)
  require ((nativeJson.getObjValAs? String "label").toOption == some "native genBST")
    "nativeStats JSON mismatch"

  -- Verify `GenStats.Report.diff` (text + JSON) comparing biased vs balanced BST generators.
  let leafBiased := GenStats.runStatGen (genBST (Tuning.ofWeights #[10, 1]) 4 0 20) "leaf-biased"
    { draws := 120, seed := 7 } (size? := some BST.nodes) (repr? := some GenStats.reprLine)
    (ctor? := some fun t => match t with | .leaf => "leaf" | .node .. => "node")
  let nodeBiased := GenStats.runStatGen (genBST (Tuning.ofWeights #[1, 10]) 4 0 20) "node-biased"
    { draws := 120, seed := 7 } (size? := some BST.nodes) (repr? := some GenStats.reprLine)
    (ctor? := some fun t => match t with | .leaf => "leaf" | .node .. => "node")
  let gsDiff := GenStats.Report.diff leafBiased nodeBiased
  require ((gsDiff.sizesP50Delta.getD 0) > 0 && (gsDiff.uniqueDelta.getD 0) > 0)
    s!"Expected positive size and diversity deltas in GenStats.Report.diff:\n{gsDiff.render}"
  let some nodeCatDelta := gsDiff.categoryDeltas.find? (·.name == "node")
    | throw (IO.userError "Missing 'node' category delta in GenStats.Report.diff")
  require (nodeCatDelta.deltaPctTenths > 300)
    s!"Expected >30% increase in 'node' head constructor, got {reprStr nodeCatDelta}"
  let gsDiffJson ← IO.ofExcept (Lean.Json.parse gsDiff.toJson.compress)
  require ((gsDiffJson.getObjValAs? String "candidate_label").toOption == some "node-biased")
    s!"GenStats.ReportDiff JSON mismatch: {gsDiffJson.compress}"
  -- Boundary inputs for `GenStats.Report.diff`: 0-draw empty reports and disjoint categories.
  let emptyGsDiff := GenStats.Report.diff zeroDraws zeroDraws
  require (emptyGsDiff.drawsDelta == 0 && emptyGsDiff.categoryDeltas.isEmpty &&
    emptyGsDiff.choicesP50Delta.isNone && (Lean.Json.parse emptyGsDiff.toJson.compress).isOk)
    s!"Empty GenStats.Report.diff failed: {emptyGsDiff.render}"
  let disjBase : GenStats.Report := { label := "a", draws := 10, succeeded := 10, categories := #[("onlyA", 10)] }
  let disjCand : GenStats.Report := { label := "b", draws := 10, succeeded := 10, categories := #[("onlyB", 10)] }
  let disjGsDiff := GenStats.Report.diff disjBase disjCand
  require (disjGsDiff.categoryDeltas.size == 2 &&
    disjGsDiff.render.contains "onlyA: 100.0% -> 0.0% (-100.0%" &&
    disjGsDiff.render.contains "onlyB: 0.0% -> 100.0% (+100.0%" &&
    (Lean.Json.parse disjGsDiff.toJson.compress).isOk)
    s!"Disjoint GenStats.Report.diff failed:\n{disjGsDiff.render}"
  IO.println "ok: model/GenStats pure, native, diff (text + JSON), and JSON export"

  -- F. `Tuning` JSON round-trip and runtime `hillClimbTuning`.
  let sched : Tuning := { schedules := #[(10, 0), (1, 0)] }
  let parsedSched ← IO.ofExcept ((Tuning.fromJson? sched.toJson).mapError IO.userError)
  require (parsedSched == sched) s!"Tuning JSON round-trip failed: {reprStr parsedSched}"

  -- Start heavily biased toward `.leaf` (10:1) and hill-climb toward larger trees (mean node count).
  let meanNodes (xs : Array BST) : Float :=
    if xs.isEmpty then 0.0
    else (xs.foldl (fun acc (t : BST) => acc + t.nodes) 0).toFloat / xs.size.toFloat
  let tuned ← hillClimbTuning (fun θ => genBST θ 4 0 20) sched meanNodes
    (rounds := 3) (drawsPerEval := 60) settings
  require (tuned.bestScore > tuned.initialScore && tuned.improvements > 0)
    s!"Expected hillClimbTuning to improve mean nodes: {reprStr tuned}"
  -- Verify tuned generator STILL passes BST soundness check!
  let tunedSound ← checkGenerator "tuned genBST soundness" (genBST tuned.best 4 0 20)
    (BST.checkBST 0 20) (settings := settings)
  require tunedSound.isSuccess tunedSound.render

  -- Verify `hillClimbTuning` deduplicates neighbor candidates (1 initial + 6 unique = 7 for #[(1,0),(1,0)]).
  let dedupRes ← hillClimbTuning (fun θ => Gen.frequencyTuned θ 0 1 #[pure 0, pure 1])
    { schedules := #[(1, 0), (1, 0)] } (fun _ => 1.0) (rounds := 1) (drawsPerEval := 5) settings
  require (dedupRes.evaluations == 7)
    s!"Expected 7 evaluations (no duplicate neighbors), got {dedupRes.evaluations}"

  -- Verify `Choice.boundedFix` constructs deep multi-branch `Gen` without exponential blowup,
  -- and `Tuning.Schema` + `hillClimbTuning` optimize a 2-site generator cleanly.
  let (arithSchema, arithInit) := arithSchemaAndInit
  require (arithSchema.totalEntries == 5 && (arithSchema.site? `binop).map (·.offset) == some 3)
    s!"Unexpected arithSchema: {reprStr arithSchema}"
  let deepGen : Gen ArithExpr := genArithExpr arithInit 22
  require (deepGen.apLeaves == 1) "Deep boundedFix generator construction failed"
  let arithScore (xs : Array ArithExpr) : Float :=
    if xs.isEmpty then 0.0
    else (xs.foldl (fun acc (e : ArithExpr) => acc + e.mulCount) 0).toFloat / xs.size.toFloat
  let arithTuned ← hillClimbTuning (fun θ => genArithExpr θ 4) arithInit arithScore
    (rounds := 3) (drawsPerEval := 50) settings
  require (arithTuned.bestScore > arithTuned.initialScore && arithTuned.improvements > 0)
    s!"Expected multi-site hillClimbTuning to increase mulCount: {reprStr arithTuned}"
  let schemaRendered := arithSchema.render arithTuned.best
  require (schemaRendered.contains "kind" && schemaRendered.contains "binop")
    s!"Schema.render missing site names:\n{schemaRendered}"
  let schemaJson ← IO.ofExcept (Lean.Json.parse (arithSchema.toJson arithTuned.best).compress)
  require ((schemaJson.getObjValAs? (Array Lean.Json) "sites").toOption.map (·.size) == some 2)
    "Schema.toJson site count mismatch"
  IO.println s!"ok: model/Tuning Schema, boundedFix laziness, and multi-site hillClimbTuning ({arithTuned.initialScore} -> {arithTuned.bestScore})"

  -- G. Swarm Testing: breaks suppressor (`reset`) to reach deep state and shrinks the active feature mask.
  let swarmProp : Property Unit := do
    let ops ← Property.forAll (genSwarmOps 14 : Gen (List CounterOp)) "ops"
    assertProp! (evalCounterOps ops < 18)
  let swarmRep ← check "swarm testing suppresses reset and shrinks" swarmProp
    { settings with maxExamples := 80 }
  require (swarmRep.outcome == .failed && !swarmRep.failures.isEmpty)
    s!"Swarm testing failed to trigger deep counter bug: {swarmRep.render}"
  let swarmReplay ← replay swarmRep.failures[0]!.blob swarmProp settings
  require (swarmReplay.status == .failed && swarmReplay.annotations == swarmRep.failures[0]!.annotations)
    s!"Swarm counterexample replay diverged: {reprStr swarmReplay}"
  -- Verify `swarmWithTuned` runs natively and preserves `Dist.totalMass = 1`.
  let tunedSwarmDist : Dist (List CounterOp) :=
    Choice.swarmWithTuned (Tuning.ofWeights #[1, 2, 1]) 0 0 counterOpBranches (List.cons_ne_nil _ _)
      (Choice.replicateM 2)
  require (tunedSwarmDist.totalMass == 1) s!"swarmWithTuned totalMass != 1: {reprStr tunedSwarmDist.totalMass}"
  let tunedSwarmSamples ← samples 20
    (Choice.swarmWithTuned (Tuning.ofWeights #[1, 2, 1]) 0 0 counterOpBranches (List.cons_ne_nil _ _)
      (Choice.listOf 4) : Gen (List CounterOp))
    settings
  require (!tunedSwarmSamples.isEmpty && tunedSwarmSamples.all (·.length ≤ 4))
    "swarmWithTuned native sampling failed"
  IO.println "ok: model/Swarm Testing suppressor reachability, shrinking, replay, and swarmWithTuned"

end Tests.Model

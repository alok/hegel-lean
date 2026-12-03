import Hegel
open Hegel

namespace LeanExamples

structure IndexedValue where
  bound : Nat
  index : Fin (bound + 1)
  valid : index.val ≤ bound
  deriving Repr, Arbitrary

@[hegel_test] def reverseTwice : Property Unit :=
  property% (fun xs : List Nat => xs.reverse.reverse == xs)

@[hegel_test] def dependentData : Property Unit :=
  property% (fun value : IndexedValue => decide (value.index.val ≤ value.bound))

@[hegel_test] def evenNumbers : Property Unit := do
  let n ← forAll! (Gen.subtype (fun n : Nat => n % 2 = 0) (Gen.nat 0 100))
  -- `n.property` is a proof usable by Lean, including after shrinking and replay.
  assertProp! ((n.val + 2) % 2 = 0)

theorem headMatchesHeadD (xs : List Nat) (h : xs ≠ []) : xs.head h = xs.headD 0 := by
  cases xs with
  | nil => contradiction
  | cons _ _ => rfl

@[hegel_test] def checkedSpec : Property Unit :=
  spec_check% (size := 12) headMatchesHeadD

/-- A polymorphic generator written once: proved sound & complete via `Model.Support`,
inspected in the editor via `#genstats`, and executed natively on `libhegel` below. -/
def genOrderedPair [MonadChoice m] (bound : Nat) : m (Nat × Nat) := do
  let a ← MonadChoice.chooseNat 0 bound (Nat.zero_le bound)
  let b ← MonadChoice.chooseNat 0 bound (Nat.zero_le bound)
  return (min a.val b.val, max a.val b.val)

theorem genOrderedPair_soundAndComplete (bound : Nat) :
    Model.IsSoundAndComplete (genOrderedPair bound) (fun p => p.1 ≤ p.2 ∧ p.2 ≤ bound) := by
  intro ⟨lo, hi⟩
  simp only [genOrderedPair, Model.support_bind, Model.support_chooseNat, Model.support_pure, true_and]
  constructor
  · rintro ⟨a, b, hpair⟩
    cases hpair
    have ha := a.property.2
    have hb := b.property.2
    omega
  · rintro ⟨hle, hbd⟩
    refine ⟨⟨lo, Nat.zero_le lo, Nat.le_trans hle hbd⟩, ⟨hi, Nat.zero_le hi, hbd⟩, ?_⟩
    simp [Nat.min_eq_left hle, Nat.max_eq_right hle]

@[hegel_test] def observableOrderedPair : Property Unit := do
  let (lo, hi) ← forAll! (genOrderedPair 20)
  Property.classify (lo == hi) "degenerate"
  Property.cover! (lo < hi) "non-empty" 20.0
  Property.featureNat "span" (hi - lo)
  assertProp! (lo ≤ hi ∧ hi ≤ 20)

end LeanExamples

def main : IO UInt32 :=
  runTests ((hegel_suite% in LeanExamples).map fun test =>
    { test with settings := { database := none, seed := some 42 } })

import Hegel.Gen.Standard
import Lean.Data.Json

/-!
# Runtime-Addressable Generator Weight Schedules (`Tuning`)

Inspired by Basalt's `Basalt.Tuning`: a generator's branch weights live in an ordinary runtime
value `Tuning` rather than hardcoded constants, so an interactive user or agentic optimization loop
can adjust generator distributions without recompiling Lean.

Each entry `(base, slope)` gives an affine weight in recursion depth `d`:
`max base 1 + d * slope`. Because every weight is provably `≥ 1` (`Tuning.weight_pos`), changing
`Tuning` can bias sampling toward deeper or shallower branches without ever zeroing out a branch or
invalidating generator soundness/completeness proofs.
-/

namespace Hegel

/-- Runtime weight schedule for generator branch sites. Entry `(a, b)` yields weight
`max a 1 + d * b` at recursion depth `d`. A constant weight is `(a, 0)`. -/
structure Tuning where
  schedules : Array (Nat × Nat) := #[]
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Metadata describing one tunable branch site in a generator. -/
structure Tuning.Site where
  name : Lean.Name
  offset : Nat
  arity : Nat
  holes : Array Nat := #[]
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Tuning

/-- Weight of flat schedule index `index` at recursion depth `depth`. Always at least 1. -/
def weight (θ : Tuning) (index depth : Nat) : Nat :=
  let p := θ.schedules.getD index (1, 0)
  max p.1 1 + depth * p.2

/-- Every tuned weight is strictly positive for all schedules, indices, and depths. -/
theorem weight_pos (θ : Tuning) (index depth : Nat) : 0 < θ.weight index depth := by
  simp only [weight]
  omega

/-- Every tuned weight is at least 1. -/
theorem weight_ge_one (θ : Tuning) (index depth : Nat) : 1 ≤ θ.weight index depth :=
  weight_pos θ index depth

/-- Weights are monotonically non-decreasing in recursion depth. -/
theorem weight_mono_depth (θ : Tuning) (index : Nat) {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    θ.weight index d₁ ≤ θ.weight index d₂ := by
  simp only [weight]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- Build a constant (depth-independent) weight schedule from positive weights. -/
def ofWeights (weights : Array Nat) : Tuning :=
  { schedules := weights.map fun w => (w, 0) }

/-- Serialize a `Tuning` schedule to JSON for external search or agentic tuning loops. -/
def toJson (θ : Tuning) : Lean.Json :=
  Lean.Json.mkObj [
    ("schedules", Lean.Json.arr (θ.schedules.map fun (a, b) =>
      Lean.Json.arr #[Lean.Json.num a, Lean.Json.num b]))
  ]

/-- Parse a `Tuning` schedule from JSON (`{"schedules": [[a, b], ...]}`). -/
def fromJson? (json : Lean.Json) : Except String Tuning := do
  let arr ← json.getObjValAs? (Array Lean.Json) "schedules"
  let mut schedules : Array (Nat × Nat) := #[]
  for entry in arr do
    let pair ← entry.getArr?
    if pair.size != 2 then
      throw s!"Tuning.fromJson?: expected 2-element [base, slope] pair, got {entry.compress}"
    let a ← pair[0]!.getNat?
    let b ← pair[1]!.getNat?
    schedules := schedules.push (a, b)
  return { schedules }

end Tuning

namespace Gen

/-- Choose among `choices` using runtime affine weights from `θ` starting at `offset` and
recursion depth `depth`. Every weight is provably positive via `Tuning.weight_pos`. -/
def frequencyTuned (θ : Tuning) (offset depth : Nat) (choices : Array (Gen α)) : Gen α :=
  if choices.isEmpty then
    validation "frequencyTuned" "Gen.frequencyTuned: choices must be nonempty"
  else
    let weighted := choices.mapIdx fun i gen => (θ.weight (offset + i) depth, gen)
    frequency weighted

end Gen
end Hegel

import BlockFlow.MaxFlow.GridRoundDecision

/-!
# Executable grid-exit examples

These small exact-rational examples exercise the requested
scalar operations, the common-grid floor (including a negative
anchor-relative price), the integer exit test, its retry and
negative replies, and the actual G6b positive witness.
-/

namespace BlockFlow.MaxFlow.GridExitExamples

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding BlockFlow.Impl.GridExit

/-- Interpret only the rational scalar operations used by the
rounded exit. An unexpected nonlinear scalar request fails the test. -/
def rationalReply : (q : OpQ ℚ) → Option (OpRet ℚ q)
  | .const c => some c
  | .add a b => some (a + b)
  | .sub a b => some (a - b)
  | .mul a b => some (a * b)
  | .div a b => some (a / b)
  | .abs a => some (|a| : ℚ)
  | .le a b => some (decide (a ≤ b))
  | .H _ => none
  | .Hinv _ => none

/-- Evaluate the path against exact rational replies and count
the opaque questions made on that path. -/
def runRational {A : Type} : Method (OpRet ℚ) A → Option (A × ℕ)
  | .done a => some (a, 0)
  | .call q k => do
    let r ← rationalReply q
    let (a, count) ← runRational (k r)
    pure (a, count + 1)

def smallScalars : Scalars ℚ 2 1 :=
  ⟨#v[1], #v[1], #v[1000000, (999998 : ℚ) + 1 / 2], 1, 0⟩

/-- info: some (#[4], #[0, -6], 142, 38) -/
#guard_msgs in
#eval do
  let (z, count) ← runRational (roundVectorsM ⟨4, 16, 5⟩ #v[2] smallScalars)
  pure (z.value.blend.toArray, z.value.price.toArray, z.cost, count)

def forward : Euler.Input 2 1 := ⟨#v[0], #v[1], #v[true]⟩
def backward : Euler.Input 2 1 := ⟨#v[1], #v[0], #v[true]⟩

def problem (x : Euler.Input 2 1) : Input where
  n := 2
  m := 1
  G := storedGraph x
  cap := fun _ => 2
  s := 0
  t := 1
  s_ne_t := by decide

def describe {P : Input} : P.GridReply → String
  | .retry => "retry"
  | .no => "no"
  | .yes f => s!"yes {f.toArray}"

def integerYes : Charged (problem forward).GridReply :=
  (problem forward).gridDecisionFromInputPlan forward #v[2] 1 2
    #v[4,0,0,0,0,0,0] #v[0,0]

/-- info: "yes #[1]" -/
#guard_msgs in
#eval describe integerYes.value

/-- info: "retry" -/
#guard_msgs in
#eval describe ((problem forward).gridDecisionFromInputPlan forward #v[2] 1 2
  #v[0,0,0,0,0,4,0] #v[0,0]).value

/-- info: "no" -/
#guard_msgs in
#eval describe ((problem backward).gridDecisionFromInputPlan backward #v[2] 1 2
  #v[0,0,0,0,0,4,0] #v[0,4]).value

/-- info: true -/
#guard_msgs in
#eval integerYes.cost ≤ (problem forward).gridDataBudget 2 + (problem forward).gridDecisionBudget 2

def directScalars : Scalars ℚ 2 7 :=
  ⟨#v[1,0,0,0,0,0,0], #v[1,1,1,1,1,1,1], #v[0,0], 1, 0⟩

def auxiliaryScalars (prices : Vector ℚ 2) : Scalars ℚ 2 7 :=
  ⟨#v[0,0,0,0,0,1,0], #v[1,1,1,1,1,33,1], prices, 1, 0⟩

/-- Run the actual D12 plus exact-grid decision path on a small
represented rational point and the exact retained data. -/
def roundExample (x : Euler.Input 2 1) (scalars : Scalars ℚ 2 7) :
    Option (String × Bool × Bool) := do
  let P := problem x
  let data := (P.gridDataPlan x #v[2] 1 100).value
  let (out, count) ← runRational (P.roundGridDecisionM x data 1 scalars)
  pure (describe out.value, decide (out.cost ≤ P.roundGridDecisionBudget 1),
    decide (count = P.roundGridAskBudget 1))

/-- info: some ("yes #[1]", true, true) -/
#guard_msgs in
#eval roundExample forward directScalars

/-- info: some ("retry", true, true) -/
#guard_msgs in
#eval roundExample forward (auxiliaryScalars #v[0,0])

/-- info: some ("no", true, true) -/
#guard_msgs in
#eval roundExample backward (auxiliaryScalars #v[0,1])

end BlockFlow.MaxFlow.GridExitExamples

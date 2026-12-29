import Engine.FixedGridDyadic
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! Quotient-logarithm and capped-power calls inside the signed-grid
piecewise-affine evaluator. The forward evaluator computes its level
from the input, and its cap is a simple sum of input numerators. The
inverse receives an explicit cap, whose adequacy is a separate premise
of the real interpretation. All resulting words have checked
polynomial growth on every finite input. -/

namespace Engine.FixedGrid.Dyadic

abbrev ForwardInput := Nat × Parts
abbrev InverseInput := Nat × Nat × Parts

private def forwardData (x : ForwardInput) : Nat × Nat :=
  (magnitude (normalize x.2) + x.1, x.1)

/-- Carry the original signed input through the two arithmetic calls. -/
def forwardPlan : Algorithm (fun x : ForwardInput => forward x.1 x.2) :=
  let init := (Library.ratioLengthPlan.first ForwardInput).prepare
    (fun x => (forwardData x,x))
  let power := (Library.cappedPowerPlan.first (Nat × ForwardInput)).prepare
    (fun x : Nat × ForwardInput => ((x.1,(forwardData x.2).1),x))
  ((init.thenDo power).map (fun z =>
    signed z.2.2.2 ((forwardData z.2.2).1 / z.1 + z.2.1 * z.2.2.1 - z.2.2.1))).congr
    (fun _ => rfl)

@[simp] theorem forwardPlan_cost (x : ForwardInput) :
    forwardPlan.cost x = 4 * level x.1 (magnitude (normalize x.2)) + 9 := by
  change 1 + (2 * level x.1 (magnitude (normalize x.2)) + 3) +
    (1 + (2 * level x.1 (magnitude (normalize x.2)) + 3)) + 1 = _
  omega

/-- The inverse computes the branch by a natural quotient and supplies the
caller cap to the bounded-power plan. -/
def inversePlan : Algorithm (fun x : InverseInput => inverse x.1 x.2.1 x.2.2) :=
  let init := Algorithm.act (fun x : InverseInput =>
    (inverseLevel x.1 (magnitude (normalize x.2.2)), x))
  let power := (Library.cappedPowerLogPlan.first (Nat × InverseInput)).prepare
    (fun x : Nat × InverseInput => ((x.1,x.2.2.1),x))
  ((init.thenDo power).map (fun z =>
    signed z.2.2.2.2 (z.1 * (magnitude (normalize z.2.2.2.2) + z.2.2.1 -
      z.2.1 * z.2.2.1) - z.2.2.1))).congr (fun _ => rfl)

@[simp] theorem inversePlan_cost (x : InverseInput) :
    inversePlan.cost x = 2 * (x.2.1.log2 + 1) + 6 := by
  change 1 + (1 + (2 * (x.2.1.log2 + 1) + 3)) + 1 = _
  omega

open MachineKit.Control in
local instance ratioGrowth {X : Type} [Formalgo.Code X Nat]
    {n d : X → Nat} [Growth n] : Growth (fun x => Library.ratioLength (n x) (d x)) :=
  Growth.of_le (g := n) (fun x => (Nat.log2_le_self _).trans (Nat.div_le_self (n x) (d x)))

open MachineKit.Control in
local instance forwardMagnitudeGrowth :
    Growth (fun x : ForwardInput => magnitude (normalize x.2)) :=
  Growth.of_le (g := fun x => x.2.1 + x.2.2) (fun x => normalize_magnitude x.2)

theorem forwardSolves : forwardPlan.kernel.Solves (fun x y => y = forward x.1 x.2)
    (fun x => 4 * level x.1 (magnitude (normalize x.2)) + 9) := by
  simpa only [← forwardPlan_cost] using forwardPlan.correct

theorem inverseSolves : inversePlan.kernel.Solves (fun x y => y = inverse x.1 x.2.1 x.2.2)
    (fun x => 2 * (x.2.1.log2 + 1) + 6) := by
  simpa only [← inversePlan_cost] using inversePlan.correct

build_word forwardCompiled from forwardSolves
build_word inverseCompiled from inverseSolves

end Engine.FixedGrid.Dyadic

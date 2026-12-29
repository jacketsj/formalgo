import BlockFlow.Impl.Finite.OuterPoint
import BlockFlow.Ipm.Driver.Controller

/-! Represented point across stage boundaries. Penalty-halving and
penalty-removal keep all point fields, while an objective doubling
only scales the three price vectors by two, exactly on the grid. -/

namespace BlockFlow.Impl.Finite.Outer

open BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.Start
open BlockFlow.Algo Engine

variable {I : BlockInstance} (d : LinearProblem I)

/-- The exact finite doubling equals the mathematical stage-entry
point with the prescribed price scaling. -/
-- Sketch: Every primal numerator is retained and every signed
-- price numerator is doubled exactly on the common grid.
theorem doublePrices_model (p : PointData I.n I.m I.J) (S : ℕ) (k : ℕ) :
    p.doublePricesPlan.value.model S (d.schedule.stage (.objective (k+1))) (9*I.m) =
      enterStage d.schedule (.objective (k+1)) (p.primal S) (fun i => 2*p.prices S i) := by
  unfold PointData.model enterStage
  congr 1
  exact funext (p.doublePricesPlan_prices S)

/-- Halving changes only the exact stage data and resets the
public accuracy target. The stored point already satisfies the
invariant after this transition. -/
-- Sketch: Apply the original stage transfer to the decoded
-- represented point with the current end-of-stage accuracy.
theorem halve_active (p : PointData I.n I.m I.J) (S : ℕ) (k : ℕ)
    (hk : k < d.schedule.halvings)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε (.penalty k) 0
      (p.model S (d.schedule.stage (.penalty k)) (d.schedule.gamma 0))) :
    ActiveInv d.schedule (costGrad I.totalCost) d.ε (.penalty (k+1)) d.schedule.refinements
      (p.model S (d.schedule.stage (.penalty (k+1))) (9*I.m)) := by
  exact inv_step d.bounds d.facts (s := .active (.penalty k) 0
    (p.model S (d.schedule.stage (.penalty k)) (d.schedule.gamma 0))) hs (.halve k hk _)

/-- Dropping the remaining penalty also retains all represented
coordinates, and starts the first objective stage. -/
-- Sketch: Apply the exact mathematical drop transition.
theorem drop_active (p : PointData I.n I.m I.J) (S : ℕ)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε (.penalty d.schedule.halvings) 0
      (p.model S (d.schedule.stage (.penalty d.schedule.halvings)) (d.schedule.gamma 0))) :
    ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective 0) d.schedule.refinements
      (p.model S (d.schedule.stage (.objective 0)) (9*I.m)) := by
  exact inv_step d.bounds d.facts (s := .active (.penalty d.schedule.halvings) 0
    (p.model S (d.schedule.stage (.penalty d.schedule.halvings)) (d.schedule.gamma 0))) hs (.drop _)

/-- A verified failed stage exit grants the mathematical next
stage invariant, which holds for the actual doubled price arrays. -/
-- Sketch: Replace the represented output by its exact mathematical
-- stage-entry interpretation. Any valid exit checker can provide
-- the same failed-decision premise.
theorem double_active (p : PointData I.n I.m I.J) (S : ℕ) (k : ℕ)
    (hnext : ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective (k+1))
      d.schedule.refinements (enterStage d.schedule (.objective (k+1))
        (p.primal S) (fun i => 2*p.prices S i))) :
    ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective (k+1)) d.schedule.refinements
      (p.doublePricesPlan.value.model S (d.schedule.stage (.objective (k+1))) (9*I.m)) := by
  rw [doublePrices_model]
  exact hnext

end BlockFlow.Impl.Finite.Outer

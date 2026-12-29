import BlockFlow.Ipm.Driver.BoundedOracle
import BlockFlow.Ipm.Driver.LinearFacts

/-!
# L6: linear singleton problem at a fixed data scale

Bundle the data used by all reachable calls to the bounded cut
provider. Paper §§5–6. The input supplies one scale for the entire
solve. The schedule, stage facts, and trim range follow from it.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature

/-- Inputs and hypotheses of the linear singleton-block driver. -/
structure LinearProblem (I : BlockInstance) where
  f0 : Fin I.m → ℝ
  L : ℝ
  ε : ℝ
  δ : ℝ
  R : ℝ
  w : Fin I.J → ℝ
  feasible : I.StrictlyFeasible f0
  curvature : CurvatureBound L I.totalCost
  connected : I.G.Connected
  edges : 1 ≤ (I.m : ℝ)
  eps_pos : 0 < ε
  eps_le : ε ≤ 1
  delta_pos : 0 < δ
  linear : ∀ z, costGrad I.totalCost z = w
  singleton : Function.Bijective I.block
  data : DataBounds I f0 L ε δ R

namespace LinearProblem

variable {I : BlockInstance} (d : LinearProblem I)

/-- Uniform stage schedule for these data. -/
noncomputable abbrev schedule := chosenSchedule I d.f0 d.L d.R

-- Sketch: Apply the explicit chosen schedule estimates.
theorem bounds : ScheduleBounds d.schedule d.ε d.δ (precision d.R) :=
  chosen_schedule_bounds d.feasible d.curvature d.edges d.eps_pos d.eps_le d.delta_pos d.data

-- Sketch: The linear gradient supplies the stage facts at this common scale.
theorem facts : StageFacts d.schedule (costGrad I.totalCost) (liftStart I d.f0)
    d.ε d.δ (precision d.R) :=
  linear_stageFacts d.feasible d.curvature d.w d.linear d.edges
    d.eps_pos d.eps_le d.delta_pos d.data

-- Sketch: Apply the active-point estimate after the actual trim.
theorem inRange {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    {lam : Fin I.J → ℝ} (ht : TrimOK s lam) :
    InRange I d.R (trimState s lam).X :=
  trimmed_point_bounds d.feasible d.curvature d.edges d.data hs ht

end LinearProblem
end BlockFlow.Ipm.Driver

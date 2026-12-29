import BlockFlow.Ipm.Driver.BoundedOracle
import BlockFlow.Ipm.Nonlinear.Facts
import BlockFlow.Ipm.Nonlinear.Trim

/-!
# L6: general block problem at a fixed data scale

Bundle the data used by all reachable calls to the bounded cut
provider. Paper §§5–6. The input supplies one scale for the entire
solve. The schedule, stage facts, and trim range follow from it.
-/

namespace BlockFlow.Ipm.Nonlinear

open Driver BlockFlow.Ipm.Start BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature

/-- Inputs and hypotheses of the general block driver. -/
structure Problem (I : BlockInstance) where
  f0 : Fin I.m → ℝ
  L : ℝ
  ε : ℝ
  δ : ℝ
  R : ℝ
  feasible : I.StrictlyFeasible f0
  curvature : CurvatureBound L I.totalCost
  connected : I.G.Connected
  edges : 1 ≤ (I.m : ℝ)
  eps_pos : 0 < ε
  eps_le : ε ≤ 1
  delta_pos : 0 < δ
  size : (I.n + I.m : ℝ) ≤ R
  data : DataBounds I f0 L ε δ R

namespace Problem

variable {I : BlockInstance} (d : Problem I)

/-- Uniform stage schedule for these data. -/
noncomputable abbrev schedule := chosenSchedule I d.f0 d.L d.R

-- Sketch: Apply the explicit chosen schedule estimates.
theorem bounds : ScheduleBounds d.schedule d.ε d.δ (precision d.R) :=
  chosen_schedule_bounds d.feasible d.curvature d.edges d.eps_pos d.eps_le d.delta_pos d.data

-- Sketch: Apply the nonlinear stage and exit estimates at this common scale.
theorem facts : StageFacts d.schedule (costGrad I.totalCost) (liftStart I d.f0)
    d.ε d.δ (precision d.R) :=
  stageFacts d.feasible d.curvature d.edges
    d.eps_pos d.eps_le d.delta_pos d.data

-- Sketch: Apply the active-point estimate after the actual trim.
theorem inRange {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    {lam : Fin I.J → ℝ} (ht : TrimOK s lam) :
    InRange I d.R (trimState s lam).X :=
  trimmed_point_bounds d.feasible d.curvature d.edges d.data hs ht

-- Sketch: Each trim uses only the grouping and current state.
theorem trim {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s) :
    TrimOK s (multipliers d.R s) :=
  multipliers_ok d.feasible d.curvature d.edges d.data hs

-- Sketch: Apply the balanced exit estimate at the uniform precision.
theorem margin : MarginService d.schedule (costGrad I.totalCost)
    d.ε d.δ (precision d.R) (exitMargin d.R) :=
  Exit.margin_service d.feasible d.curvature d.edges d.delta_pos d.data

/-- Select all numeric bounds from the input itself. -/
noncomputable def ofInput {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
    (hf : I.StrictlyFeasible f₀) (hc : CurvatureBound L I.totalCost)
    (hg : I.G.Connected) (hm : 1 ≤ (I.m : ℝ))
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) : Problem I where
  f0 := f₀
  L := L
  ε := ε
  δ := δ
  R := max 2 (I.R f₀ L ε δ)
  feasible := hf
  curvature := hc
  connected := hg
  edges := hm
  eps_pos := he
  eps_le := he'
  delta_pos := hd
  size := by
    unfold BlockInstance.R
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)) (le_max_right _ _)
  data := dataBounds_of_R f₀ L ε δ

end Problem
end BlockFlow.Ipm.Nonlinear

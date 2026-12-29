import BlockFlow.Impl.Settings.CallWork
import BlockFlow.Impl.Settings.Model
import BlockFlow.MaxFlow.Online.ServiceSpec

/-!
# Rational settings on every active reduced problem

Identify the rational shape settings with the actual trimmed target
and represented dimensions. Prepare the concrete numerical call with
these parameters, retaining the exact proof-only builder representation.
-/

namespace BlockFlow.Impl.Settings

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Driver.LinearProblem BlockFlow.Ipm.Loop
open BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level BlockFlow.Impl.Runtime
open BlockFlow.Impl.Stage BlockFlow.Impl.Sampling BlockFlow.Impl.Online
open BlockFlow.Algo

variable {I : BlockInstance} (d : LinearProblem I)

/-- The reduced instance has one price group per edge. -/
theorem reduced_dim (hJ : I.J = I.m) (count : ℕ) :
    (dim I.m count : ℝ) = refineDimension I count := by
  rw [refineDimension_eq, hJ]
  unfold dim
  push_cast
  ring

/-- Public shape of an active reduced refinement. -/
noncomputable def reducedShape (r count : ℕ) : Shape := ⟨I.m, scaleBits d.R, r, count⟩

variable {p : Phase} {r : ℕ} {s : IpmState I}
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
variable (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)

/-- The actual inflated error target equals the public countdown formula. -/
-- Sketch: Trim multiplies Γ by five, and the schedule fixes Γ exactly.
theorem reduced_gamma (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s) : (trimState s (d.multipliers s)).Γ =
    gamma I.m (169 * scaleBits d.R - r) := by
  change 5 * s.Γ = _
  rw [hs.gamma_eq]
  unfold Schedule.gamma gamma
  change 5 * (9 * (I.m : ℝ) / 2 ^ (169 * scaleBits d.R - r)) = _
  ring

/-- The rational shape parameters satisfy the actual call contract. -/
-- Sketch: Substitute the reduced dimensions and actual trimmed
-- target in the dyadic parameter theorem.
theorem reduced_params_valid (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    (hJ : I.J = I.m) (hL : d.L = 1) (hε : d.ε = 1) :
    (shapeParams a (reducedShape d r cuts.length)).Valid I.m
      (trimState s (d.multipliers s)).Γ d.L d.ε (cutQuality d.R a)
      (refineDimension I cuts.length) := by
  rw [reduced_gamma d hs, ← reduced_dim hJ cuts.length, hL, hε]
  have hm : 0 < I.m := by
    have hd := d.edges
    exact_mod_cast (show (0 : ℝ) < I.m by linarith)
  exact params_valid I.m (169 * scaleBits d.R - r) cuts.length
    (shapeQuality a (reducedShape d r cuts.length)) hm

variable (hc : CutCoords.SparseGuarantee (splitGraph I.G)
  (splitWeights I (trimState s (d.multipliers s)).X) cuts (cutQuality d.R a)
  (cutOverlap d.R))

/-- Actual prepared mathematical call using the rational shape settings. -/
noncomputable def reducedCall (hJ : I.J = I.m) (hL : d.L = 1) (hε : d.ε = 1)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)
    (hc : CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s (d.multipliers s)).X) cuts (cutQuality d.R a)
      (cutOverlap d.R)) : LinearCallInput s d.w d.L d.ε hs.ipm.1.tau_pos.le :=
  prepareWith d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
    d.singleton hs (d.multipliers_ok hs) cuts (by linarith [cutQuality_one d.R a]) hc
    (shapeParams a (reducedShape d r cuts.length))
    (reduced_params_valid d cuts a hs hJ hL hε)

/-- The proof-carrying call's plan equals the shape-only rational plan. -/
-- Sketch: For this instance the shape carries exactly its three
-- numbered dimensions; the existing plan equality is independent
-- of the particular valid parameter choice.
theorem reducedCall_plan (hJ : I.J = I.m) (hK : I.K = I.m) (hL : d.L = 1) (hε : d.ε = 1) :
    (reducedCall d hJ hL hε hs cuts a hc).plan =
      shapePlan a (reducedShape d r cuts.length) := by
  let c := reducedCall d hJ hL hε hs cuts a hc
  rw [← RefineShape.plan_eq c]
  change (RefineShape.ofProblem I cuts.length).plan
    (shapeParams a (reducedShape d r cuts.length)) (cutOverlap d.R) = _
  unfold shapePlan RefineShape.ofProblem
  rw [hJ, hK]
  rfl

end BlockFlow.Impl.Settings

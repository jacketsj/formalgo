import BlockFlow.Impl.Finite.LinearKernel
import BlockFlow.Impl.Settings.ReducedWork

/-!
# The finite solver on a reduced maximum-flow call

Use the rational shape parameters and the hierarchy overlap envelope
at this active state. The number of fair bits agrees with the ticket
obtained using only the public shape and remaining stage count.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Driver.LinearProblem BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep
open BlockFlow.Approx.Level BlockFlow.Impl.Settings BlockFlow.Impl.Online

variable {I : BlockInstance} (d : LinearProblem I)
variable {p : Phase} {r : ℕ} {s : IpmState I}
variable (hJ : I.J = I.m) (hL : d.L = 1) (hε : d.ε = 1)
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
variable (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)
variable (hc : CutCoords.SparseGuarantee (splitGraph I.G)
  (splitWeights I (trimState s (d.multipliers s)).X) cuts (cutQuality d.R a)
  (cutOverlap d.R))

-- Sketch: The chosen parameter envelope and overlap bounds
-- instantiate the prepared call's general kernel theorem.
theorem reduced_kernel (sz : (I.n + I.m : ℝ) ≤ d.R) :
    LinearKernel d (reducedCall d hJ hL hε hs cuts a hc) (cutDegree a)
      (chosenRetries d.R a) :=
  linear_kernel d _ _ hs sz (cutOverlap_pow d.data.two_le a)
    (reducedCall_sizes d hJ hL hε hs cuts a hc sz) _

-- Sketch: Retry uses two words per iteration with the same
-- iteration count and word width as the shape-only schedule.
theorem reduced_bitCount (hK : I.K = I.m) :
    let c := reducedCall d hJ hL hε hs cuts a hc
    let schedule := shapePlan a (reducedShape d r cuts.length)
    chosenRetries d.R a * (linearProgram d c (cutDegree a)).bitCount =
      chosenRetries d.R a * (schedule.K * (schedule.bits + schedule.bits)) := by
  intro c schedule
  have he : c.plan = schedule := reducedCall_plan d hs cuts a hc hJ hK hL hε
  change chosenRetries d.R a * (c.plan.K * 2 * c.plan.bits) = _
  rw [he]
  ring

end BlockFlow.Impl.Finite

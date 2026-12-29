import BlockFlow.Impl.Finite.TrimmedAllowance
import BlockFlow.Impl.Finite.ReducedTrimmed

/-!
# Cost of the finite solver in a reduced IPM step

The cut family may depend on the trimmed point. Neither its length
nor the realized tape appears in the final work estimate.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Driver.LinearProblem BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep
open BlockFlow.Approx.Level BlockFlow.Impl.Settings BlockFlow.Impl.Online
open BlockFlow.Algo

variable {I : BlockInstance} (d : LinearProblem I)
variable {phase : Phase} {r : ℕ} {s t : IpmState I}
variable (hJ : I.J = I.m) (hL : d.L = 1) (hε : d.ε = 1)
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r s)
variable (ht : TrimmedInv (costGrad I.totalCost) d.ε t) (hΓ : t.Γ = 5*s.Γ)
variable (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)
variable (hc : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I t.X)
  cuts (cutQuality d.R a) (cutOverlap d.R))

include hs hΓ

-- Sketch: The public shape fixes the refinement logarithm.
-- The active and trimmed invariants supply the sizing contract.
theorem reducedTrimmed_allowance (sz : (I.n + I.m : ℝ) ≤ d.R) :
    let c := reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc
    ((trimmedProgram d c (cutDegree a)).allowance (chosenRetries d.R a) : ℝ) ≤
      solverCoeff a * (I.n + I.m) * (scaleBits d.R : ℝ) ^ 27 := by
  intro c
  obtain ⟨_, _, _, _, hz⟩ := reducedTrimmed_funded d hJ hL hε hs ht hΓ cuts a hc sz
  apply trimmed_allowance d c a hL hε rfl rfl hz.toSized
    (reducedTrimmed_sizes d hJ hL hε hs ht hΓ cuts a hc sz) _ sz
  change (refinementLog I.m (dim I.m cuts.length) : ℝ) = _
  rw [reduced_dim hJ cuts.length]
  rfl

end BlockFlow.Impl.Finite

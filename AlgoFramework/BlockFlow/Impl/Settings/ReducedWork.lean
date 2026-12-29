import BlockFlow.Impl.Settings.ReducedCall

/-!
# Uniform numerical allowances for the rational reduced call

The dyadic parameters and smaller rational tolerance meet the same
size envelope. The existing core action, frame and binary allowances
therefore cover the revised exact solver tickets.
-/

namespace BlockFlow.Impl.Settings

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Driver.LinearProblem BlockFlow.Ipm.Loop
open BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level BlockFlow.Impl.Runtime
open BlockFlow.Impl.Stage BlockFlow.Impl.Sampling BlockFlow.Impl.Online BlockFlow.Algo

variable {I : BlockInstance} (d : LinearProblem I)
variable {p : Phase} {r : ℕ} {s : IpmState I}
variable (hJ : I.J = I.m) (hL : d.L = 1) (hε : d.ε = 1)
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
variable (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)
variable (hc : CutCoords.SparseGuarantee (splitGraph I.G)
  (splitWeights I (trimState s (d.multipliers s)).X) cuts (cutQuality d.R a)
  (cutOverlap d.R))

/-- The actual rational call's parameters satisfy the public scale envelope. -/
-- Sketch: Apply sparse dimension bound, the active countdown exponent,
-- and the public hierarchy quality envelope to the dyadic parameter theorem.
theorem reducedCall_sizes (sz : (I.n + I.m : ℝ) ≤ d.R) :
    ParameterSizes (reducedCall d hJ hL hε hs cuts a hc).params
      (dyadicScale d.R) (cutDegree a) := by
  have hN := refineDimension_power d.data.two_le sz (cutOverlap_pow d.data.two_le a)
    cuts hc.overlap hc.nonempty
  rw [← reduced_dim hJ cuts.length] at hN
  have hm : 0 < I.m := by exact_mod_cast (show (0 : ℝ) < I.m by linarith [d.edges])
  have hmB := d.data.edges_le.trans (le_dyadicScale d.R)
  exact params_sizes d.R I.m (169 * scaleBits d.R - r) cuts.length
    (shapeQuality a (reducedShape d r cuts.length)) (cutDegree a) d.data.two_le hm hmB
    (Nat.sub_le _ _) (cutQuality_pow d.data.two_le a) hN

/-- The actual rational call has the original trial caps and per-action
scalar allowance, including the two represented frame passes. -/
-- Sketch: Apply the general call work theorem, and add the same
-- frame and trim allowances as the original model.
theorem reducedCall_work (sz : (I.n + I.m : ℝ) ≤ d.R) (hCost : ℕ) :
    let c := reducedCall d hJ hL hε hs cuts a hc
    TrialCaps c.plan d.R (cutDegree a) ∧
      (c.refineCost (chosenRetries d.R a) hCost : ℝ) ≤ d.refinementAllowance a hCost := by
  let c := reducedCall d hJ hL hε hs cuts a hc
  have hp := reducedCall_sizes d hJ hL hε hs cuts a hc sz
  have he : c.params.ell = refinementLog I.m (refineDimension I c.cuts.length) := by
    change (refinementLog I.m (dim I.m cuts.length) : ℝ) = _
    rw [reduced_dim hJ cuts.length]
    rfl
  have h := call_work d.curvature d.edges d.eps_pos d.eps_le d.data sz c
    (cutOverlap_pow d.data.two_le a) hp he (chosenRetries d.R a) hCost
  refine ⟨h.1, ?_⟩
  have hc' := h.2
  change (c.solveCost (chosenRetries d.R a) hCost : ℝ) ≤
    solveCostConstant (cutDegree a) * chosenRetries d.R a * ((hCost : ℝ) + 1) *
      (I.n + I.m) * ((cutOverlap d.R : ℝ) + 1) ^ 3 * (cutQuality d.R a + 1) *
        (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ) ^ 6 at hc'
  unfold LinearCallInput.refineCost LinearProblem.refinementAllowance coreActionBudget
  push_cast
  change 2 * (frameCost I (cutOverlap d.R) : ℝ) +
      (c.solveCost (chosenRetries d.R a) hCost : ℝ) ≤ _
  have ht : 0 ≤ 3120 * (I.m : ℝ) * scaleBits d.R := by positivity
  linarith only [hc', ht]

include hJ hL hε hs hc

/-- The shape-only rational plan meets the existing binary guard. -/
-- Sketch: The represented action allowance bounds the number of
-- trial iterations; its cap bounds the bits in each paired draw.
theorem reduced_shape_bits_le (hK : I.K = I.m)
    (sz : (I.n + I.m : ℝ) ≤ d.R) {hCost budget : ℕ}
    (hb : d.refinementAllowance a hCost ≤ (budget : ℝ)) :
    trialBits (shapePlan a (reducedShape d r cuts.length)) (chosenRetries d.R a) ≤
      budget * pairBits a (scaleBits d.R) := by
  let c := reducedCall d hJ hL hε hs cuts a hc
  have h := reducedCall_work d hJ hL hε hs cuts a hc sz hCost
  have ht : c.refineCost (chosenRetries d.R a) hCost ≤ budget := by
    exact_mod_cast h.2.trans hb
  have hp : c.plan.bits ≤ (34 * cutDegree a + 1272) * scaleBits d.R := h.1.draw_bits
  rw [← reducedCall_plan d hs cuts a hc hJ hK hL hε, trialBits, ← Nat.mul_assoc]
  apply Nat.mul_le_mul _ (show c.plan.bits + c.plan.bits ≤ pairBits a (scaleBits d.R) by
    unfold pairBits; omega)
  refine le_trans (pairCount_le c.saddle c.plan _ hCost (2 * c.overlap + 1)) ?_
  exact le_trans (Nat.le_add_left _ _) ht

end BlockFlow.Impl.Settings

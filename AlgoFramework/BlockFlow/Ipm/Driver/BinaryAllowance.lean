import BlockFlow.Ipm.Driver.RawPayloads

/-!
# A bit allowance uniform over valid hierarchy replies

Each numerical iteration consumes a pair of dyadic words. The
scalar fee already covers the number of iterations on all retries.
Use the logarithmic word-size estimate to obtain a separate cap for
binary requests, before seeing the family or any trial bit.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep
  BlockFlow.Algo BlockFlow.Rbcd

/-- Number of fair bits consumed by a fixed retry schedule. -/
def trialBits (p : SolvePlan) (t : ℕ) := t * (p.K * (p.bits + p.bits))

/-- Uniform binary allowance per numerical iteration. -/
def pairBits (a b : ℕ) := 2 * ((34 * cutDegree a + 1272) * b)

-- Sketch: The positive maximum step fee and full attempted traversal
-- already pay at least one unit per pair of draws.
theorem pairCount_le (S : SaddleSystem) (p : SolvePlan) (t hCost rowMass : ℕ) :
    t * p.K ≤ sparseSolveCost S p t hCost rowMass := by
  unfold sparseSolveCost
  apply Nat.mul_le_mul_left
  have h : 1 ≤ maxFee S.p S.q hCost 8 rowMass S.N p.nUp p.nDown p.nBis := by
    unfold maxFee
    omega
  have hc := Nat.mul_le_mul (show p.K ≤ 3 * p.K + 1 by omega) h
  rw [Nat.mul_one] at hc
  omega

variable {I : BlockInstance} (d : LinearProblem I) {a hCost budget : ℕ}
    {p : Phase} {r : ℕ} {s : IpmState I}

-- Sketch: Prepare the mathematical call only to read its two proved
-- bounds. The public dispatch fee controls retry count times K, and
-- the scale bit length controls the price of each pair of words.
theorem LinearProblem.prepared_bits_le (sz : (I.n + I.m : ℝ) ≤ d.R)
    (hb : d.refinementAllowance a hCost ≤ (budget : ℝ))
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    (cuts : List (Finset (Fin (I.n + I.m))))
    (hc : CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s (d.multipliers s)).X) cuts (cutQuality d.R a) (cutOverlap d.R)) :
    let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
      d.singleton hs (d.multipliers_ok hs) cuts (by linarith [cutQuality_one d.R a]) hc
    trialBits c.plan (chosenRetries d.R a) ≤ budget * pairBits a (scaleBits d.R) := by
  intro c
  let h := d.multipliers_ok hs
  have hf := d.prepared_refinement_le sz a hCost hs h cuts hc
  have ht : c.refineCost (chosenRetries d.R a) hCost ≤ budget := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_trans hf hb)
  have hsiz := preparedLinearCall_size_bounds d.curvature d.edges d.eps_pos d.eps_le
    d.data sz d.w d.linear d.singleton hs h cuts (by linarith [cutQuality_one d.R a]) hc
    (cutQuality_pow d.data.two_le a) (cutOverlap_pow d.data.two_le a)
  have hp : c.plan.bits ≤ (34 * cutDegree a + 1272) * scaleBits d.R := hsiz.1.draw_bits
  rw [trialBits, ← Nat.mul_assoc]
  apply Nat.mul_le_mul _ (show c.plan.bits + c.plan.bits ≤ pairBits a (scaleBits d.R) by
    unfold pairBits; omega)
  refine le_trans (pairCount_le c.saddle c.plan _ hCost (2 * c.overlap + 1)) ?_
  exact le_trans (Nat.le_add_left _ _) ht

end BlockFlow.Ipm.Driver

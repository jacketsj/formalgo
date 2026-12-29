import BlockFlow.Gen.Geometric

/-!
# L4: a uniform stopping budget for one saddle solve

Paper §5.2, "Stopping". A single upper bound U pays for the initial
Lyapunov value, the solution one-norm, the dimension and the initial
residual norms. The algorithm knows U but never the exact solution.
The caps below use U only. The stopping threshold in the *analysis*
subtracts the unknown solution size and dimension from the cutoff.

Allow K to exceed the sufficient iteration count. The permitted local
error must then use the actual K. This permits rounding counts upwards.
-/

namespace BlockFlow.Rbcd.Budget

open BlockFlow.Gen

/-- Crossing this cutoff requires Lyapunov value at least 16U. -/
def cutoff (U : ℝ) : ℝ := 260 * U

/-- Uniform total-rate cap with s bounding the absolute row sums. -/
def rate (U s : ℝ) : ℝ := 200 * (800 + 300 * s) * U

/-- Group steps into batches of length ⌈B'/µ⌉ and halve the initial
potential until the geometric contribution is at most ζ/32. -/
noncomputable def steps (U s μ ζ : ℝ) : ℕ :=
  ⌈rate U s / μ⌉₊ * halvingsFor U (ζ / 32)

-- Sketch: The dimension and the solution one-norm each consume at most 2U.
theorem threshold_le {U norm dim : ℝ} (hn : norm ≤ U) (hd : dim ≤ U) :
    16 * U ≤ (cutoff U - 2 * norm - 2 * dim) / 16 := by
  unfold cutoff
  linarith

-- Sketch: Substitute the four common bounds into the expression in
-- attempt_fail_le. The s-dependent term costs at most 261(1+s)U.
theorem rate_le {U s N p g f : ℝ} (hU : 0 ≤ U) (hs : 0 ≤ s)
    (hN : N ≤ U) (hp : p ≤ U) (hg : g ≤ U) (hf : f ≤ U) :
    200 * (2 * (p + cutoff U) + g + (1 + s * 1) * (N + cutoff U) + f) ≤ rate U s := by
  unfold cutoff rate
  nlinarith only [hN, hp, hg, hf, hU, mul_nonneg hs hU, mul_le_mul_of_nonneg_left hN hs]

-- Sketch: The cap is at least one when U is at least one.
theorem rate_ge_one {U s : ℝ} (hU : 1 ≤ U) (hs : 0 ≤ s) : 1 ≤ rate U s := by
  unfold rate
  nlinarith [mul_nonneg hs (show 0 ≤ U by linarith)]

-- Sketch: Substitute κ = μ/B' in geometric_target and simplify the batch length.
theorem bias_le {U s μ ζ E : ℝ} (hU : 1 ≤ U) (hs : 0 ≤ s)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hζ : 0 < ζ) (hE : E ≤ U)
    {K : ℕ} (hK : steps U s μ ζ ≤ K) :
    (1 - μ / rate U s) ^ K * E ≤ ζ / 32 := by
  have hrate := rate_ge_one hU hs
  have hr : 0 < rate U s := by linarith
  have hk0 := div_pos hμ hr
  have hk1 : μ / rate U s ≤ 1 := (div_le_one hr).mpr (hμ1.trans hrate)
  apply (mul_le_mul_of_nonneg_left hE (pow_nonneg (sub_nonneg.mpr hk1) K)).trans
  apply geometric_target hk0 hk1 (by linarith) (by positivity)
  simpa only [steps, one_div, inv_div] using hK

/-- Combining both terms of the stopped contraction bound gives a per-attempt
failure probability below 1/4, leaving slack for an additional abort event. -/
-- Sketch: Crossing costs at most 2U/(16U), and the final tail at most
-- (ζ/32+ζ/32)/ζ. Neither bound assumes independence between the events.
theorem failure_le {U s μ ζ E T ρ : ℝ} (hU : 1 ≤ U) (hs : 0 ≤ s)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hζ : 0 < ζ) (hζU : ζ ≤ U)
    (hE : E ≤ U) (hT : 16 * U ≤ T) {K : ℕ}
    (hK : steps U s μ ζ ≤ K) (hρ : K * ρ ≤ ζ / 32) :
    (E + K * ρ) / T + ((1 - μ / rate U s) ^ K * E + K * ρ) / ζ ≤ 1 / 4 := by
  have ht : 0 < T := by linarith
  have hcross : (E + K * ρ) / T ≤ 1 / 8 := by
    rw [div_le_iff₀ ht]
    linarith
  have hend : ((1 - μ / rate U s) ^ K * E + K * ρ) / ζ ≤ 1 / 16 := by
    rw [div_le_iff₀ hζ]
    linarith only [hρ, bias_le hU hs hμ hμ1 hζ hE hK]
  linarith only [hcross, hend]

end BlockFlow.Rbcd.Budget

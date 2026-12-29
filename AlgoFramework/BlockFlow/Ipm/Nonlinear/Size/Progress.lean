import BlockFlow.Ipm.Nonlinear.Size.Parameters
import BlockFlow.Ipm.Nonlinear.Refine.LocalRegular

/-!
# Polynomial magnitude of the solution and response regions

The initial near-linear budget, block rate and exact response norm
supply public polynomial bounds on both progress measures. These
bounds are used only to size local precision and logarithmic counts.
-/

namespace BlockFlow.Ipm.Nonlinear.Size

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Gen
open BlockFlow.Rbcd.Budget

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) {j : ℕ} (e : ParameterEnvelope c j)
include e

-- Sketch: 7(1+260)≤2¹¹ and U≤B^(j+20).
theorem response_power : responseBound (initialBound c) ≤ B (d := d) ^ (j + 31) := by
  let x := B (d := d)
  have hx := d.data.two_le.trans (le_dyadicScale d.R)
  have hu : 0 ≤ initialBound c := by linarith [initialBound_one c]
  unfold responseBound cutoff
  rw [show (7 : ℝ) * (initialBound c + 260 * initialBound c) = 1827 * initialBound c by ring]
  rw [show j + 31 = 11 + (j + 20) by omega]
  exact mul_le_power (by linarith) (constant_le_power hx (by norm_num)) e.U_upper hu

-- Sketch: Since B≥2, the extra factor 2(1+M) costs two powers.
theorem price_power : priceBound (initialBound c) ≤ B (d := d) ^ (j + 33) := by
  let x := B (d := d)
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have h1 : 1 ≤ x ^ (j + 31) := one_le_pow₀ (by linarith)
  have hm := response_power c e
  have hsum : 1 + responseBound (initialBound c) ≤ x ^ (j + 32) :=
    add_le_power_succ hx h1 hm
  unfold priceBound
  rw [show j + 33 = 1 + (j + 32) by omega]
  exact mul_le_power (by linarith) (by simpa using hx) hsum (by
    have h := responseBound_nonneg (show 0 ≤ initialBound c by linarith [initialBound_one c])
    positivity)

-- Sketch: k≤m≤B. Enlarge the precision exponent by one before
-- applying the existing polynomial bound on the total rate.
theorem block_rate_power {k : ℕ} (hk : k ≤ I.m) :
    rate (initialBound c) ((2 * overlap + 1 : ℝ) * k) ≤ B (d := d) ^ (2 * j + 42) := by
  let x := B (d := d)
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hu : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hk' : (k : ℝ) ≤ x ^ 1 := by
    simpa using (show (k : ℝ) ≤ I.m by exact_mod_cast hk).trans
      (d.data.edges_le.trans (le_dyadicScale d.R))
  have hs : (2 * overlap + 1 : ℝ) * k ≤ x ^ (j + 1 + 2) := by
    rw [show j + 1 + 2 = (j + 2) + 1 by omega]
    exact mul_le_power (by linarith) e.rowMass hk' (by positivity)
  have hu' : initialBound c ≤ x ^ (j + 1 + 20) := e.U_upper.trans
    (pow_le_pow_right₀ (by linarith) (by omega))
  have h := rate_power (k := j + 1) hx hu hu' hs
  rwa [show 2 * (j + 1) + 40 = 2 * j + 42 by omega] at h

-- Sketch: Bound α, h², and 3U² individually in the progress formula.
theorem progress_power : progressBound c ≤ B (d := d) ^ (3 * j + 56) := by
  let x := B (d := d)
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hh := c.hyp.h_pos
  have hu : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hh4 : c.params.h ≤ x ^ 4 := e.parameters.h_upper.trans (constant_le_power hx (by norm_num))
  have hh8 : c.params.h ^ 2 ≤ x ^ 8 := by
    calc
      _ ≤ (x ^ 4) ^ 2 := pow_le_pow_left₀ hh.le hh4 _
      _ = _ := by ring
  have hu2 : initialBound c ^ 2 ≤ x ^ (2 * j + 40) := by
    calc
      _ ≤ (x ^ (j + 20)) ^ 2 := pow_le_pow_left₀ hu e.U_upper _
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have hu3 : 3 * initialBound c ^ 2 ≤ x ^ (2 * j + 42) := by
    rw [show 2 * j + 42 = 2 + (2 * j + 40) by omega]
    exact mul_le_power (by linarith) (constant_le_power hx (by norm_num)) hu2 (by positivity)
  change c.params.alpha * c.params.h^2 * (3 * initialBound c^2) ≤ _
  rw [show 3 * j + 56 = ((j + 6) + 8) + (2 * j + 42) by omega]
  exact mul_le_power (by linarith) (mul_le_power (by linarith) e.parameters.alpha_upper hh8 (by positivity))
    hu3 (by positivity)

-- Sketch: The response pairing budget contains a rate factor and two
-- powers of the response norm. Multiply by αh² to return to barrier
-- progress and reserve a conservative exponent shared by all blocks.
theorem blockProgress_power {k : ℕ} (hk : k ≤ I.m) :
    blockProgress c k ≤ B (d := d) ^ (5 * j + 121) := by
  let x := B (d := d)
  let U := initialBound c
  let s : ℝ := 2 * overlap + 1
  let R := rate U (s * k)
  let M := responseBound U
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 ≤ x := by linarith
  have hh := c.hyp.h_pos
  have hu : 0 ≤ U := by linarith [initialBound_one c]
  have hR := block_rate_power c e hk
  have hM := response_power c e
  have hs : s ≤ x ^ (2 * j + 43) := e.rowMass.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have htwo : (2 : ℝ) ≤ x ^ (2 * j + 43) :=
    hx.trans (by simpa using pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 1 ≤ 2 * j + 43 by omega))
  have hR2 : 2 * R ≤ x ^ (2 * j + 43) := by
    rw [show 2 * j + 43 = 1 + (2 * j + 42) by omega]
    exact mul_le_power hx0 (by simpa using hx) hR (by unfold R s U rate; positivity)
  have hfactor : 2 * R + s + 2 ≤ x ^ (2 * j + 45) := by
    have hsum := add_le_power_succ hx hR2 hs
    exact add_le_power_succ hx hsum (htwo.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have hM2 : M ^ 2 ≤ x ^ (2 * j + 62) := calc
    _ ≤ (x ^ (j + 31)) ^ 2 := pow_le_pow_left₀ (responseBound_nonneg hu) hM _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  have hp : localPairBound U s k ≤ x ^ (4 * j + 107) := by
    change (2 * R + s + 2) * M^2 ≤ _
    rw [show 4 * j + 107 = (2 * j + 45) + (2 * j + 62) by omega]
    exact mul_le_power hx0 hfactor hM2 (by positivity)
  have hh4 : c.params.h ≤ x ^ 4 := e.parameters.h_upper.trans (constant_le_power hx (by norm_num))
  have hh8 : c.params.h ^ 2 ≤ x ^ 8 := by
    calc
      _ ≤ (x ^ 4) ^ 2 := pow_le_pow_left₀ hh.le hh4 _
      _ = _ := by ring
  change c.params.alpha * c.params.h^2 * localPairBound U s k ≤ _
  rw [show 5 * j + 121 = ((j + 6) + 8) + (4 * j + 107) by omega]
  exact mul_le_power hx0 (mul_le_power hx0 e.parameters.alpha_upper hh8 (by positivity))
    hp (by unfold localPairBound rate; positivity)

end BlockFlow.Ipm.Nonlinear.Size

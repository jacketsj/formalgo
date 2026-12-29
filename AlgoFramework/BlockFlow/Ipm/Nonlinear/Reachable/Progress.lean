import BlockFlow.Ipm.Nonlinear.Reachable.Envelope

/-! # Numeric rate and progress bounds on raw jobs

Apply the same power estimates used for certified calls, with
only the raw initial budget and parameter envelope. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable.NumericJob

open Driver Loop Gen Saddle Rbcd Rbcd.Budget Raw Parameters Refine

variable {I : BlockInstance} {d : Problem I} {a : Nat}
  (c : NumericJob d a) {j : Nat} (e : Envelope c j)

include e

-- Sketch: 7(1+260)≤2¹¹ and U≤B^(j+20).
theorem response_power : responseBound (initialBound c) ≤ dyadicScale d.R ^ (j + 31) := by
  let x := dyadicScale d.R
  have hx := d.data.two_le.trans (le_dyadicScale d.R)
  have hu : 0 ≤ initialBound c := by linarith [initialBound_one c]
  unfold responseBound cutoff
  rw [show (7 : ℝ) * (initialBound c + 260 * initialBound c) = 1827 * initialBound c by ring]
  rw [show j + 31 = 11 + (j + 20) by omega]
  exact mul_le_power (by linarith) (constant_le_power hx (by norm_num)) e.U_upper hu

-- Sketch: Since B≥2, the extra factor 2(1+M) costs two powers.
theorem price_power : priceBound (initialBound c) ≤ dyadicScale d.R ^ (j + 33) := by
  let x := dyadicScale d.R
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
    rate (initialBound c) ((2 * cutOverlap d.R + 1 : ℝ) * k) ≤ dyadicScale d.R ^ (2 * j + 42) := by
  let x := dyadicScale d.R
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hu : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hk' : (k : ℝ) ≤ x ^ 1 := by
    simpa using (show (k : ℝ) ≤ I.m by exact_mod_cast hk).trans
      (d.data.edges_le.trans (le_dyadicScale d.R))
  have hs : (2 * cutOverlap d.R + 1 : ℝ) * k ≤ x ^ (j + 1 + 2) := by
    rw [show j + 1 + 2 = (j + 2) + 1 by omega]
    exact mul_le_power (by linarith) e.rowMass hk' (by positivity)
  have hu' : initialBound c ≤ x ^ (j + 1 + 20) := e.U_upper.trans
    (pow_le_pow_right₀ (by linarith) (by omega))
  have h := rate_power (k := j + 1) hx hu hu' hs
  rwa [show 2 * (j + 1) + 40 = 2 * j + 42 by omega] at h

-- Sketch: Bound α, h², and 3U² individually in the progress formula.
theorem progress_power : progressBound c ≤ dyadicScale d.R ^ (3 * j + 56) := by
  let x := dyadicScale d.R
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hh := (hyp c).h_pos
  have hu : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hh4 : (params c).h ≤ x ^ 4 := e.parameters.h_upper.trans (constant_le_power hx (by norm_num))
  have hh8 : (params c).h ^ 2 ≤ x ^ 8 := by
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
  change (params c).alpha * (params c).h^2 * (3 * initialBound c^2) ≤ _
  rw [show 3 * j + 56 = ((j + 6) + 8) + (2 * j + 42) by omega]
  exact mul_le_power (by linarith)
    (mul_le_power (by linarith) e.parameters.alpha_upper hh8 (by positivity)) hu3 (by positivity)

end BlockFlow.Ipm.Nonlinear.Reachable.NumericJob

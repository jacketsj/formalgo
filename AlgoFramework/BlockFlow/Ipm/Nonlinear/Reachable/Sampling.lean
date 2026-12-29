import BlockFlow.Ipm.Nonlinear.Reachable.Count

/-! # Sampling widths for arbitrary guarded cut families

The initial budget dominates the dimension directly. The remaining
bounds use only scalar parameters and the declared cost block count. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable.NumericJob

open Driver Loop Gen Saddle Rbcd Rbcd.Budget Raw Parameters Refine

variable {I : BlockInstance} {d : Problem I} {a : Nat}
  (c : NumericJob d a) {j : Nat} (e : Envelope c j)

include e

-- Sketch: The native saddle block indices consist of flow, slack
-- and declared cost blocks. The primal indices contain the same
-- flow and slack coordinates plus the loads.
theorem sampling_dimension {w : ℕ} (hblocks : (I.K : ℝ) ≤ dyadicScale d.R ^ w) :
    ((saddle c).p : ℝ) + (saddle c).q ≤ dyadicScale d.R^(max (j+20) w + 1) := by
  let x := dyadicScale d.R
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx1 : 1 ≤ x := by linarith
  have hq : (saddle c).q ≤ (saddle c).N + I.K := by
    change Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K) ≤ Fintype.card I.Coord + I.K
    simp [BlockInstance.Coord]
    omega
  have hq' : ((saddle c).q : ℝ) ≤ (saddle c).N + I.K := by exact_mod_cast hq
  have hdim : ((saddle c).p : ℝ)+(saddle c).q ≤ initialBound c + I.K := by
    linarith [initialBound_dim c]
  have hU : initialBound c ≤ x^(max (j+20) w) :=
    e.U_upper.trans (pow_le_pow_right₀ hx1 (le_max_left _ _))
  have hK : (I.K : ℝ) ≤ x^(max (j+20) w) := hblocks.trans (pow_le_pow_right₀ hx1 (le_max_right _ _))
  exact hdim.trans (add_le_power_succ hx hU hK)

-- Sketch: The support of a selected block is bounded by k times the row
-- support. Bound all four factors in the sampler error numerator.
theorem numerator_power {k w : ℕ} (hk : k ≤ I.m)
    (hblocks : (I.K : ℝ) ≤ dyadicScale d.R ^ w) :
    numerator (initialBound c) (saddle c).p (saddle c).q (k*(2*cutOverlap d.R+1)) ≤
      dyadicScale d.R^(3*j+max (j+20) w+70) := by
  let x := dyadicScale d.R
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hk' : (k : ℝ) ≤ x^1 := by
    simpa using (show (k : ℝ) ≤ I.m by exact_mod_cast hk).trans
      (d.data.edges_le.trans (le_dyadicScale d.R))
  have hLc : ((k*(2*cutOverlap d.R+1) : ℕ) : ℝ) ≤ x^(j+3) := by
    push_cast
    rw [show j+3=1+(j+2) by omega]
    exact mul_le_power hx0 hk' e.rowMass (by positivity)
  have hLc2 : ((k*(2*cutOverlap d.R+1) : ℕ) : ℝ)+2 ≤ x^(j+5) := calc
    _ ≤ x^(j+3)*3 := by linarith [one_le_pow₀ (n := j+3) hx1]
    _ ≤ x^(j+3)*x^2 :=
      mul_le_mul_of_nonneg_left (constant_le_power hx (by norm_num)) (by positivity)
    _ = _ := by rw [← pow_add]
  have hU' : 2048 * initialBound c ≤ x^(j+31) := by
    rw [show j+31=11+(j+20) by omega]
    exact mul_le_power hx0 (constant_le_power hx (by norm_num)) e.U_upper hU
  have hU2 : (2048 * initialBound c)^2 ≤ x^(2*j+62) := calc
    _ ≤ (x^(j+31))^2 := pow_le_pow_left₀ (by positivity) hU' _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  unfold numerator
  push_cast at hLc2
  push_cast
  have hdim := sampling_dimension c e hblocks
  rw [show 3*j+max (j+20) w+70 = ((2+(j+5))+(max (j+20) w+1))+(2*j+62) by omega]
  exact mul_le_power hx0 (mul_le_power hx0 (mul_le_power hx0 (constant_le_power hx (by norm_num))
    hLc2 (by positivity)) hdim (by positivity)) hU2 (by positivity)

-- Sketch: The sampling precision is the ceiling logarithm of the
-- numerator divided by the perturbation allowance.
theorem sampling_bits {k w : ℕ} (hk : k ≤ I.m) (hblocks : (I.K : ℝ) ≤ dyadicScale d.R ^ w) :
    (trialPlan c k).bits ≤ (39*j+max (j+20) w+1023)*scaleBits d.R := by
  let x := dyadicScale d.R
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < x := by linarith
  have hnum := numerator_power c e hk hblocks
  have hall := allowance_lower c e hk
  have hi := inv_le_power hx0 hall
  have hr : numerator (initialBound c) (saddle c).p (saddle c).q (k*(2*cutOverlap d.R+1)) /
      allowance (trialPlan c k).gap (trialPlan c k).K ≤ x^(39*j+max (j+20) w+1023) := by
    rw [div_eq_mul_one_div,
      show 39*j+max (j+20) w+1023=(3*j+max (j+20) w+70)+(36*j+953) by omega]
    exact mul_le_power hx0.le hnum hi (by
      have hpos := lt_of_lt_of_le (show 0 < 1/x^(36*j+953) by positivity) hall
      positivity)
  change scaleBits (numerator (initialBound c) (saddle c).p (saddle c).q (k*(2*cutOverlap d.R+1)) /
    allowance (trialPlan c k).gap (trialPlan c k).K) ≤ _
  exact scaleBits_le_mul_of_le_power hr

end BlockFlow.Ipm.Nonlinear.Reachable.NumericJob

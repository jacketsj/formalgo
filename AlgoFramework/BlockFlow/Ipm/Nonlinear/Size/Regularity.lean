import BlockFlow.Ipm.Nonlinear.Size.Progress

/-!
# Quantitative local precision at both types of nonlinear reference point

Paper §5.2. The explicit relative barrier modulus uses a progress
bound and baseline cost. A polynomial progress budget gives inverse
polynomial radius and polynomial Lipschitz modulus.
-/

namespace BlockFlow.Ipm.Nonlinear.Size

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Gen

-- Sketch: Bound every factor of the radius denominator, then the cost
-- growth, gradient modulus and squared ratio factor for the Lipschitz bound.
theorem regularity_power (I : BlockInstance) {x L h α P G : ℝ} {e : ℕ}
    (hx : 2 ≤ x) (hm : (I.m : ℝ) ≤ x)
    (hL : 1 ≤ L) (hLx : L ≤ x) (hh : 0 < h) (hhx : h ≤ 15)
    (hα : 1 ≤ α) (hP0 : 0 ≤ P) (hP : P ≤ x ^ e)
    (hG0 : 0 ≤ G) (hG : G ≤ x ^ 10) :
    1 / x ^ (e + 12) ≤ Local.radius h L P ∧
      Local.lip I α L P G ≤ x ^ (3 * e + 35) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL0 : 0 < L := by linarith
  have hP2 : P + 2 ≤ x ^ (e + 2) := calc
    _ ≤ x ^ e * 3 := by linarith [one_le_pow₀ (n := e) hx1]
    _ ≤ x ^ e * x ^ 2 := mul_le_mul_of_nonneg_left (constant_le_power hx (by norm_num)) (by positivity)
    _ = _ := by rw [← pow_add]
  have hh4 : h ≤ x ^ 4 := hhx.trans (constant_le_power hx (by norm_num))
  have h24 : (24 : ℝ) ≤ x ^ 5 := constant_le_power hx (by norm_num)
  have hL1 : L ≤ x ^ 1 := by simpa using hLx
  have hden : 24 * L * h * (P + 2) ≤ x ^ (e + 12) := by
    rw [show e + 12 = ((5 + 1) + 4) + (e + 2) by omega]
    exact mul_le_power hx0.le (mul_le_power hx0.le (mul_le_power hx0.le h24 hL1 hL0.le)
      hh4 hh.le) hP2 (by positivity)
  have hr : 1 / x ^ (e + 12) ≤ Local.radius h L P :=
    one_div_le_one_div_of_le (by positivity) hden
  have h5L : 5 * L ≤ x ^ 4 :=
    mul_le_power (a := 3) (b := 1) hx0.le (constant_le_power hx (by norm_num)) hL1 hL0.le
  have hterm : (P + 2) * (5 * L) ≤ x ^ (e + 6) := by
    rw [show e + 6 = (e + 2) + 4 by omega]
    exact mul_le_power hx0.le hP2 h5L (by positivity)
  have hterm1 : 1 + (P + 2) * (5 * L) ≤ x ^ (e + 7) :=
    add_le_power_succ hx (one_le_pow₀ hx1) hterm
  have hprod : (1 + (P + 2) * (5 * L)) * G ≤ x ^ (e + 17) := by
    rw [show e + 17 = (e + 7) + 10 by omega]
    exact mul_le_power hx0.le hterm1 hG hG0
  have hgrowth : Local.growth L P G ≤ x ^ (e + 18) := by
    unfold Local.growth
    exact add_le_power_succ hx (hP.trans (pow_le_pow_right₀ hx1 (by omega))) hprod
  have hL2 : L ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hL0.le hLx _
  have hm1 : (I.m + 1 : ℝ) ≤ x ^ 2 := add_le_power_succ (a := 1) hx
    (by simpa using hm) (by simpa using hx1)
  have hm2 : 2 * (I.m + 1 : ℝ) ≤ x ^ 3 :=
    mul_le_power (a := 1) (b := 2) hx0.le (by simpa using hx) hm1 (by positivity)
  have hcurvTerm : 576 * L ^ 2 * Local.growth L P G ≤ x ^ (e + 30) := by
    rw [show e + 30 = (10 + 2) + (e + 18) by omega]
    exact mul_le_power hx0.le (mul_le_power hx0.le (constant_le_power hx (by norm_num))
      hL2 (by positivity)) hgrowth (by unfold Local.growth; positivity)
  have hmod : Local.modulus I L (Local.growth L P G) ≤ x ^ (e + 31) := by
    unfold Local.modulus
    exact add_le_power_succ hx (hm2.trans (pow_le_pow_right₀ hx1 (by omega))) hcurvTerm
  have hP2sq : (P + 2) ^ 2 ≤ x ^ (2 * e + 4) := calc
    _ ≤ (x ^ (e + 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hP2 _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  refine ⟨hr, ?_⟩
  unfold Local.lip
  apply (div_le_self (by unfold Local.modulus Local.growth; positivity) hα).trans
  rw [show 3 * e + 35 = (e + 31) + (2 * e + 4) by omega]
  exact mul_le_power hx0.le hmod hP2sq (by positivity)

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) {j : ℕ} (e : ParameterEnvelope c j)
include e

-- Sketch: Apply the generic modulus to the solution's progress bound.
theorem call_regularity :
    1 / B (d := d)^ (3 * j + 68) ≤ callRadius c ∧
      callLip c ≤ B (d := d)^ (9 * j + 203) := by
  have hα := c.hyp.α_pos
  have hε := d.eps_pos
  have hp : 0 ≤ progressBound c := by unfold progressBound; positivity
  have hg : 0 ≤ baseCost c := by unfold baseCost; positivity
  have h := regularity_power I (d.data.two_le.trans (le_dyadicScale d.R))
    (d.data.edges_le.trans (le_dyadicScale d.R)) d.curvature.1 (curvature_power (d := d))
    c.hyp.h_pos e.parameters.h_upper e.parameters.alpha_lower hp (progress_power c e)
    hg (baseCost_power c)
  rcases h with ⟨hr, hl⟩
  exact ⟨by simpa only [B, callRadius, show (3*j+56)+12=3*j+68 by omega] using hr,
    by simpa only [B, callLip, show 3*(3*j+56)+35=9*j+203 by omega] using hl⟩

-- Sketch: The same modulus applies to the restricted exact block
-- response using its independently derived uniform progress budget.
theorem block_regularity {k : ℕ} (hk : k ≤ I.m) :
    1 / B (d := d)^ (5 * j + 133) ≤ blockRadius c k ∧
      blockLip c k ≤ B (d := d)^ (15 * j + 398) := by
  have hε := d.eps_pos
  have hg : 0 ≤ baseCost c := by unfold baseCost; positivity
  have h := regularity_power I (d.data.two_le.trans (le_dyadicScale d.R))
    (d.data.edges_le.trans (le_dyadicScale d.R)) d.curvature.1 (curvature_power (d := d))
    c.hyp.h_pos e.parameters.h_upper e.parameters.alpha_lower (blockProgress_nonneg c k)
    (blockProgress_power c e hk) hg (baseCost_power c)
  rcases h with ⟨hr, hl⟩
  exact ⟨by simpa only [B, blockRadius, show (5*j+121)+12=5*j+133 by omega] using hr,
    by simpa only [B, blockLip, show 3*(5*j+121)+35=15*j+398 by omega] using hl⟩

-- Sketch: Translate the inverse radius and the modulus power bounds to
-- ceiling logarithms.
theorem call_regularity_bits :
    scaleBits (1 / callRadius c) ≤ (3*j+68)*scaleBits d.R ∧
      scaleBits (callLip c) ≤ (9*j+203)*scaleBits d.R :=
  ⟨scaleBits_le_mul_of_le_power (inv_le_power (by unfold dyadicScale; positivity)
      (call_regularity c e).1), scaleBits_le_mul_of_le_power (call_regularity c e).2⟩

-- Sketch: The same logarithmic translation applies to the block search.
theorem block_regularity_bits {k : ℕ} (hk : k ≤ I.m) :
    scaleBits (1 / blockRadius c k) ≤ (5*j+133)*scaleBits d.R ∧
      scaleBits (blockLip c k) ≤ (15*j+398)*scaleBits d.R :=
  ⟨scaleBits_le_mul_of_le_power (inv_le_power (by unfold dyadicScale; positivity)
      (block_regularity c e hk).1), scaleBits_le_mul_of_le_power (block_regularity c e hk).2⟩

end BlockFlow.Ipm.Nonlinear.Size

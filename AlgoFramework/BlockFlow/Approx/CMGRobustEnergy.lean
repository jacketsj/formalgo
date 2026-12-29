import BlockFlow.Approx.CMGSparseSplit

/-!
# Energy comparison for a rounded scalar cut projection

The sparse cut selector may use a uniformly rounded projection.
The weighted mean moves by at most the same error. A squared
centered coordinate or pair difference changes by a controlled
multiplicative factor and an additive squared error. Symmetry
of the matching supplies both directions of each separated pair.
-/

namespace BlockFlow.Approx

open Finset

-- Sketch: Expand (x/2 - 2y)^2 ≥ 0.
theorem cmg_sq_add_le (x y : ℝ) :
    (x + y) ^ 2 ≤ (5 / 4 : ℝ) * x ^ 2 + 5 * y ^ 2 := by
  nlinarith [sq_nonneg (x / 2 - 2 * y)]

-- Sketch: The error lies between ±2ρ. Its square is at most
-- 4ρ², so the squared sum inequality gives the stated bound.
theorem cmg_sq_near_le {a b ρ : ℝ} (hρ : 0 ≤ ρ) (h : |a - b| ≤ 2 * ρ) :
    a ^ 2 ≤ (5 / 4 : ℝ) * b ^ 2 + 20 * ρ ^ 2 := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  have hsq : (a - b) ^ 2 ≤ 4 * ρ ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * ρ + (a - b) by linarith)
      (show 0 ≤ 2 * ρ - (a - b) by linarith)]
  have hh := cmg_sq_add_le b (a - b)
  nlinarith

variable {V : Type*} [DecidableEq V]

-- Sketch: Each weighted numerator difference is bounded by
-- ρ times its weight. Sum these bounds and divide by the
-- common positive total weight.
theorem rstMean_near (A : Finset V) (d p q : V → ℝ) (ρ : ℝ)
    (hd : ∀ u ∈ A, 0 ≤ d u) (hS : 0 < rstMass A d)
    (h : ∀ u ∈ A, |p u - q u| ≤ ρ) :
    |rstMean A d p - rstMean A d q| ≤ ρ := by
  unfold rstMean
  rw [← sub_div, abs_div, abs_of_pos hS]
  apply (div_le_iff₀ hS).mpr
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ u ∈ A, |d u * p u - d u * q u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ A, d u * ρ := by
      apply sum_le_sum
      intro u hu
      rw [← mul_sub, abs_mul, abs_of_nonneg (hd u hu)]
      exact mul_le_mul_of_nonneg_left (h u hu) (hd u hu)
    _ = _ := by unfold rstMass; rw [← sum_mul, mul_comm]

-- Sketch: The two individual errors add by the absolute-value
-- triangle inequality.
theorem cmg_difference_near {a b c d ρ : ℝ}
    (hac : |a - c| ≤ ρ) (hbd : |b - d| ≤ ρ) :
    |(a - b) - (c - d)| ≤ 2 * ρ := by
  rw [show (a - b) - (c - d) = (a - c) + (d - b) by ring]
  calc
    _ ≤ |a - c| + |d - b| := abs_add_le _ _
    _ ≤ ρ + ρ := add_le_add hac (by rwa [abs_sub_comm])
    _ = _ := by ring

-- Sketch: Apply the squared perturbation bound to each centered
-- vertex, multiply by its nonnegative weight, and collect sums.
theorem cmg_centered_energy_near (A : Finset V) (d p q : V → ℝ) (μ ν ρ : ℝ)
    (hρ : 0 ≤ ρ) (hd : ∀ u ∈ A, 0 ≤ d u)
    (hp : ∀ u ∈ A, |p u - q u| ≤ ρ) (hm : |μ - ν| ≤ ρ) :
    rstEnergy A d (fun u => p u - μ) ≤
      (5 / 4 : ℝ) * rstEnergy A d (fun u => q u - ν) + 20 * ρ ^ 2 * rstMass A d := by
  unfold rstEnergy rstMass
  calc
    _ ≤ ∑ u ∈ A, d u * ((5 / 4 : ℝ) * (q u - ν) ^ 2 + 20 * ρ ^ 2) := by
      apply sum_le_sum
      intro u hu
      exact mul_le_mul_of_nonneg_left (cmg_sq_near_le hρ (cmg_difference_near (hp u hu) hm))
        (hd u hu)
    _ = _ := by
      calc
        _ = ∑ u ∈ A, ((5 / 4 : ℝ) * (d u * (q u - ν) ^ 2) + (20 * ρ ^ 2) * d u) := by
          apply sum_congr rfl
          intro u _
          ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]

variable {n : ℕ}

/-- Weighted pair term of a projection against a symmetric matching. -/
noncomputable def projectionPairEnergy (M : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ u, ∑ v, M u v * (p u - p v) ^ 2

-- Sketch: Partition the total sum by whether the first endpoint
-- lies in U. The internal U term vanishes, and symmetry gives
-- the same cross term in the reverse direction.
theorem symmetric_cross_energy (U : Finset (Fin n)) (f : Fin n → Fin n → ℝ)
    (hn : ∀ u v, 0 ≤ f u v) (hs : ∀ u v, f u v = f v u)
    (hz : ∀ u ∈ U, ∀ v ∈ U, f u v = 0) :
    2 * (∑ u ∈ U, ∑ v, f u v) ≤ ∑ u, ∑ v, f u v := by
  let O := univ \ U
  have hU : ∀ u ∈ U, ∑ v, f u v = ∑ v ∈ O, f u v := by
    intro u hu
    have h := sum_sdiff (f := f u) (subset_univ U)
    change (∑ v ∈ O, f u v) + ∑ v ∈ U, f u v = _ at h
    have h0 : ∑ v ∈ U, f u v = 0 := sum_eq_zero fun v hv => hz u hu v hv
    rw [h0, add_zero] at h
    exact h.symm
  have hcross : (∑ u ∈ U, ∑ v, f u v) = ∑ u ∈ O, ∑ v ∈ U, f u v := by
    rw [sum_congr rfl hU, sum_comm]
    apply sum_congr rfl
    intro u _
    exact sum_congr rfl fun v _ => hs v u
  have hout : (∑ u ∈ O, ∑ v ∈ U, f u v) ≤ ∑ u ∈ O, ∑ v, f u v := by
    apply sum_le_sum
    intro u _
    exact sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun v _ _ => hn u v)
  have hpart := sum_sdiff (f := fun u => ∑ v, f u v) (subset_univ U)
  change (∑ u ∈ O, ∑ v, f u v) + ∑ u ∈ U, ∑ v, f u v = _ at hpart
  linarith

-- Sketch: Summing the approximate pairwise squares multiplies
-- the exact pair energy by 5/4 and charges 20ρ² per unit of mass.
theorem projectionPairEnergy_near (M : Fin n → Fin n → ℝ) (p q : Fin n → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hM : ∀ u v, 0 ≤ M u v) (hp : ∀ u, |p u - q u| ≤ ρ) :
    projectionPairEnergy M p ≤
      (5 / 4 : ℝ) * projectionPairEnergy M q + 20 * ρ ^ 2 * (∑ u, ∑ v, M u v) := by
  unfold projectionPairEnergy
  calc
    _ ≤ ∑ u, ∑ v, M u v * ((5 / 4 : ℝ) * (q u - q v) ^ 2 + 20 * ρ ^ 2) := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left
        (cmg_sq_near_le hρ (cmg_difference_near (hp u) (hp v))) (hM u v)
    _ = _ := by
      calc
        _ = ∑ u, ∑ v, ((5 / 4 : ℝ) * (M u v * (q u - q v) ^ 2) +
            (20 * ρ ^ 2) * M u v) := by
          apply sum_congr rfl
          intro u _
          apply sum_congr rfl
          intro v _
          ring
        _ = _ := by simp_rw [sum_add_distrib, ← mul_sum]

end BlockFlow.Approx

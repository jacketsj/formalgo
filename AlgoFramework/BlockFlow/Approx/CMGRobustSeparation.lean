import BlockFlow.Approx.CMGRobustEnergy

/-!
# Both directions of the surviving separated matching

LRW App. A.2 uses the separated pair energy. On the surviving
left set every edge has its other endpoint in the disjoint right
set. Symmetry counts each such pair twice, providing slack for
rounding the scalar projection while retaining the original schedule.
-/

namespace BlockFlow.Approx

open Finset

variable {n : ℕ}

-- Sketch: A point between the endpoints is no farther from the
-- left endpoint than the right endpoint is. Sum over the neighbors,
-- then use symmetry and absence of internal left edges.
theorem twice_separated_energy (U Rt : Finset (Fin n)) (M : Fin n → Fin n → ℝ)
    (q : Fin n → ℝ) (η : ℝ) (hM0 : ∀ u v, 0 ≤ M u v)
    (hMsym : ∀ u v, M u v = M v u) (hdisj : Disjoint U Rt)
    (hsupp : ∀ u ∈ U, ∀ v, M u v ≠ 0 → v ∈ Rt)
    (hsep : (∀ u ∈ U, ∀ v ∈ Rt, q u ≤ η ∧ η ≤ q v) ∨
      (∀ u ∈ U, ∀ v ∈ Rt, q v ≤ η ∧ η ≤ q u)) :
    2 * (∑ u ∈ U, (∑ v, M u v) * (q u - η) ^ 2) ≤ projectionPairEnergy M q := by
  have hrows : (∑ u ∈ U, (∑ v, M u v) * (q u - η) ^ 2) ≤
      ∑ u ∈ U, ∑ v, M u v * (q u - q v) ^ 2 := by
    apply sum_le_sum
    intro u hu
    rw [sum_mul]
    apply sum_le_sum
    intro v _
    by_cases h : M u v = 0
    · simp [h]
    have hv := hsupp u hu v h
    apply mul_le_mul_of_nonneg_left _ (hM0 u v)
    rcases hsep with hsep | hsep
    · obtain ⟨h₁, h₂⟩ := hsep u hu v hv
      have hh := pow_le_pow_left₀ (show 0 ≤ η - q u by linarith)
        (show η - q u ≤ q v - q u by linarith) 2
      nlinarith
    · obtain ⟨h₁, h₂⟩ := hsep u hu v hv
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine (mul_le_mul_of_nonneg_left hrows (by norm_num)).trans ?_
  unfold projectionPairEnergy
  apply symmetric_cross_energy U
  · intro u v
    exact mul_nonneg (hM0 u v) (sq_nonneg _)
  · intro u v
    rw [hMsym u v]
    ring
  · intro u hu v hv
    have h : M u v = 0 := by
      by_contra h
      exact disjoint_left.mp hdisj hv (hsupp u hu v h)
    simp [h]

-- Sketch: Every matching row outside the old active set vanishes,
-- and the remaining row masses are bounded by their degrees.
theorem projectionPair_mass_le (Ap An : Finset (Fin n)) (d : Fin n → ℝ)
    (M : Fin n → Fin n → ℝ) (hAn : An ⊆ Ap)
    (hMsupp : ∀ u v, M u v ≠ 0 → u ∈ An ∧ v ∈ An)
    (hMdeg : ∀ u, ∑ v, M u v ≤ d u) :
    (∑ u, ∑ v, M u v) ≤ rstMass Ap d := by
  have hzero : ∀ u ∉ Ap, ∑ v, M u v = 0 := by
    intro u hu
    apply sum_eq_zero
    intro v _
    by_contra h
    exact hu (hAn (hMsupp u v h).1)
  have hp := sum_sdiff (f := fun u => ∑ v, M u v) (subset_univ Ap)
  have hz : ∑ u ∈ univ \ Ap, ∑ v, M u v = 0 :=
    sum_eq_zero fun u hu => hzero u (mem_sdiff.mp hu).2
  rw [hz, zero_add] at hp
  rw [← hp]
  exact sum_le_sum fun u _ => hMdeg u

end BlockFlow.Approx

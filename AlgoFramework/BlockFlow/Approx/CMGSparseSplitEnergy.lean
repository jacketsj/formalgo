import Mathlib

/-!
# Quantitative correctness of the two RST threshold branches

KRV/RST14 Lemma 3.3, weighted version used in LRW Appendix A.
For a centered projection, orient the sign so the negative energy is
at least half. With radius t satisfying Q = 9 t² S, the two explicit
threshold branches give half-mass right sets and retain respectively
Q/4 and Q/36 of energy on their left sets. This module proves those
branches for concrete sets; the executable choice uses squared
thresholds in the next module.
-/

namespace BlockFlow.Approx

open Finset

variable {V : Type*} [DecidableEq V]

/-- Weighted mass and projection energy on a set. -/
def rstMass (A : Finset V) (d : V → ℝ) : ℝ := ∑ v ∈ A, d v

noncomputable def rstEnergy (A : Finset V) (d q : V → ℝ) : ℝ := ∑ v ∈ A, d v * q v ^ 2

/-- Geometric and weighted properties of a specified scalar split. -/
structure RSTSplitSpec (A : Finset V) (d p : V → ℝ) (μ : ℝ)
    (L Rt : Finset V) (η : ℝ) : Prop where
  left_sub : L ⊆ A
  right_sub : Rt ⊆ A
  disjoint : Disjoint L Rt
  separated : (∀ u ∈ L, ∀ v ∈ Rt, p u ≤ η ∧ η ≤ p v) ∨
    (∀ u ∈ L, ∀ v ∈ Rt, p v ≤ η ∧ η ≤ p u)
  half : rstMass A d / 2 ≤ rstMass Rt d
  deviation : ∀ u ∈ L, (p u - μ) ^ 2 / 9 ≤ (p u - η) ^ 2
  energy : rstEnergy A d (fun v => p v - μ) / 80 ≤ rstEnergy L d (fun v => p v - μ)

-- Sketch: Restricting nonnegative weights to a subset only decreases mass.
omit [DecidableEq V] in
theorem rstMass_mono {A B : Finset V} {d : V → ℝ}
    (hd : ∀ v ∈ B, 0 ≤ d v) (hAB : A ⊆ B) : rstMass A d ≤ rstMass B d :=
  sum_le_sum_of_subset_of_nonneg hAB (fun v hv _ => hd v hv)

-- Sketch: A nonnegative weight times a square is nonnegative at each vertex.
omit [DecidableEq V] in
theorem rstEnergy_nonneg (A : Finset V) (d q : V → ℝ) (hd : ∀ v ∈ A, 0 ≤ d v) :
    0 ≤ rstEnergy A d q := sum_nonneg (fun v hv => mul_nonneg (hd v hv) (sq_nonneg _))

-- Sketch: Apply ordinary finite Cauchy–Schwarz to sqrt(d) and sqrt(d)*q.
-- Squaring the nonnegative weight square roots gives d in both sums.
omit [DecidableEq V] in
theorem rstWeightedCauchy (A : Finset V) (d q : V → ℝ) (hd : ∀ v ∈ A, 0 ≤ d v) :
    (∑ v ∈ A, d v * q v) ^ 2 ≤ rstMass A d * rstEnergy A d q := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun v => Real.sqrt (d v))
    (fun v => Real.sqrt (d v) * q v)
  have h₁ : (∑ v ∈ A, Real.sqrt (d v) * (Real.sqrt (d v) * q v)) =
      ∑ v ∈ A, d v * q v := by
    apply sum_congr rfl
    intro v hv
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hd v hv)]
  have h₂ : (∑ v ∈ A, Real.sqrt (d v) ^ 2) = rstMass A d := by
    exact sum_congr rfl (fun v hv => Real.sq_sqrt (hd v hv))
  have h₃ : (∑ v ∈ A, (Real.sqrt (d v) * q v) ^ 2) = rstEnergy A d q := by
    apply sum_congr rfl
    intro v hv
    rw [mul_pow, Real.sq_sqrt (hd v hv)]
  rwa [h₁, h₂, h₃] at h

-- Sketch: If right mass at threshold -t is sufficient, take the left
-- tail beyond -3t/2. The remaining negative energy is pointwise bounded by
-- (9/4)t² d, so its sum is at most Q/4 and at least Q/4 remains on the left.
omit [DecidableEq V] in
theorem rstFarBranch (A : Finset V) (d q : V → ℝ) (t : ℝ)
    (hd : ∀ v ∈ A, 0 ≤ d v) (ht : 0 < t)
    (hQ : rstEnergy A d q = 9 * t ^ 2 * rstMass A d)
    (hneg : rstEnergy A d q / 2 ≤ rstEnergy (A.filter fun v => q v < 0) d q)
    (hhalf : rstMass A d / 2 ≤ rstMass (A.filter fun v => -t ≤ q v) d) :
    RSTSplitSpec A d q 0 (A.filter fun v => q v ≤ -3 * t / 2)
      (A.filter fun v => -t ≤ q v) (-t) := by
  classical
  let L := A.filter fun v => q v ≤ -3 * t / 2
  let Rt := A.filter fun v => -t ≤ q v
  refine ⟨filter_subset _ _, filter_subset _ _, ?_, Or.inl ?_, hhalf, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hw
    have h₁ := (mem_filter.mp hv).2
    have h₂ := (mem_filter.mp hw).2
    linarith
  · intro u hu v hv
    have h₁ := (mem_filter.mp hu).2
    exact ⟨by linarith, (mem_filter.mp hv).2⟩
  · intro v hv
    have h := (mem_filter.mp hv).2
    have hs := pow_le_pow_left₀ (show 0 ≤ -q v / 3 by linarith)
      (show -q v / 3 ≤ -(q v + t) by linarith) 2
    simp only [sub_zero, sub_neg_eq_add]
    nlinarith
  · simp only [sub_zero]
    have hterm (v : V) (hv : v ∈ A) :
        (if q v < 0 then d v * q v ^ 2 else 0) ≤
          (if q v ≤ -3 * t / 2 then d v * q v ^ 2 else 0) + d v * ((9 / 4) * t ^ 2) := by
      by_cases hn : q v < 0
      · by_cases hl : q v ≤ -3 * t / 2
        · simp only [hn, hl, if_true]
          exact le_add_of_nonneg_right (mul_nonneg (hd v hv) (by positivity))
        · simp only [hn, hl, if_true, if_false, zero_add]
          apply mul_le_mul_of_nonneg_left _ (hd v hv)
          have hs := pow_le_pow_left₀ (show 0 ≤ -q v by linarith)
            (show -q v ≤ 3 * t / 2 by linarith [lt_of_not_ge hl]) 2
          nlinarith
      · have hl : ¬ q v ≤ -3 * t / 2 := by linarith [le_of_not_gt hn]
        simp only [hn, hl, if_false, zero_add]
        exact mul_nonneg (hd v hv) (by positivity)
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib, ← sum_mul, ← sum_filter, ← sum_filter] at hsum
    change rstEnergy (A.filter fun v => q v < 0) d q ≤
      rstEnergy L d q + rstMass A d * (9 / 4 * t ^ 2) at hsum
    change rstEnergy A d q / 80 ≤ rstEnergy L d q
    have hnon := rstEnergy_nonneg A d q hd
    have heq : rstMass A d * (9 / 4 * t ^ 2) = rstEnergy A d q / 4 := by rw [hQ]; ring
    linarith

-- Sketch: If the first threshold misses half the mass, more than half lies
-- below -t. Its negative first moment is larger than tS/2. Mean zero gives
-- the same positive first moment, and weighted Cauchy–Schwarz bounds that
-- moment by the energy on the positive left set. This yields Q/36 there.
omit [DecidableEq V] in
theorem rstPositiveBranch (A : Finset V) (d q : V → ℝ) (t : ℝ)
    (hd : ∀ v ∈ A, 0 ≤ d v) (hS : 0 < rstMass A d) (ht : 0 < t)
    (hQ : rstEnergy A d q = 9 * t ^ 2 * rstMass A d)
    (hmean : ∑ v ∈ A, d v * q v = 0)
    (hhalf : ¬ rstMass A d / 2 ≤ rstMass (A.filter fun v => -t ≤ q v) d) :
    RSTSplitSpec A d q 0 (A.filter fun v => 0 < q v)
      (A.filter fun v => q v ≤ 0) 0 := by
  classical
  let L := A.filter fun v => 0 < q v
  let Rt := A.filter fun v => q v ≤ 0
  let Tail := A.filter fun v => q v < -t
  have hpart : rstMass (A.filter fun v => -t ≤ q v) d + rstMass Tail d = rstMass A d := by
    unfold rstMass
    rw [show Tail = A.filter fun v => ¬ -t ≤ q v by ext v; simp [Tail, not_le]]
    exact sum_filter_add_sum_filter_not A (fun v => -t ≤ q v) d
  have htail : rstMass A d / 2 < rstMass Tail d := by linarith [lt_of_not_ge hhalf]
  have htailSub : Tail ⊆ Rt := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1, by linarith [(mem_filter.mp hv).2]⟩
  have hRt := rstMass_mono (fun v hv => hd v ((mem_filter.mp hv).1)) htailSub
  refine ⟨filter_subset _ _, filter_subset _ _, ?_, Or.inr ?_, htail.le.trans hRt, ?_, ?_⟩
  · rw [disjoint_left]
    intro v hv hw
    exact (not_lt_of_ge (mem_filter.mp hw).2) (mem_filter.mp hv).2
  · intro u hu v hv
    exact ⟨(mem_filter.mp hv).2, (mem_filter.mp hu).2.le⟩
  · intro v _
    nlinarith [sq_nonneg (q v)]
  · simp only [sub_zero]
    let pos := ∑ v ∈ L, d v * q v
    let neg := ∑ v ∈ A, if q v < 0 then -(d v * q v) else 0
    have hpos : pos = neg := by
      have hpoint (v : V) (hv : v ∈ A) :
          d v * q v = (if 0 < q v then d v * q v else 0) -
            (if q v < 0 then -(d v * q v) else 0) := by
        rcases lt_trichotomy (q v) 0 with hn | hz | hp
        · simp [hn, not_lt_of_ge hn.le]
        · simp [hz]
        · simp [hp, not_lt_of_ge hp.le]
      have he := sum_congr rfl hpoint
      rw [sum_sub_distrib, ← sum_filter] at he
      change (∑ v ∈ A, d v * q v) = pos - neg at he
      linarith
    have hpoint (v : V) (hv : v ∈ A) :
        (if q v < -t then d v * t else 0) ≤
          (if q v < 0 then -(d v * q v) else 0) := by
      by_cases hvt : q v < -t
      · have hn : q v < 0 := by linarith
        simp only [hvt, hn, if_true]
        exact (mul_le_mul_of_nonneg_left (show t ≤ -q v by linarith) (hd v hv)).trans_eq
          (by ring)
      · simp only [hvt, if_false]
        split_ifs with hn
        · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hd v hv) hn.le)
        · exact le_rfl
    have hbound := sum_le_sum hpoint
    rw [← sum_filter, ← sum_mul] at hbound
    change rstMass Tail d * t ≤ neg at hbound
    have hmoment : t * rstMass A d / 2 ≤ pos := by
      have hs := mul_lt_mul_of_pos_right htail ht
      linarith [show rstMass A d / 2 * t = t * rstMass A d / 2 by ring]
    have hc := rstWeightedCauchy L d q (fun v hv => hd v (mem_filter.mp hv).1)
    change pos ^ 2 ≤ rstMass L d * rstEnergy L d q at hc
    have hmass := rstMass_mono hd (filter_subset (fun v => 0 < q v) A)
    have henergy := rstEnergy_nonneg L d q (fun v hv => hd v (mem_filter.mp hv).1)
    have hcs := hc.trans (mul_le_mul_of_nonneg_right hmass henergy)
    have hsq := pow_le_pow_left₀ (show 0 ≤ t * rstMass A d / 2 by positivity) hmoment 2
    have hsquare : t ^ 2 * rstMass A d ^ 2 / 4 ≤ rstMass A d * rstEnergy L d q := by
      calc
        _ = (t * rstMass A d / 2) ^ 2 := by ring
        _ ≤ pos ^ 2 := hsq
        _ ≤ _ := hcs
    have hfinal : t ^ 2 * rstMass A d / 4 ≤ rstEnergy L d q := by
      apply (le_of_mul_le_mul_left (a := rstMass A d) _ hS)
      calc
        _ = t ^ 2 * rstMass A d ^ 2 / 4 := by ring
        _ ≤ _ := hsquare
    have heq : t ^ 2 * rstMass A d / 4 = rstEnergy A d q / 36 := by rw [hQ]; ring
    have hnon := rstEnergy_nonneg A d q hd
    change rstEnergy A d q / 80 ≤ rstEnergy L d q
    linarith

end BlockFlow.Approx

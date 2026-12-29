import Mathlib

/-!
# Cut-matching: the separation step (KRV/RST14 Lemma 3.3, weighted; LRW Lemma `RST-CMG`) — task X4d

Given weights `d > 0` and projections `p` on a finite set `A₀`, with `μ̄` the `d`-weighted mean of
`p`, there are DISJOINT sets `Aℓ, Ar ⊆ A₀` (not necessarily covering `A₀`; LRW say "partition",
which is false: see `issues/X4d.resolved.md`) and a separator `η` with: (a) `η` separates `p(Aℓ)`
from `p(Ar)`; (b) `d(Ar) ≥ d(A₀)/2`; (c) `(p v − η)² ≥ (p v − μ̄)²/9` on `Aℓ`;
(d) `Σ_{Aℓ} d (p − μ̄)² ≥ (1/80) Σ_{A₀} d (p − μ̄)²`. (LRW's `d(Aℓ) ≤ d(A₀)/8` is not used
downstream and is dropped.)

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open Finset

variable {V : Type} [DecidableEq V]

private lemma x4d_wcauchy (s : Finset V) (d p : V → ℝ) (hd : ∀ v ∈ s, 0 ≤ d v) :
    (∑ v ∈ s, d v * p v) ^ 2 ≤ (∑ v ∈ s, d v) * (∑ v ∈ s, d v * p v ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun v => Real.sqrt (d v))
    (fun v => Real.sqrt (d v) * p v)
  have h1 : (∑ v ∈ s, Real.sqrt (d v) * (Real.sqrt (d v) * p v))
      = ∑ v ∈ s, d v * p v := by
    apply Finset.sum_congr rfl
    intro v hv
    calc Real.sqrt (d v) * (Real.sqrt (d v) * p v)
        = (Real.sqrt (d v)) ^ 2 * p v := by ring
      _ = d v * p v := by rw [Real.sq_sqrt (hd v hv)]
  have h2 : (∑ v ∈ s, Real.sqrt (d v) ^ 2) = ∑ v ∈ s, d v := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Real.sq_sqrt (hd v hv)]
  have h3 : (∑ v ∈ s, (Real.sqrt (d v) * p v) ^ 2)
      = ∑ v ∈ s, d v * p v ^ 2 := by
    apply Finset.sum_congr rfl
    intro v hv
    calc (Real.sqrt (d v) * p v) ^ 2
        = (Real.sqrt (d v)) ^ 2 * p v ^ 2 := by ring
      _ = d v * p v ^ 2 := by rw [Real.sq_sqrt (hd v hv)]
  rw [h1, h2, h3] at h
  exact h

private lemma x4d_sum_mul_pos_neg (A : Finset V) (d p : V → ℝ) (hd : ∀ v ∈ A, 0 < d v) :
    (∑ v ∈ A, d v * p v) =
      (∑ v ∈ A with 0 < p v, d v * p v) + (∑ v ∈ A with p v < 0, d v * p v) := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hdpos := hd v hv
  rcases lt_trichotomy (p v) 0 with h | h | h
  · have h1 : ¬ 0 < p v := by linarith
    simp [h, h1]
  · simp [h]
  · have h1 : ¬ p v < 0 := by linarith
    simp [h, h1]

private lemma x4d_sq_split (A : Finset V) (d q : V → ℝ) :
    (∑ v ∈ A, d v * q v ^ 2) =
      (∑ v ∈ A with 0 < q v, d v * q v ^ 2) +
      (∑ v ∈ A with q v < 0, d v * q v ^ 2) := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rcases lt_trichotomy (q v) 0 with h | h | h
  · have h1 : ¬ 0 < q v := by linarith
    simp [h, h1]
  · simp [h]
  · have h1 : ¬ q v < 0 := by linarith
    simp [h, h1]

private theorem x4d_centered
    (A : Finset V) (d p : V → ℝ) (hd : ∀ v ∈ A, 0 < d v) (hne : A.Nonempty)
    (hmean : (∑ v ∈ A, d v * p v) = 0)
    (hQ : (∑ v ∈ A, d v * p v ^ 2) / 2 ≤
      ∑ v ∈ A with p v < 0, d v * p v ^ 2) :
    ∃ (Al Ar : Finset V) (η : ℝ), Al ⊆ A ∧ Ar ⊆ A ∧ Disjoint Al Ar ∧
      ((∀ u ∈ Al, ∀ v ∈ Ar, p u ≤ η ∧ η ≤ p v) ∨
       (∀ u ∈ Al, ∀ v ∈ Ar, p v ≤ η ∧ η ≤ p u)) ∧
      (∑ v ∈ A, d v) / 2 ≤ ∑ v ∈ Ar, d v ∧
      (∀ v ∈ Al, (p v) ^ 2 / 9 ≤ (p v - η) ^ 2) ∧
      (∑ v ∈ A, d v * p v ^ 2) / 80 ≤ ∑ v ∈ Al, d v * p v ^ 2 := by
  classical
  set S : ℝ := ∑ v ∈ A, d v with hSdef
  set Q : ℝ := ∑ v ∈ A, d v * p v ^ 2 with hQdef
  have hSpos : 0 < S := by
    rw [hSdef]
    exact Finset.sum_pos (fun v hv => hd v hv) hne
  have hQnonneg : 0 ≤ Q := by
    rw [hQdef]
    apply Finset.sum_nonneg
    intro v hv
    exact mul_nonneg (hd v hv).le (sq_nonneg _)
  by_cases hQzero : Q = 0
  · have hterm : ∀ v ∈ A, d v * p v ^ 2 = 0 := by
      intro v hv
      have hnonneg : ∀ u ∈ A, 0 ≤ d u * p u ^ 2 :=
        fun u hu => mul_nonneg (hd u hu).le (sq_nonneg _)
      have hsum0 : (∑ u ∈ A, d u * p u ^ 2) = 0 := by
        rw [← hQdef]
        exact hQzero
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 v hv
    have hpzero : ∀ v ∈ A, p v = 0 := by
      intro v hv
      have h := hterm v hv
      have hdpos := hd v hv
      rcases mul_eq_zero.mp h with hd0 | hsq
      · exact (ne_of_gt hdpos hd0).elim
      · exact sq_eq_zero_iff.mp hsq
    refine ⟨∅, A, 0, ?_, ?_, ?_, Or.inl ?_, ?_, ?_, ?_⟩
    · exact Finset.empty_subset A
    · exact subset_rfl
    · simp
    · intro u hu
      simp at hu
    · change S / 2 ≤ S
      linarith [hSpos]
    · intro v hv
      simp at hv
    · change Q / 80 ≤ 0
      rw [hQzero]
      norm_num
  · have hQpos : 0 < Q := lt_of_le_of_ne hQnonneg (Ne.symm hQzero)
    let t : ℝ := Real.sqrt (Q / (9 * S))
    have ht_pos : 0 < t := by
      apply Real.sqrt_pos.mpr
      exact div_pos hQpos (by positivity)
    have ht_sq : t ^ 2 = Q / (9 * S) := by
      dsimp [t]
      rw [Real.sq_sqrt]
      exact div_nonneg hQnonneg (by positivity)
    have hQeq : Q = 9 * t ^ 2 * S := by
      rw [ht_sq]
      field_simp [hSpos.ne']
    by_cases hcase : S / 2 ≤ ∑ v ∈ A with -t ≤ p v, d v
    · -- Case 1: many mass on {p ≥ -t}
      let Al : Finset V := A.filter (fun v => p v ≤ -3 * t / 2)
      let Ar : Finset V := A.filter (fun v => -t ≤ p v)
      have hAl_sub : Al ⊆ A := Finset.filter_subset _ A
      have hAr_sub : Ar ⊆ A := Finset.filter_subset _ A
      have hdisj : Disjoint Al Ar := by
        rw [Finset.disjoint_left]
        intro v hvAl hvAr
        rw [Finset.mem_filter] at hvAl hvAr
        have h1 := hvAl.2
        have h2 := hvAr.2
        linarith [ht_pos]
      have hsep : (∀ u ∈ Al, ∀ v ∈ Ar, p u ≤ -t ∧ -t ≤ p v) ∨
          (∀ u ∈ Al, ∀ v ∈ Ar, p v ≤ -t ∧ -t ≤ p u) := by
        left
        intro u hu v hv
        rw [Finset.mem_filter] at hu hv
        constructor
        · have := hu.2
          linarith [ht_pos]
        · exact hv.2
      have hc : ∀ v ∈ Al, (p v) ^ 2 / 9 ≤ (p v - (-t)) ^ 2 := by
        intro v hv
        rw [Finset.mem_filter] at hv
        have hle : p v ≤ -3 * t / 2 := hv.2
        have h1 : 0 ≤ -(p v) / 3 := by linarith [ht_pos]
        have h2 : -(p v) / 3 ≤ -(p v - (-t)) := by linarith [ht_pos]
        have hsq := pow_le_pow_left₀ h1 h2 2
        calc (p v) ^ 2 / 9 = (-(p v) / 3) ^ 2 := by ring
          _ ≤ (-(p v - (-t))) ^ 2 := hsq
          _ = (p v - (-t)) ^ 2 := by ring
      have hd_final : Q / 80 ≤ ∑ v ∈ Al, d v * p v ^ 2 := by
        let Mid : Finset V := A.filter (fun v => -3 * t / 2 < p v ∧ p v < 0)
        have hpoint : ∀ v ∈ A,
            (if p v < 0 then d v * p v ^ 2 else 0)
              = (if p v ≤ -3 * t / 2 then d v * p v ^ 2 else 0)
                + (if (-3 * t / 2 < p v ∧ p v < 0) then d v * p v ^ 2 else 0) := by
          intro v hv
          by_cases hneg : p v < 0
          · by_cases hle : p v ≤ -3 * t / 2
            · have hnot : ¬ (-3 * t / 2 < p v ∧ p v < 0) := by
                rintro ⟨hgt, _⟩
                linarith
              rw [if_pos hneg, if_pos hle, if_neg hnot]
              ring
            · have hgt : -3 * t / 2 < p v := lt_of_not_ge hle
              have hmid : (-3 * t / 2 < p v ∧ p v < 0) := ⟨hgt, hneg⟩
              rw [if_pos hneg, if_neg hle, if_pos hmid]
              ring
          · have hpvnonneg : 0 ≤ p v := le_of_not_gt hneg
            have hnotle : ¬ p v ≤ -3 * t / 2 := by linarith [ht_pos]
            have hnotmid : ¬ (-3 * t / 2 < p v ∧ p v < 0) := by
              intro h; exact hneg h.2
            rw [if_neg hneg, if_neg hnotle, if_neg hnotmid]
            ring
        have hdecomp : (∑ v ∈ A with p v < 0, d v * p v ^ 2)
            = (∑ v ∈ Al, d v * p v ^ 2) + (∑ v ∈ Mid, d v * p v ^ 2) := by
          calc
            (∑ v ∈ A with p v < 0, d v * p v ^ 2)
                = ∑ v ∈ A, (if p v < 0 then d v * p v ^ 2 else 0) := by
                  rw [Finset.sum_filter]
            _ = ∑ v ∈ A,
                  ((if p v ≤ -3 * t / 2 then d v * p v ^ 2 else 0)
                    + (if (-3 * t / 2 < p v ∧ p v < 0) then d v * p v ^ 2 else 0)) := by
                  apply Finset.sum_congr rfl
                  intro v hv
                  exact hpoint v hv
            _ = (∑ v ∈ A, (if p v ≤ -3 * t / 2 then d v * p v ^ 2 else 0))
                  + (∑ v ∈ A,
                      (if (-3 * t / 2 < p v ∧ p v < 0) then d v * p v ^ 2 else 0)) :=
                  Finset.sum_add_distrib
            _ = (∑ v ∈ Al, d v * p v ^ 2) + (∑ v ∈ Mid, d v * p v ^ 2) := by
                  rw [Finset.sum_filter, Finset.sum_filter]
        have hMid_bound : (∑ v ∈ Mid, d v * p v ^ 2) ≤ (9 / 4) * t ^ 2 * S := by
          have hterm : ∀ v ∈ Mid, d v * p v ^ 2 ≤ d v * ((9 / 4) * t ^ 2) := by
            intro v hv
            rw [Finset.mem_filter] at hv
            obtain ⟨hvA, hgt, hlt⟩ := hv
            have hsq : (p v) ^ 2 ≤ (9 / 4) * t ^ 2 := by
              have h1 : 0 ≤ -(p v) := by linarith
              have h2 : -(p v) ≤ 3 * t / 2 := by linarith
              have hpow := pow_le_pow_left₀ h1 h2 2
              nlinarith [hpow]
            exact mul_le_mul_of_nonneg_left hsq (hd v hvA).le
          calc
            (∑ v ∈ Mid, d v * p v ^ 2) ≤ ∑ v ∈ Mid, d v * ((9 / 4) * t ^ 2) :=
              Finset.sum_le_sum hterm
            _ = (∑ v ∈ Mid, d v) * ((9 / 4) * t ^ 2) := by rw [Finset.sum_mul]
            _ ≤ S * ((9 / 4) * t ^ 2) := by
              have hsub : Mid ⊆ A := Finset.filter_subset _ A
              have hle_sum : (∑ v ∈ Mid, d v) ≤ S := by
                rw [hSdef]
                apply Finset.sum_le_sum_of_subset_of_nonneg hsub
                intro v hvA hvNot
                exact (hd v hvA).le
              exact mul_le_mul_of_nonneg_right hle_sum (by positivity)
            _ = (9 / 4) * t ^ 2 * S := by ring
        have hquarter : (9 / 4) * t ^ 2 * S = Q / 4 := by
          rw [hQeq]
          ring
        have hkey : Q / 4 ≤ ∑ v ∈ Al, d v * p v ^ 2 := by
          linarith [hQ, hdecomp, hMid_bound, hquarter]
        have hsmall : Q / 80 ≤ Q / 4 := by linarith [hQnonneg]
        linarith [hkey, hsmall]
      refine ⟨Al, Ar, -t, hAl_sub, hAr_sub, hdisj, hsep, ?_, hc, ?_⟩
      · have hwt : S / 2 ≤ ∑ v ∈ Ar, d v := by simpa [Ar] using hcase
        simpa [hSdef] using hwt
      · simpa [hQdef] using hd_final
    · -- Case 2: many mass on {p < -t}
      have hlt_ge : (∑ v ∈ A with -t ≤ p v, d v) < S / 2 := lt_of_not_ge hcase
      let Al : Finset V := A.filter (fun v => 0 < p v)
      let Ar : Finset V := A.filter (fun v => p v ≤ 0)
      have hAl_sub : Al ⊆ A := Finset.filter_subset _ A
      have hAr_sub : Ar ⊆ A := Finset.filter_subset _ A
      have hdisj : Disjoint Al Ar := by
        rw [Finset.disjoint_left]
        intro v hvAl hvAr
        rw [Finset.mem_filter] at hvAl hvAr
        have h1 := hvAl.2
        have h2 := hvAr.2
        linarith
      have hsep : (∀ u ∈ Al, ∀ v ∈ Ar, p u ≤ 0 ∧ 0 ≤ p v) ∨
          (∀ u ∈ Al, ∀ v ∈ Ar, p v ≤ 0 ∧ 0 ≤ p u) := by
        right
        intro u hu v hv
        rw [Finset.mem_filter] at hu hv
        constructor
        · exact hv.2
        · linarith [hu.2]
      have hc : ∀ v ∈ Al, (p v) ^ 2 / 9 ≤ (p v - 0) ^ 2 := by
        intro v hv
        have hs := sq_nonneg (p v)
        nlinarith
      have hPart : (∑ v ∈ A with -t ≤ p v, d v)
          + (∑ v ∈ A with ¬ (-t ≤ p v), d v) = ∑ v ∈ A, d v :=
        Finset.sum_filter_add_sum_filter_not A (fun v => -t ≤ p v) (fun v => d v)
      have hfilt : (A.filter (fun v => ¬ (-t ≤ p v))) = A.filter (fun v => p v < -t) := by
        ext v
        simp [not_le]
      rw [hfilt] at hPart
      have hPartS : (∑ v ∈ A with -t ≤ p v, d v)
          + (∑ v ∈ A with p v < -t, d v) = S := by
        rw [hSdef]
        exact hPart
      have hlt_sum : S / 2 < ∑ v ∈ A with p v < -t, d v := by
        linarith [hPartS, hlt_ge]
      have hAr_ge : S / 2 ≤ ∑ v ∈ Ar, d v := by
        have hsub : (A.filter (fun v => p v < -t)) ⊆ Ar := by
          intro v hv
          rw [Finset.mem_filter] at hv
          change v ∈ A.filter (fun v => p v ≤ 0)
          rw [Finset.mem_filter]
          constructor
          · exact hv.1
          · linarith [hv.2, ht_pos]
        have hsumle : (∑ v ∈ A with p v < -t, d v) ≤ ∑ v ∈ Ar, d v := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro v hvAr hvNot
          exact (hd v (hAr_sub hvAr)).le
        linarith
      have hmean_split := x4d_sum_mul_pos_neg A d p hd
      let Spos : ℝ := ∑ v ∈ A with 0 < p v, d v * p v
      let Sneg : ℝ := ∑ v ∈ A with p v < 0, d v * p v
      have hSpos_eq_neg : Spos = - Sneg := by
        dsimp [Spos, Sneg]
        linarith [hmean_split, hmean]
      have hNlt_sub : (A.filter (fun v => p v < -t)) ⊆
          (A.filter (fun v => p v < 0)) := by
        intro v hv
        rw [Finset.mem_filter] at hv
        rw [Finset.mem_filter]
        constructor
        · exact hv.1
        · linarith [hv.2, ht_pos]
      have hSneg_le : Sneg ≤ ∑ v ∈ A with p v < -t, d v * p v := by
        have hle_neg : (∑ v ∈ A with p v < -t, -(d v * p v)) ≤
            (∑ v ∈ A with p v < 0, -(d v * p v)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hNlt_sub
          intro v hvNeg hvNot
          rw [Finset.mem_filter] at hvNeg
          have hvA := hvNeg.1
          have hpvneg := hvNeg.2
          have hdv := hd v hvA
          have hmul : d v * p v ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hdv.le hpvneg.le
          linarith
        have h := neg_le_neg hle_neg
        dsimp [Sneg]
        simpa [Finset.sum_neg_distrib] using h
      have hg_bound : t * (∑ v ∈ A with p v < -t, d v) ≤
          - (∑ v ∈ A with p v < -t, d v * p v) := by
        have h1 : t * (∑ v ∈ A with p v < -t, d v) =
            ∑ v ∈ A with p v < -t, d v * t := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v hv
          ring
        have h2 : (∑ v ∈ A with p v < -t, d v * t) ≤
            ∑ v ∈ A with p v < -t, d v * (-(p v)) := by
          apply Finset.sum_le_sum
          intro v hv
          rw [Finset.mem_filter] at hv
          have hpt : t ≤ -(p v) := by linarith [hv.2]
          exact mul_le_mul_of_nonneg_left hpt (hd v hv.1).le
        have h3 : (∑ v ∈ A with p v < -t, d v * (-(p v))) =
            - (∑ v ∈ A with p v < -t, d v * p v) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro v hv
          ring
        linarith
      have hSpos_lower : t * (∑ v ∈ A with p v < -t, d v) ≤ Spos := by
        have h := neg_le_neg hSneg_le
        rw [hSpos_eq_neg]
        linarith [h, hg_bound]
      have hSpos_gt : t * S / 2 < Spos := by
        have hstrict : t * (S / 2) < t * (∑ v ∈ A with p v < -t, d v) :=
          mul_lt_mul_of_pos_left hlt_sum ht_pos
        have heq : t * (S / 2) = t * S / 2 := by ring
        linarith [hstrict, hSpos_lower, heq]
      have hSpos_pos : 0 < Spos := by
        have : 0 < t * S / 2 := by positivity
        linarith
      have hcauchy := x4d_wcauchy Al d p
        (fun v hv => (hd v (Finset.mem_filter.mp hv).1).le)
      have hcauchy' : Spos ^ 2 ≤
          (∑ v ∈ Al, d v) * (∑ v ∈ Al, d v * p v ^ 2) := by
        dsimp [Spos, Al]
        exact hcauchy
      have hWle : (∑ v ∈ Al, d v) ≤ S := by
        rw [hSdef]
        apply Finset.sum_le_sum_of_subset_of_nonneg hAl_sub
        intro v hvA hvNot
        exact (hd v hvA).le
      let Qpos : ℝ := ∑ v ∈ Al, d v * p v ^ 2
      have hQpos_nonneg : 0 ≤ Qpos := by
        dsimp [Qpos]
        apply Finset.sum_nonneg
        intro v hv
        exact mul_nonneg (hd v (Finset.mem_filter.mp hv).1).le (sq_nonneg _)
      have hCSle : Spos ^ 2 ≤ S * Qpos := by
        have hWmul : (∑ v ∈ Al, d v) * Qpos ≤ S * Qpos :=
          mul_le_mul_of_nonneg_right hWle hQpos_nonneg
        exact le_trans hcauchy' hWmul
      have h1 : 0 ≤ t * S / 2 := by positivity
      have hsquare : (t * S / 2) ^ 2 ≤ Spos ^ 2 :=
        pow_le_pow_left₀ h1 (le_of_lt hSpos_gt) 2
      have hsquare' : t ^ 2 * S ^ 2 / 4 ≤ Spos ^ 2 := by
        have heq : (t * S / 2) ^ 2 = t ^ 2 * S ^ 2 / 4 := by ring
        linarith
      have hSQ : t ^ 2 * S ^ 2 / 4 ≤ S * Qpos := le_trans hsquare' hCSle
      have hquarter : t ^ 2 * S / 4 ≤ Qpos := by
        by_contra hnot
        have hlt : Qpos < t ^ 2 * S / 4 := lt_of_not_ge hnot
        have hmul := mul_lt_mul_of_pos_left hlt hSpos
        have heq : S * (t ^ 2 * S / 4) = t ^ 2 * S ^ 2 / 4 := by ring
        linarith
      have hQ36 : Q / 36 ≤ Qpos := by
        have heq : t ^ 2 * S / 4 = Q / 36 := by
          rw [hQeq]
          ring
        linarith
      have hQ80 : Q / 80 ≤ Q / 36 := by linarith [hQnonneg]
      have hd_final : Q / 80 ≤ ∑ v ∈ Al, d v * p v ^ 2 := by
        dsimp [Qpos] at hQ36 hQ80
        linarith
      refine ⟨Al, Ar, 0, hAl_sub, hAr_sub, hdisj, hsep, ?_, hc, ?_⟩
      · have hwt : S / 2 ≤ ∑ v ∈ Ar, d v := hAr_ge
        simpa [hSdef] using hwt
      · simpa [hQdef] using hd_final

private theorem x4d_centered_all
    (A : Finset V) (d p : V → ℝ) (hd : ∀ v ∈ A, 0 < d v) (hne : A.Nonempty)
    (hmean : (∑ v ∈ A, d v * p v) = 0) :
    ∃ (Al Ar : Finset V) (η : ℝ), Al ⊆ A ∧ Ar ⊆ A ∧ Disjoint Al Ar ∧
      ((∀ u ∈ Al, ∀ v ∈ Ar, p u ≤ η ∧ η ≤ p v) ∨
       (∀ u ∈ Al, ∀ v ∈ Ar, p v ≤ η ∧ η ≤ p u)) ∧
      (∑ v ∈ A, d v) / 2 ≤ ∑ v ∈ Ar, d v ∧
      (∀ v ∈ Al, (p v) ^ 2 / 9 ≤ (p v - η) ^ 2) ∧
      (∑ v ∈ A, d v * p v ^ 2) / 80 ≤ ∑ v ∈ Al, d v * p v ^ 2 := by
  classical
  by_cases hQ : (∑ v ∈ A, d v * p v ^ 2) / 2 ≤
      ∑ v ∈ A with p v < 0, d v * p v ^ 2
  · exact x4d_centered A d p hd hne hmean hQ
  · have hsplit := x4d_sq_split A d p
    have hQpos_ge : (∑ v ∈ A, d v * p v ^ 2) / 2 ≤
        ∑ v ∈ A with 0 < p v, d v * p v ^ 2 := by
      linarith [hsplit, lt_of_not_ge hQ]
    have hmean' : (∑ v ∈ A, d v * (-p v)) = 0 := by
      have heq : (∑ v ∈ A, d v * (-p v)) = - (∑ v ∈ A, d v * p v) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro v hv
        ring
      rw [heq, hmean]
      simp
    have hQ' : (∑ v ∈ A, d v * (-p v) ^ 2) / 2 ≤
        ∑ v ∈ A with (-p) v < 0, d v * ((-p) v) ^ 2 := by
      have h1 : (∑ v ∈ A, d v * (-p v) ^ 2) = ∑ v ∈ A, d v * p v ^ 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        ring
      have hf : (A.filter (fun v => (-p) v < 0)) =
          A.filter (fun v => 0 < p v) := by
        ext v
        simp [neg_lt_zero]
      have h2 : (∑ v ∈ A with (-p) v < 0, d v * ((-p) v) ^ 2) =
          ∑ v ∈ A with 0 < p v, d v * p v ^ 2 := by
        rw [hf]
        apply Finset.sum_congr rfl
        intro v hv
        simp only [Pi.neg_apply]
        ring
      rw [h1, h2]
      exact hQpos_ge
    obtain ⟨Al, Ar, η, hAl, hAr, hdisj, hsep, hwt, hc, hd⟩ :=
      x4d_centered A d (fun v => -p v) hd hne hmean' hQ'
    refine ⟨Al, Ar, -η, hAl, hAr, hdisj, ?_, hwt, ?_, ?_⟩
    · rcases hsep with hsep | hsep
      · right
        intro u hu v hv
        have h := hsep u hu v hv
        constructor <;> linarith [h.1, h.2]
      · left
        intro u hu v hv
        have h := hsep u hu v hv
        constructor <;> linarith [h.1, h.2]
    · intro v hv
      have h := hc v hv
      have heq1 : ((-p v) ^ 2) = (p v) ^ 2 := by ring
      have heq2 : (-p v - η) ^ 2 = (p v - (-η)) ^ 2 := by ring
      rw [heq1, heq2] at h
      exact h
    · have h1 : (∑ v ∈ A, d v * (-p v) ^ 2) = ∑ v ∈ A, d v * p v ^ 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        ring
      have h2 : (∑ v ∈ Al, d v * (-p v) ^ 2) =
          ∑ v ∈ Al, d v * p v ^ 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        ring
      rw [h1, h2] at hd
      exact hd

-- Sketch (manager's proof, constant 1/36): shift so μ̄ = 0; Q = Σ d p², Q± = Σ_{±p>0} d p²;
-- WLOG (p ↦ −p, which swaps the two orderings in (a)) Q₋ ≥ Q/2. Let t = √(Q/(9 d(A₀))).
-- Case 1, d({p ≥ −t}) ≥ d(A₀)/2: Ar = {p ≥ −t}, η = −t, Aℓ = {p ≤ −3t/2}. (c): for p ≤ 3η/2 ≤ 0,
-- |p − η| ≥ |p|/3. (d): Σ_{Aℓ} d p² ≥ Q₋ − Σ_{−3t/2 < p < 0} d p² ≥ Q/2 − (9/4) t² d(A₀) = Q/4.
-- Case 2, d({p < −t}) > d(A₀)/2: Ar = {p ≤ 0}, η = 0, Aℓ = {p > 0}. (c) trivial. (d): mean zero gives
-- Σ_{p>0} d p = Σ_{p<0} d |p| ≥ t d(A₀)/2, and Cauchy–Schwarz (Σ_{p>0} d p)² ≤ d(A₀) Q₊, so
-- Q₊ ≥ t² d(A₀)/4 = Q/36.
theorem rst_partition (A₀ : Finset V) (d p : V → ℝ) (hd : ∀ v ∈ A₀, 0 < d v)
    (hne : A₀.Nonempty) :
    let μ := (∑ v ∈ A₀, d v * p v) / ∑ v ∈ A₀, d v
    ∃ (Al Ar : Finset V) (η : ℝ), Al ⊆ A₀ ∧ Ar ⊆ A₀ ∧ Disjoint Al Ar ∧
      ((∀ u ∈ Al, ∀ v ∈ Ar, p u ≤ η ∧ η ≤ p v) ∨ (∀ u ∈ Al, ∀ v ∈ Ar, p v ≤ η ∧ η ≤ p u)) ∧
      (∑ v ∈ A₀, d v) / 2 ≤ ∑ v ∈ Ar, d v ∧
      (∀ v ∈ Al, (p v - μ) ^ 2 / 9 ≤ (p v - η) ^ 2) ∧
      (∑ v ∈ A₀, d v * (p v - μ) ^ 2) / 80 ≤ ∑ v ∈ Al, d v * (p v - μ) ^ 2 := by
  classical
  dsimp only
  set μ : ℝ := (∑ v ∈ A₀, d v * p v) / ∑ v ∈ A₀, d v with hμ
  have hSpos : 0 < ∑ v ∈ A₀, d v :=
    Finset.sum_pos (fun v hv => hd v hv) hne
  let q : V → ℝ := fun v => p v - μ
  have hmean : (∑ v ∈ A₀, d v * q v) = 0 := by
    have h1 : (∑ v ∈ A₀, d v * q v) =
        (∑ v ∈ A₀, d v * p v) - (∑ v ∈ A₀, d v) * μ := by
      calc
        (∑ v ∈ A₀, d v * q v) = ∑ v ∈ A₀, (d v * p v - d v * μ) := by
          apply Finset.sum_congr rfl
          intro v hv
          dsimp [q]
          ring
        _ = (∑ v ∈ A₀, d v * p v) - ∑ v ∈ A₀, d v * μ := by
          rw [Finset.sum_sub_distrib]
        _ = (∑ v ∈ A₀, d v * p v) - (∑ v ∈ A₀, d v) * μ := by
          rw [Finset.sum_mul]
    rw [h1, hμ]
    field_simp [hSpos.ne']
    ring
  obtain ⟨Al, Ar, η, hAl, hAr, hdisj, hsep, hwt, hc, hd'⟩ :=
    x4d_centered_all A₀ d q hd hne hmean
  refine ⟨Al, Ar, η + μ, hAl, hAr, hdisj, ?_, hwt, ?_, ?_⟩
  · rcases hsep with hsep | hsep
    · left
      intro u hu v hv
      have h := hsep u hu v hv
      dsimp [q] at h
      constructor <;> linarith [h.1, h.2]
    · right
      intro u hu v hv
      have h := hsep u hu v hv
      dsimp [q] at h
      constructor <;> linarith [h.1, h.2]
  · intro v hv
    have h := hc v hv
    dsimp [q] at h
    have heq : p v - (η + μ) = p v - μ - η := by ring
    rw [heq]
    exact h
  · have h2 : (∑ v ∈ Al, d v * q v ^ 2) =
        ∑ v ∈ Al, d v * (p v - μ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro v hv
      dsimp [q]
    rw [h2] at hd'
    have h1 : (∑ v ∈ A₀, d v * q v ^ 2) =
        ∑ v ∈ A₀, d v * (p v - μ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro v hv
      dsimp [q]
    rw [h1] at hd'
    exact hd'

end BlockFlow.Approx

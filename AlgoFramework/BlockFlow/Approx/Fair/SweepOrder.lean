import BlockFlow.Gen.CutCoords

/-!
# Lower threshold sets of a finite potential

For a zero-sum vector, a strictly positive pairing with a potential
implies a negative cut sum on a lower threshold set. This finite
layer-cake argument is the ordering step in the residual cut sweep of
Li and Li, *A Simple and Fast Algorithm for Fair Cuts*, §2.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n : ℕ}

/-- The lower threshold set of a potential, including all vertices at the threshold. -/
noncomputable def lower (p : Fin n → ℝ) (a : ℝ) : Finset (Fin n) :=
  univ.filter fun v => p v ≤ a

-- Sketch: Every cut of a threshold includes exactly the vertices whose potential
-- is at most its threshold value.
theorem mem_lower (p : Fin n → ℝ) (a : ℝ) (v : Fin n) : v ∈ lower p a ↔ p v ≤ a := by
  simp [lower]

-- Sketch: All potential values can be enclosed in a finite set V. Induct on V.
-- Replace its maximum M by the second largest value N, clipping the potential
-- above N. All lower cuts of the clipped potential either coincide with old cuts
-- or contain everyone. The removed layer has pairing (M−N) times the sum on the
-- highest vertices, which is nonpositive by the lower cut at N and zero sum.
-- A constant potential has zero pairing.
theorem pairing_nonpos_of_lower_nonneg {d : Fin n → ℝ} (hd : ZeroSum d)
    (p : Fin n → ℝ) (h : ∀ a, 0 ≤ cutDemand d (lower p a)) :
    ∑ v, p v * d v ≤ 0 := by
  classical
  have hzero : ∑ v, d v = 0 := hd
  suffices H : ∀ V : Finset ℝ, ∀ q : Fin n → ℝ, (∀ v, q v ∈ V) →
      (∀ a, 0 ≤ cutDemand d (lower q a)) → ∑ v, q v * d v ≤ 0 by
    exact H (univ.image p) p (fun v => by simp) h
  intro V
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro q hq hcut
    by_cases hV : V.Nonempty
    · let M := V.max' hV
      have hM : M ∈ V := V.max'_mem hV
      by_cases hV' : (V.erase M).Nonempty
      · let N := (V.erase M).max' hV'
        have hN : N ∈ V.erase M := (V.erase M).max'_mem hV'
        have hNM : N ≤ M := V.le_max' N (Finset.mem_erase.mp hN).2
        let q' : Fin n → ℝ := fun v => min (q v) N
        have hq' (v : Fin n) : q' v ∈ V.erase M := by
          by_cases hv : q v = M
          · simpa [q', hv, min_eq_right hNM] using hN
          · have hm : q v ∈ V.erase M := Finset.mem_erase.mpr ⟨hv, hq v⟩
            have hl : q v ≤ N := (V.erase M).le_max' _ hm
            simpa [q', min_eq_left hl] using hm
        have hcut' (a : ℝ) : 0 ≤ cutDemand d (lower q' a) := by
          by_cases ha : N ≤ a
          · have hfull : lower q' a = univ := by
              ext v
              exact ⟨fun _ => mem_univ _, fun _ => (mem_lower _ _ _).mpr
                ((min_le_right _ _).trans ha)⟩
            rw [hfull, cutDemand, hzero]
          · have he : lower q' a = lower q a := by
              ext v
              simp only [mem_lower, q', min_le_iff]
              exact or_iff_left ha
            rw [he]
            exact hcut a
        have hp := ih (V.erase M) (erase_ssubset hM) q' hq' hcut'
        have hdiff (v : Fin n) : q v = q' v + if q v ≤ N then 0 else M - N := by
          by_cases hv : q v ≤ N
          · simp [q', hv]
          · have he : q v = M := by
              by_contra hne
              have hm := Finset.mem_erase.mpr ⟨hne, hq v⟩
              exact hv ((V.erase M).le_max' _ hm)
            rw [if_neg hv]
            change q v = min (q v) N + (M - N)
            rw [min_eq_right (le_of_not_ge hv), he]
            ring
        have htop : (∑ v, if q v ≤ N then 0 else d v) ≤ 0 := by
          have hs : (∑ v, if q v ≤ N then 0 else d v) + cutDemand d (lower q N) = 0 := by
            calc
              _ = ∑ v, d v := by
                rw [cutDemand, lower, sum_filter, ← sum_add_distrib]
                apply sum_congr rfl
                intro v _
                by_cases hv : q v ≤ N <;> simp [hv]
              _ = 0 := hzero
          linarith [hcut N]
        have hsum : ∑ v, q v * d v = (∑ v, q' v * d v) +
            (M - N) * ∑ v, if q v ≤ N then 0 else d v := by
          rw [mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro v _
          nth_rewrite 1 [hdiff v]
          by_cases hv : q v ≤ N <;> simp [hv, add_mul]
        rw [hsum]
        exact add_nonpos hp (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hNM) htop)
      · have hconst (v : Fin n) : q v = M := by
          by_contra hne
          exact hV' ⟨q v, Finset.mem_erase.mpr ⟨hne, hq v⟩⟩
        simp_rw [hconst, ← mul_sum, hzero, mul_zero]
        exact le_rfl
    · have hfalse (v : Fin n) : False := hV ⟨q v, hq v⟩
      have hsum : ∑ v, q v * d v = 0 := sum_eq_zero fun v _ => (hfalse v).elim
      rw [hsum]

-- Sketch: A nonnegative lower-cut sum at every threshold would make the pairing
-- nonpositive. Therefore some threshold has strictly negative sum.
theorem exists_lower_cut_neg {d : Fin n → ℝ} (hd : ZeroSum d)
    (p : Fin n → ℝ) (h : 0 < ∑ v, p v * d v) :
    ∃ a, cutDemand d (lower p a) < 0 := by
  by_contra hnone
  have hn (a : ℝ) : 0 ≤ cutDemand d (lower p a) :=
    le_of_not_gt fun ha => hnone ⟨a, ha⟩
  exact (not_lt_of_ge (pairing_nonpos_of_lower_nonneg hd p hn)) h

end BlockFlow.Approx.Fair

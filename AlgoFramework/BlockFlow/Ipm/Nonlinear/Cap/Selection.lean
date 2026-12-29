import BlockFlow.Ipm.Nonlinear.Cap.SelectionRate

/-!
# Per-tick probability of a block update

The top-level threshold interval supplies the total probability of
selecting any block option. At a live state its suffix rate is
independent of block width, so the probability is at most 2/k
when the rate cap includes k and the draw alphabet is at least k.
-/

namespace BlockFlow.Ipm.Nonlinear.Cap

open BlockFlow.Rbcd SaddleSystem BlockFlow.Rbcd.Budget BlockFlow.Gen Finset

-- Sketch: Every block draw has a top coordinate in the suffix interval.
-- Bound that interval's cardinality and multiply by the possible second draws.
theorem selection_count (S : SaddleSystem) {B : ℝ} (hB : 0 < B) (D : ℕ) (r v) :
    ∑ g : Fin D × Fin D, (if IsBlock S (S.sel2 B D r v g) then (1 : ℝ) else 0) ≤
      ((D : ℝ)*(∑ i, S.blockRate r v i)/B + 1) * D := by
  classical
  let A := univ.filter fun x : Fin D =>
    Selection.threshold D B (S.leafWeight r v) S.p ≤ x.val ∧
      x.val < Selection.threshold D B (S.leafWeight r v) (S.p+S.q+S.p)
  let C := univ.filter fun g : Fin D × Fin D => IsBlock S (S.sel2 B D r v g)
  have hsub : C ⊆ A.product univ := by
    intro g hg
    have hg' := (mem_filter.mp hg).2
    obtain ⟨l, hl, hval⟩ := block_top_suffix S B D r v g hg'
    obtain ⟨ha,hb⟩ := selected_bounds hl
    have hmono1 := threshold_mono (D := D) hB (leaf_nonneg S r v) hval
    have hmono2 := threshold_mono (D := D) hB (leaf_nonneg S r v)
      (show l.val+1 ≤ S.p+S.q+S.p by omega)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmono1.trans ha, hb.trans_le hmono2⟩,
      mem_univ _⟩
  have hc : C.card ≤ A.card*D := by
    have h := card_le_card hsub
    change C.card ≤ (A ×ˢ (univ : Finset (Fin D))).card at h
    rw [card_product, card_univ, Fintype.card_fin] at h
    exact h
  have hcard : (A.card : ℝ) ≤ (D : ℝ)*(∑ i, S.blockRate r v i)/B + 1 := by
    have h := suffix_card_le (D := D) hB (leaf_nonneg S r v) (show S.p ≤ S.p+S.q+S.p by omega)
    rw [suffix_rate S r v] at h
    exact h
  have hsum : (∑ g : Fin D × Fin D, if IsBlock S (S.sel2 B D r v g) then (1 : ℝ) else 0) =
      (C.card : ℝ) := by
    rw [← sum_filter]
    simp [C]
  rw [hsum]
  exact (by exact_mod_cast hc : (C.card : ℝ) ≤ (A.card : ℝ)*D).trans
    (mul_le_mul_of_nonneg_right hcard (by positivity))

-- Sketch: Inside the cutoff, the total block rate is ≤52400U.
-- The sampling rate cap is ≥60000skU, so the exact mass is ≤1/k;
-- the alphabet lower bound pays once for the rounding error.
theorem block_count_cap {S : SaddleSystem} {rs vs} {U s k : ℝ}
    (hu : Initial S rs vs U) (hs : 1 ≤ s) (hk : 1 ≤ k)
    {D : ℕ} (hD : k ≤ (D : ℝ)) {r v}
    (hreg : (∑ c, |r c|)+∑ j, |v j| < cutoff U) :
    ∑ g : Fin D × Fin D,
      (if IsBlock S (S.sel2 (rate U (s*k)) D r v g) then (1 : ℝ) else 0) ≤
      2 * (Fintype.card (Fin D × Fin D) : ℝ) / k := by
  let R := rate U (s*k)
  have hU : 0 ≤ U := by linarith [hu.one_le]
  have hk0 : 0 < k := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hR : 0 < R := zero_lt_one.trans_le (rate_ge_one hu.one_le (mul_nonneg hs0 hk0.le))
  have hsum : ∑ i, S.blockRate r v i ≤ 52400 * U := sum_blockRate_budget hu hreg
  have hscale : (∑ i, S.blockRate r v i)*k ≤ R := calc
    _ ≤ (52400*U)*k := mul_le_mul_of_nonneg_right hsum hk0.le
    _ ≤ R := by
      unfold R rate
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg hk0.le hU),
        mul_nonneg hU hk0.le, hU]
  have hmass : (∑ i, S.blockRate r v i)/R ≤ 1/k := by
    rw [div_le_div_iff₀ hR hk0, one_mul]
    exact hscale
  have hround : (D : ℝ) ≤ D^2/k := by
    rw [le_div_iff₀ hk0]
    nlinarith only [mul_le_mul_of_nonneg_left hD (show 0 ≤ (D : ℝ) by positivity)]
  calc
    _ ≤ ((D : ℝ)*(∑ i, S.blockRate r v i)/R + 1)*D := selection_count S hR D r v
    _ ≤ ((D : ℝ)*(1/k) + 1)*D := by
      rw [mul_div_assoc]
      gcongr
    _ ≤ 2*(D : ℝ)^2/k := by
      rw [show ((D : ℝ)*(1/k)+1)*D = D^2/k+D by ring]
      rw [show 2*(D : ℝ)^2/k = 2*(D^2/k) by ring]
      linarith only [hround]
    _ = _ := by simp [Fintype.card_prod, sq]

end BlockFlow.Ipm.Nonlinear.Cap

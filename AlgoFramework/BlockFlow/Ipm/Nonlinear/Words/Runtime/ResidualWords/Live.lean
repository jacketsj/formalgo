import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceClock
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords

/-! Uniform final price scan work on a represented live state. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Residual
namespace LiveCost
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Rbcd.Budget Finset

variable {S : SaddleSystem} {D K n : Nat} {t : Trial S D K}
    {q : Precision t} {a : Layout} {z : Mutable} {pt : PriceTable}

noncomputable def levelBits (q : Precision t) : Nat := (⌈q.M+1⌉₊ : Nat).log2
noncomputable def rawBits (q : Precision t) (n : Nat) : Nat :=
  Nat.clog 2 ⌈(n:ℝ)^2*(t.U+8*q.M+1)⌉₊

-- The live norm controls both the exact price residual and the
-- rounding error. Its signed squared-grid numerator therefore has a
-- public bit bound regardless of the uncancelled raw parts.
theorem row_bounds (ha : Config q n a) (hp : pt.Rep t n)
    (hz : Retained q n a (CacheRep q n) z) (hl : Live S n a z)
    (j : Fin S.p) :
    Dyadic.level (args ((pt,n,z),j.val)).1 (absNumerator (args ((pt,n,z),j.val)).2.2.2.1) ≤ levelBits q ∧
    absNumerator (priceRaw (args ((pt,n,z),j.val))) ≤ 2^(rawBits q n) := by
  have hn := ha.positive
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U :=
    lt_of_not_ge fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h)
  let r := (observe S n z).1
  let v := (observe S n z).2
  have hr : ∑ c, |r c|≤q.M := by
    change (∑ c, |r c|)+(∑ j, |v j|)<cutoff t.U at hlive
    linarith [q.cover,show 0≤∑ j, |v j| from sum_nonneg fun _ _=>abs_nonneg _]
  have hv : |v j|≤q.M := by
    change (∑ c, |r c|)+(∑ j, |v j|)<cutoff t.U at hlive
    have h : ∑ j, |v j|≤q.M := by
      linarith [q.cover,show 0≤∑ c, |r c| from sum_nonneg fun _ _=>abs_nonneg _]
    exact (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ j)).trans h
  constructor
  · have h := priceProvider_cost_live ha hz hl.2 pt j
    rw [priceProvider_cost_exact] at h
    unfold providerFee at h
    change 4*Dyadic.level n (absNumerator (Storage.read z.1.2.1 j.val).1)+2*(pt.1.log2+1)+20 ≤ _ at h
    change Dyadic.level n (absNumerator (Storage.read z.1.2.1 j.val).1) ≤ _
    unfold levelBits
    omega
  have hg : |S.g j| ≤ t.U := (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ j)).trans t.initial.price
  have hd : |S.MT r j|≤q.M := by
    unfold MT
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun c hc => ?_).trans hr
    rw [abs_mul]
    have hm : |S.M c j|≤1 :=
      (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ c)).trans (S.col_sum j)
    simpa using mul_le_mul_of_nonneg_right hm (abs_nonneg (r c))
  have hreg : |S.mu*BlockFlow.H (v j)|≤q.M := by
    rw [abs_mul,abs_of_pos S.mu_pos]
    exact (show S.mu*|BlockFlow.H (v j)|≤|BlockFlow.H (v j)| by simpa using mul_le_mul_of_nonneg_right S.mu_le_one (abs_nonneg (BlockFlow.H (v j)))).trans
      ((BlockFlow.abs_H_le_abs _).trans hv)
  have hres : |S.priceResidual r v j|≤t.U+2*q.M := by
    unfold priceResidual
    have h := (abs_add_le (S.g j+S.MT r j) (S.mu*BlockFlow.H (v j))).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hg hd)) hreg)
    linarith
  let y := priceRaw (pt.residualInput n z j.val)
  have h1 : |value n (downGrid n y)-S.priceResidual r v j|≤6*q.M*(1/(n:ℝ)) :=
    pt.residual_error hn hp hz.2 hlive j
  have h2 := (downGrid_error hn y).le
  have h3 : |squaredValue n y|≤t.U+8*q.M+1 := by
    have h := (abs_sub_le (squaredValue n y) (value n (downGrid n y)) (S.priceResidual r v j)).trans
      (add_le_add (by simpa only [abs_sub_comm] using h2) h1)
    have h' := (abs_sub_le (squaredValue n y) (S.priceResidual r v j) 0).trans
      (add_le_add h (by simpa using hres))
    rw [sub_zero] at h'
    have hδ : 1/(n:ℝ)≤1 := (div_le_iff₀ hnR).mpr (by simpa using hn1)
    have hM : 0≤q.M := (abs_nonneg (v j)).trans hv
    have hm := mul_le_mul_of_nonneg_left hδ (show 0≤6*q.M by positivity)
    linarith
  change absNumerator y ≤ _
  apply Nat.le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [numerator_le_iff hn]
  apply h3.trans
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)).mpr
  simpa [mul_comm] using Nat.le_ceil ((n:ℝ)^2*(t.U+8*q.M+1))

-- The scan price is linear in the actual represented column count.
theorem work_live (ha : Config q n a) (hp : pt.Rep t n)
    (hz : Retained q n a (CacheRep q n) z) (hl : Live S n a z) :
    work (pt,n,z) ≤ S.p*(4*levelBits q+4*rawBits q n+27)+5 := by
  have hcount : count (pt,n,z)=S.p := hp.cols
  rw [← hcount]
  apply work_bits
  · intro j hj
    let jj : Fin S.p := ⟨j,by simpa only [hcount] using hj⟩
    exact (row_bounds ha hp hz hl jj).1
  · intro j hj
    let jj : Fin S.p := ⟨j,by simpa only [hcount] using hj⟩
    exact (row_bounds ha hp hz hl jj).2

end LiveCost
end BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords

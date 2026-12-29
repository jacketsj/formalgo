import BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalWords
import BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalBuild
import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords.Live

/-! # Represented primal residual scan cost -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Residual

-- Packed nonoverlapping descriptors have exactly one visit per
-- supplied matrix entry. This covers empty rows and empty arrays.
theorem volume_ofRows (rows : List (List Storage.Entry)) (n : Nat) (μ : Parts)
    (z : Mutable) (fs : List Parts) :
    volume (PrimalTable.ofRows rows,n,μ,z,fs)=(PrimalTable.ofRows rows).2.length := by
  unfold volume
  have hc : count (PrimalTable.ofRows rows,n,μ,z,fs)=rows.length :=
    (PrimalTable.ofRows_size rows).1
  rw [hc,(PrimalTable.ofRows_size rows).2,List.length_flatten]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    have h : i<rows.length := by simpa using hj
    change ((PrimalTable.ofRows rows).row i).2=rows[i].length
    rw [PrimalTable.ofRows_row rows h]

theorem volume_canonical (S : BlockFlow.Rbcd.SaddleSystem) (n : Nat) (μ : Parts)
    (z : Mutable) (fs : List Parts) :
    volume (PrimalTable.canonical S n,n,μ,z,fs)=(PrimalTable.canonical S n).2.length :=
  volume_ofRows _ n μ z fs

namespace LiveCost
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Rbcd.Budget BlockFlow.Impl.Finite Finset

variable {S : SaddleSystem} {D K n : Nat} {t : Trial S D K}
    {q : Precision t} {a : Layout} {z : Mutable} {P : PrimalTable}

noncomputable def rawBits (q : Precision t) (n : Nat) (A : ℝ) : Nat :=
  Nat.clog 2 ⌈(n:ℝ)^2*(A+6*q.M)⌉₊

-- The nonlinear provider is independently funded. Its actual
-- returned coordinate bound is the only additional numerical input
-- needed for the ordinary-grid sparse residual scan.
theorem row_bounds (ha : Config q n a) (hp : P.Rep S n)
    (hz : Retained q n a (CacheRep q n) z) (hl : Live S n a z)
    (fs : List Parts) (c : Fin S.N) {A : ℝ} (hF : |value n (Storage.read fs c.val)|≤A) :
    rowLevel ((P,n,truncateReal n S.mu,z,fs),c.val)≤ResidualWords.LiveCost.levelBits q ∧
    absNumerator (rawAt ((P,n,truncateReal n S.mu,z,fs),c.val))≤2^(rawBits q n A) := by
  have hn := ha.positive
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hM : 1≤q.M := by
    have h := q.cover
    unfold cutoff at h
    linarith [t.initial.one_le]
  have hδ : 1/(n:ℝ)≤1 := (div_le_iff₀ hnR).mpr (by simpa using hn1)
  have hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U :=
    lt_of_not_ge fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h)
  let r := (observe S n z).1
  let v := (observe S n z).2
  have hr : ∑ c, |r c|≤q.M := by
    change (∑ c, |r c|)+(∑ j, |v j|)<cutoff t.U at hlive
    linarith [q.cover,show 0≤∑ j, |v j| from sum_nonneg fun _ _=>abs_nonneg _]
  have hv : ∑ j, |v j|≤q.M := by
    change (∑ c, |r c|)+(∑ j, |v j|)<cutoff t.U at hlive
    linarith [q.cover,show 0≤∑ c, |r c| from sum_nonneg fun _ _=>abs_nonneg _]
  have hc : |r c|≤q.M := (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ c)).trans hr
  let u := Storage.read z.1.1 c.val
  constructor
  · have hnum := (div_le_iff₀ hnR).mp (show (absNumerator u:ℝ)/(n:ℝ)≤q.M by rw [absNumerator_value]; exact hc)
    let W := ⌈q.M+1⌉₊
    have hnW : absNumerator u+n ≤ W*n := by
      have hceil : q.M+1 ≤ (W:ℝ) := Nat.le_ceil _
      have h := mul_le_mul_of_nonneg_right hceil hnR.le
      have hh : (absNumerator u:ℝ)+(n:ℝ) ≤ (W:ℝ)*(n:ℝ) := by nlinarith only [h,hnum]
      exact_mod_cast hh
    change Dyadic.level n (absNumerator u)≤W.log2
    unfold Dyadic.level Library.ratioLength
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hnW))
  have hd : |S.Mv v c|≤q.M := by
    unfold Mv
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun j hj => ?_).trans hv
    rw [abs_mul]
    have hm : |S.M c j|≤1 := (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ c)).trans (S.col_sum j)
    simpa using mul_le_mul_of_nonneg_right hm (abs_nonneg (v j))
  have hdot := P.row_dot_error hn hp z c hv
  have hdot' : |squaredValue n (rowDot (P.rowInput z c.val))|≤2*q.M := by
    have h := (abs_sub_le (squaredValue n (rowDot (P.rowInput z c.val))) (S.Mv v c) 0).trans
      (add_le_add hdot (by simpa using hd))
    rw [sub_zero] at h
    have h' := mul_le_mul_of_nonneg_left hδ (show 0≤q.M by linarith)
    linarith
  have hμ : |S.mu|≤1 := by rw [abs_of_pos S.mu_pos]; exact S.mu_le_one
  have hreg := muH_grid_error hn hM hμ u hc
  have hreg' : |S.mu*BlockFlow.H (value n u)|≤q.M := by
    rw [abs_mul,abs_of_pos S.mu_pos]
    exact (show S.mu*|BlockFlow.H (value n u)|≤|BlockFlow.H (value n u)| by
      simpa using mul_le_mul_of_nonneg_right S.mu_le_one (abs_nonneg (BlockFlow.H (value n u)))).trans
      ((BlockFlow.abs_H_le_abs _).trans hc)
  have hH : |value n (truncateReal n S.mu)*value n (Dyadic.forward n u)|≤4*q.M := by
    have h := (abs_sub_le (value n (truncateReal n S.mu)*value n (Dyadic.forward n u))
      (S.mu*BlockFlow.H (value n u)) 0).trans (add_le_add hreg (by simpa using hreg'))
    rw [sub_zero] at h
    have h' := mul_le_mul_of_nonneg_left hδ (show 0≤3*q.M by linarith)
    linarith
  let y := primalRawEstimate n (truncateReal n S.mu) (Storage.read fs c.val) u (rowDot (P.rowInput z c.val))
  have hraw : |squaredValue n y|≤A+6*q.M := by
    unfold y
    rw [primalRawEstimate_value hn]
    have h := (abs_add_le (value n (Storage.read fs c.val)-squaredValue n (rowDot (P.rowInput z c.val)))
      (value n (truncateReal n S.mu)*value n (Dyadic.forward n u))).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add hF hdot')) hH)
    linarith
  change absNumerator y≤_
  apply Nat.le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [numerator_le_iff hn]
  apply hraw.trans
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)).mpr
  simpa [mul_comm] using Nat.le_ceil ((n:ℝ)^2*(A+6*q.M))

-- The cost input bound A may be supplied by any represented cost
-- provider. The exact scanned volume, including any repeated row
-- intervals, remains explicit.
theorem work_live (ha : Config q n a) (hp : P.Rep S n)
    (hz : Retained q n a (CacheRep q n) z) (hl : Live S n a z)
    (fs : List Parts) {A : ℝ} (hF : ∀ c : Fin S.N, |value n (Storage.read fs c.val)|≤A) :
    work (P,n,truncateReal n S.mu,z,fs) ≤
      2*volume (P,n,truncateReal n S.mu,z,fs)+S.N*(4*ResidualWords.LiveCost.levelBits q+4*rawBits q n A+32)+5 := by
  have hcount : count (P,n,truncateReal n S.mu,z,fs)=S.N := hp.length
  rw [← hcount]
  apply work_bits
  · intro j hj
    let c : Fin S.N := ⟨j,by simpa only [hcount] using hj⟩
    exact (row_bounds ha hp hz hl fs c (hF c)).1
  · intro j hj
    let c : Fin S.N := ⟨j,by simpa only [hcount] using hj⟩
    exact (row_bounds ha hp hz hl fs c (hF c)).2

-- On the canonical compact matrix, substitute the exact number of
-- supported matrix entries for the visited volume.
theorem work_canonical (ha : Config q n a)
    (hz : Retained q n a (CacheRep q n) z) (hl : Live S n a z)
    (fs : List Parts) {A : ℝ} (hF : ∀ c : Fin S.N, |value n (Storage.read fs c.val)|≤A) :
    work (PrimalTable.canonical S n,n,truncateReal n S.mu,z,fs) ≤
      2*(PrimalTable.canonical S n).2.length+S.N*(4*ResidualWords.LiveCost.levelBits q+4*rawBits q n A+32)+5 := by
  have h := work_live ha (PrimalTable.canonical_rep S n) hz hl fs hF
  rwa [volume_canonical] at h

end LiveCost

end BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalWords

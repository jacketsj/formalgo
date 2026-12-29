import BlockFlow.Ipm.Nonlinear.Words.Runtime.IncidentWords
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Members
import BlockFlow.Ipm.Nonlinear.Cap.Stored.OfCall

/-! # Exact sparse incidence work at a selected block
Count the actual sparse row visits by the original nonzero
matrix entries in the block. The original row-support bound,
rather than a bound on absolute row mass, pays this volume. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Saddle
open BlockFlow.Spec Finset

namespace Members

theorem table_length (S : SaddleSystem) (n : ℕ) (i : Fin S.q)
    (slot : Fin S.N → ℕ) : (table S n i slot).length=S.blockDim i := by
  simp [table,Setup.length_members]

theorem table_length_le {S : SaddleSystem} {D K : ℕ} (t : Trial S D K)
    (n : ℕ) (i : Fin S.q) (slot : Fin S.N → ℕ) :
    ((table S n i slot).length : ℝ)≤t.k := by
  rw [table_length]
  exact t.dim i

end Members

namespace Incident

theorem rowSupport_count (S : SaddleSystem) (i : Fin S.q) (j : Fin S.p) :
    (rowSupport S i j).length=(univ.filter fun c=>S.blk c=i ∧ S.M c j≠0).card := by
  have he : (rowSupport S i j).toFinset=univ.filter fun c=>S.blk c=i ∧ S.M c j≠0 := by
    ext c
    simp [rowSupport_mem]
  rw [← he,List.toFinset_card_of_nodup (rowSupport_nodup S i j)]

-- Sketch: each nonzero matrix entry supplies positive mass to its
-- block-column aggregate. Thus every nonzero row counted in the
-- original matrix occurs in a supported column.
theorem support_of_nonzero (S : SaddleSystem) {i : Fin S.q} {j : Fin S.p} {c : Fin S.N}
    (hc : S.blk c=i) (hm : S.M c j≠0) : S.mBlock i j≠0 := by
  have h : |S.M c j|≤S.mBlock i j := by
    unfold mBlock
    exact single_le_sum (f:=fun c => |S.M c j|) (fun _ _=>abs_nonneg _)
      (mem_filter.mpr ⟨mem_univ _,hc⟩)
  exact (ne_of_gt ((abs_pos.mpr hm).trans_le h))

-- Sketch: the support list contains every nonzero block-column
-- incidence once. A column outside that list has no nonzero entry
-- in this block. Count all entries by columns and transpose the
-- resulting finite double sum to count by member rows instead.
theorem columns_volume (S : SaddleSystem) (n : ℕ) (i : Fin S.q)
    (slot : Fin S.N → ℕ) :
    ((columns S n i slot).map (fun c=>c.2.2.length)).sum=
      ∑ c with S.blk c=i, (univ.filter fun j=>S.M c j≠0).card := by
  unfold columns
  rw [List.map_map,← List.sum_toFinset _ (support_nodup S i)]
  have he : (support S i).toFinset=univ.filter fun j=>S.mBlock i j≠0 := by
    ext j
    simp [support_mem]
  rw [he]
  simp only [Function.comp_apply,column,List.length_map,rowSupport_count]
  have hs : (∑ j with S.mBlock i j≠0, (univ.filter fun c=>S.blk c=i ∧ S.M c j≠0).card) =
      ∑ j, (univ.filter fun c=>S.blk c=i ∧ S.M c j≠0).card := by
    apply sum_subset (filter_subset _ _)
    intro j _ hj
    have hz : S.mBlock i j=0 := by simpa using hj
    have hEmpty : (univ.filter fun c=>S.blk c=i ∧ S.M c j≠0)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨hb,hm⟩ := (mem_filter.mp hc).2
      exact support_of_nonzero S hb hm hz
    rw [hEmpty,card_empty]
  rw [hs]
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hc : S.blk c=i
  · simp [hc]
  · simp [hc]

end Incident

namespace IncidentWords

-- Sketch: the physical packed incidence traversal visits exactly
-- the original rows of the supplied compact columns.
theorem volume_exact (S : SaddleSystem) (n : ℕ) (i : Fin S.q)
    (slot : Fin S.N → ℕ) (z : Mutable) (answer : List Parts) :
    volume (n,z,answer,tableOf (Incident.columns S n i slot))=
      ∑ c with S.blk c=i, (univ.filter fun j=>S.M c j≠0).card := by
  rw [volume_of,Incident.columns_volume]

theorem volume_le_rowSupport (S : SaddleSystem) {L : ℕ} (hr : S.RowSupport L)
    (n : ℕ) (i : Fin S.q) (slot : Fin S.N → ℕ) (z : Mutable) (answer : List Parts) :
    volume (n,z,answer,tableOf (Incident.columns S n i slot))≤S.blockDim i*L := by
  rw [volume_exact]
  calc
    _ ≤ ∑ _c with S.blk _c=i, L := sum_le_sum fun c _=>hr c
    _ = _ := by simp [blockDim]

-- Sketch: without a separate row-sparsity hypothesis, every member
-- row still touches only columns in the selected block's support.
-- This pays a coarser volume bound for arbitrary Trial data.
theorem volume_le_trial {S : SaddleSystem} {D K : ℕ} (t : Trial S D K)
    (n : ℕ) (i : Fin S.q) (slot : Fin S.N → ℕ) (z : Mutable) (answer : List Parts) :
    volume (n,z,answer,tableOf (Incident.columns S n i slot))≤S.blockDim i*t.Lc := by
  rw [volume_exact]
  refine (sum_le_sum (g:=fun _=>t.Lc) ?_).trans_eq (by simp [blockDim])
  intro c hc
  refine (card_le_card (t:=(univ.filter fun j=>S.mBlock i j≠0)) ?_).trans (t.support i)
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,Incident.support_of_nonzero S (mem_filter.mp hc).2 (mem_filter.mp hj).2⟩

theorem count_le_trial {S : SaddleSystem} {D K : ℕ} (t : Trial S D K)
    (n : ℕ) (i : Fin S.q) (slot : Fin S.N → ℕ) (z : Mutable) (answer : List Parts) :
    count (n,z,answer,tableOf (Incident.columns S n i slot))≤t.Lc := by
  change ((Incident.columns S n i slot).map (fun c=>(c.1,c.2.1))).length≤_
  rw [List.length_map]
  exact Incident.columns_count t n i slot

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}

-- Sketch: the concrete call has row support ≤2·overlap+1 and block
-- dimension ≤k. Their product is exactly the trial's Lc, so even
-- repeated column incidences across different members are funded.
theorem volume_ofCall_le (c : Call d q overlap) (k : ℕ) (hk : BlockWidth I k)
    (resp : Response c.saddle) (ha : CallApprox c k resp)
    (n : ℕ) (i : Fin c.saddle.q) (slot : Fin c.saddle.N → ℕ)
    (z : Mutable) (answer : List Parts) :
    volume (n,z,answer,tableOf (Incident.columns c.saddle n i slot))≤
      (ofCall c k hk resp ha).Lc := by
  have ht := c.active.ipm.1.tau_pos.le
  have hd := system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp ht hk i
  have hr := (system_rowSupport_with c.reply.property.overlap :
      c.saddle.RowSupport _)
  exact (volume_le_rowSupport c.saddle hr n i slot z answer).trans
    (Nat.mul_le_mul_right _ hd)

theorem work_ofCall_le (c : Call d q overlap) (k : ℕ) (hk : BlockWidth I k)
    (resp : Response c.saddle) (ha : CallApprox c k resp)
    (n : ℕ) (i : Fin c.saddle.q) (slot : Fin c.saddle.N → ℕ)
    (z : Mutable) (answer : List Parts) :
    work (n,z,answer,tableOf (Incident.columns c.saddle n i slot))≤
      15*(ofCall c k hk resp ha).Lc+5 := by
  have hv := volume_ofCall_le c k hk resp ha n i slot z answer
  have hc := count_le_trial (ofCall c k hk resp ha) n i slot z answer
  unfold work
  omega

end IncidentWords
end BlockFlow.Ipm.Nonlinear.Words.Runtime

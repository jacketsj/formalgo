import BlockFlow.Impl.Fair.ProgressColumns
import Engine.Library.SegmentTranspose
import Engine.Library.FamilyTransposeFinite

/-! Convert canonical sparse solver segments to both directions of incidence. -/

namespace BlockFlow.Impl.Fair.ProgressWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open WeightLoop

variable {n L : ℕ} (r : Fin L → List (Fin n))

theorem inverse_rows :
    FamilyTranspose.inverseRows n (SegmentSums.keys r) =
      SegmentSums.keys (Buckets.row (Buckets.transpose r)) := by
  unfold FamilyTranspose.inverseRows
  apply List.ext_getElem
  · simp [SegmentSums.keys]
  · intro i hi hj
    have hn : i < n := by simpa using hi
    let v : Fin n := ⟨i,hn⟩
    let flag := fun (_ : Unit) (j : Nat) =>
      if i ∈ ((SegmentSums.keys r)[j]?).getD [] then 0 else 1
    have hf : ∀ j : Fin L, decide (flag () j.val = 0) = decide (v ∈ r j) := by
      intro j
      simp [flag,SegmentSums.keys,j.isLt,List.mem_map,v]
      constructor
      · rintro ⟨a,ha,he⟩
        exact (show a = ⟨i,hn⟩ from Fin.ext he) ▸ ha
      · intro h
        exact ⟨⟨i,hn⟩,h,rfl⟩
    have he := IndexFilter.selected_eq (fun _ => L) flag () _ rfl hf
    simp only [IndexFilter.selected,flag] at he
    rw [List.getElem_map,List.getElem_range]
    simp only [SegmentSums.keys,List.length_ofFn,List.getElem_ofFn,Buckets.row_transpose]
    simpa [SegmentSums.keys] using he

theorem transpose :
    SegmentTranspose.output (n,L,SegmentLayout.csr (Solve.segments r)) =
      (Solve.segments r,Solve.segments (Buckets.row (Buckets.transpose r))) := by
  have hv : FamilyTranspose.Valid n (SegmentSums.keys r) := by
    intro a ha v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact i.isLt
  have hs : (n,L,SegmentLayout.csr (Solve.segments r)) =
      FamilyTranspose.source n (SegmentSums.keys r) := by
    rw [segments,SegmentLayout.csr_pack]
    simp [FamilyTranspose.source,SegmentSums.keys]
  rw [hs,SegmentTranspose.output,FamilyTranspose.output_eq n _ hv,inverse_rows]
  simp only [SegmentTranspose.views,FamilyTranspose.source,SegmentLayout.unpack_encode,segments]

end BlockFlow.Impl.Fair.ProgressWords

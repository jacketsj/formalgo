import Engine.RationalSegmentCSR
import Engine.RationalSegmentExact
import Engine.RationalSegmentCost

/-! Exact structural charge for already packed rational reductions.
A malformed offset table can describe overlapping intervals; charge
the actual clamped interval lengths. A canonical CSR table visits
exactly its stored payload once. -/

namespace Engine.RationalWords.SegmentCSR
open Engine

def volume (csr : List Nat × List Nat) : Nat :=
  ((List.range csr.1.length).map (fun i =>
    min (Segments.size csr i) (csr.2.length-Segments.start csr i))).sum

theorem header_read (x : Input) (i : Nat) (hi : i < count x) :
    RowBatch.header (prepare x).1 i = header x i := by
  simp [RowBatch.header,prepare,Coordinates.read,hi]

theorem volume_eq (x : Input) :
    RowBatch.volume SegmentSums.size SegmentSums.view (RowBatch.allocated (prepare x).1) =
      volume x.2.2 := by
  unfold RowBatch.volume volume
  congr 1
  apply List.map_congr_left
  intro i hi
  have hlt : i < count x := List.mem_range.mp hi
  change SegmentSums.size (SegmentSums.view (prepare x).1.2.1 (RowBatch.header (prepare x).1 i)) = _
  rw [header_read x i hlt]
  rfl

theorem work_eq (x : Input) :
    work x = 4*count x+10+volume x.2.2*(Guard.work (x.1,0,zero,zero)+4)+
      count x*(Guard.work (x.1,0,zero,zero)+8) := by
  unfold work SegmentSums.work RowBatch.buildWork
  rw [RowBatch.work_eq,volume_eq]
  change 3*count x+6+(count x+1+(volume x.2.2*(Guard.work (x.1,0,zero,zero)+4)+
    count x*(Guard.work (x.1,0,zero,zero)+8)+3)) = _
  omega

theorem output_length (x : Input) : (output x).2.length = count x := by
  unfold output SegmentSums.build RowBatch.build
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated])]
  simp [RowBatch.allocated,prepare]

theorem volume_encode (rows : List (List Nat)) : volume (Segments.encode rows) =
    (Segments.encode rows).2.length := by
  apply Eq.trans _ (Segments.total_sizes rows)
  unfold volume
  congr 1
  apply List.map_congr_left
  intro i hi
  have hlt : i < rows.length := by simpa using List.mem_range.mp hi
  have he := Segments.stop_eq_start_add hlt
  have hp := Segments.stop_le_payload hlt
  have hs := Segments.size_encode hlt
  rw [hs]
  exact min_eq_left (by omega)

/-- Even a malformed table is bounded by the product of the two array
lengths. The actual work theorem retains the sharper visited volume. -/
theorem volume_le (csr : List Nat × List Nat) : volume csr ≤ csr.1.length*csr.2.length := by
  have h := RowBatch.volume_le SegmentSums.size SegmentSums.view
    (RowBatch.allocated (prepare (0,[],csr)).1) csr.2.length (fun i =>
      (min_le_right _ _).trans (Nat.sub_le _ _))
  rw [volume_eq] at h
  exact h

theorem output_exact {n m C : Nat} {r : Fin n → List (Fin m)} {f : Fin m → ℚ}
    (h : SegmentSums.Safe r f C) :
    (output (pack r f C)).2 = List.ofFn (fun j => (1,encode ((r j).map f).sum)) := by
  unfold output
  rw [prepare_pack]
  exact SegmentSums.build_exact h

end Engine.RationalWords.SegmentCSR

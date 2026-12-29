import Engine.Library.SegmentLayout

/-! The two sparse representations agree including when offsets repeat. -/

namespace Engine.Library.SegmentLayout
open Engine PrependSegment

theorem csr_pack (xs : List (List Nat)) : csr (pack xs) = Segments.encode xs := by
  refine Prod.ext ?_ rfl
  apply List.ext_getElem
  · simp [csr,pack]
  · intro i hi hj
    have h : i < xs.length := by simpa using hj
    have he := Segments.stop_eq_start_add (xs := xs) h
    unfold Segments.stop at he
    rw [List.getElem?_eq_getElem hj,Option.getD_some] at he
    simp only [csr,pack,last,List.getElem_map,List.getElem_range]
    rw [he]
    simp [Coordinates.read,h]

theorem unpack_encode (xs : List (List Nat)) :
    unpack (Segments.encode xs) = pack xs := by
  refine Prod.ext rfl (Prod.ext (Segments.encode_count xs) ?_)
  simp only [unpack,pack,Segments.encode_count]
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  change (Segments.start (Segments.encode xs) i,Segments.size (Segments.encode xs) i) = _
  rw [Segments.size_encode h]
  simp [Coordinates.read,h]

end Engine.Library.SegmentLayout

import Engine.Library.CSRMapLeadingExact

/-! Exact allocation size and a sparse work envelope for the leading
cell traversal, including overlapping or malformed source offsets. -/

namespace Engine.Library.CSRMapLeading
open Engine

variable {A : Type} [Inhabited A]

theorem total_eq (x : Table A) : total x=volume x+count x := by
  let rs := (sizes x).map (fun n => List.replicate n 0)
  have hs : rs.map List.length=sizes x := by simp [rs,List.map_map,Function.comp_def]
  have he : ends x=(Segments.encode rs).1 := by
    unfold ends
    rw [← hs,Segments.prefixEnds_eq]
    rfl
  have ht : total x=(Segments.encode rs).2.length := by
    unfold total
    rw [he,Segments.encode_count,← Segments.end_of_rows rs]
    by_cases hr : rs.length=0
    · have hz : rs=[] := List.length_eq_zero_iff.mp hr
      rw [hz]
      rfl
    · unfold Segments.start Segments.stop
      rw [if_neg hr]
  rw [ht,Segments.encode_length,hs]
  have h (is : List Nat) : ((is.map fun i => size x i+1).sum)=(is.map (size x)).sum+is.length := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  unfold sizes volume
  rw [h,List.length_range]

theorem work_eq (x : Table A) : work x=3*volume x+16*count x+20 := by
  unfold work
  rw [total_eq]
  omega

end Engine.Library.CSRMapLeading

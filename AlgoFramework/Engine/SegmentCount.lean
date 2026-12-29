import Engine.RangeWork
namespace Engine.Segments
variable {A : Type}

/-- On an arbitrary offset table count the clamped lengths. This
remains valid even with gaps, overlaps or out-of-range offsets. -/
theorem flatten_decode_length (z : List Nat × List A) :
    (decode z).flatten.length =
      (List.range z.1.length).foldl (fun n i => n + rowLength z i) 0 := by
  simp only [decode, List.length_flatten, List.map_map, Function.comp_def, slice_length]
  rw [← List.foldl_map]
  exact List.sum_eq_foldl

theorem fold_rowLengths (xs : List (List A)) :
    (List.range xs.length).foldl (fun n i => n + rowLength (encode xs) i) 0 =
      xs.flatten.length := by
  rw [← total_rowLengths_length, List.sum_eq_foldl, List.foldl_map]

/-- The equivalent fold after each row length has been translated back
to an observation of the original collection. -/
theorem fold_indexed_lengths (xs : List (List A)) :
    (List.range xs.length).foldl (fun n i => n + ((xs[i]?).getD []).length) 0 =
      xs.flatten.length := by
  rw [← sum_indexed_lengths, List.sum_eq_foldl, List.foldl_map]

/-- On the image of the encoding, all rows together use exactly the
payload. No monotonicity assumption is necessary at the call site. -/
theorem canonical_total (xs : List (List A)) :
    (List.range (encode xs).1.length).foldl (fun n i => n + rowLength (encode xs) i) 0 =
      (encode xs).2.length := by
  rw [encode_count, fold_rowLengths]
  rfl

theorem slice_lengths (xs : List (List A)) :
    ((List.range xs.length).map (slice (encode xs))).flatten.length = xs.flatten.length := by
  simpa only [decode, encode_count, decode_encode] using
    congrArg (fun x : List (List A) => x.flatten.length) (decode_encode xs)

end Engine.Segments

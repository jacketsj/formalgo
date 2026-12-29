import Engine.Segments

/-! Total reads from the segmented representation. These laws describe
the decoded list even when its offsets are malformed, without traversing
or constructing any of its rows. -/

namespace Engine.Segments
variable {A : Type}

/-- The length of the decoded row, clamped to the remaining payload.
Out-of-range row indices automatically have size zero. -/
def rowLength (z : List Nat × List A) (i : Nat) : Nat :=
  min (size z i) (z.2.length - start z i)

/-- Read an entry of the decoded row, defaulting on either an invalid
row or an invalid column. -/
def entry (z : List Nat × List A) (i j : Nat) (fallback : A) : A :=
  if j < rowLength z i then (z.2[start z i + j]?).getD fallback else fallback

theorem size_invalid (z : List Nat × List A) {i : Nat} (hi : z.1.length ≤ i) :
    size z i = 0 := by
  simp [size, stop, List.getElem?_eq_none hi]

theorem rowLength_invalid (z : List Nat × List A) {i : Nat} (hi : z.1.length ≤ i) :
    rowLength z i = 0 := by
  simp [rowLength, size_invalid z hi]

theorem slice_invalid (z : List Nat × List A) {i : Nat} (hi : z.1.length ≤ i) :
    slice z i = [] := by
  simp [slice, size_invalid z hi]

@[simp] theorem decode_length (z : List Nat × List A) :
    (decode z).length = z.1.length := by simp [decode]

/-- A default-empty row equals the represented slice at every index. -/
@[simp] theorem decode_row (z : List Nat × List A) (i : Nat) :
    ((decode z)[i]?).getD [] = slice z i := by
  by_cases hi : i < z.1.length
  · simp [decode, List.getElem?_range hi]
  · have hn : (decode z).length ≤ i := by simpa using Nat.le_of_not_gt hi
    rw [List.getElem?_eq_none hn, slice_invalid z (Nat.le_of_not_gt hi)]
    rfl

@[simp] theorem decode_getD_row (z : List Nat × List A) (i : Nat) :
    (decode z).getD i [] = slice z i := by
  rw [List.getD_eq_getElem?_getD, decode_row]

@[simp] theorem slice_length (z : List Nat × List A) (i : Nat) :
    (slice z i).length = rowLength z i := by
  simp [slice, rowLength]

@[simp] theorem decode_rowLength (z : List Nat × List A) (i : Nat) :
    (((decode z)[i]?).getD []).length = rowLength z i := by
  rw [decode_row, slice_length]

@[simp] theorem decode_getD_rowLength (z : List Nat × List A) (i : Nat) :
    ((decode z).getD i []).length = rowLength z i := by
  rw [decode_getD_row, slice_length]

@[simp] theorem slice_getElem? (z : List Nat × List A) (i j : Nat) :
    (slice z i)[j]? = if j < rowLength z i then z.2[start z i + j]? else none := by
  by_cases hj : j < rowLength z i
  · have hsize : j < size z i := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
    rw [if_pos hj, slice, List.getElem?_take_of_lt hsize, List.getElem?_drop]
  · have hlen : (slice z i).length ≤ j := by
      rw [slice_length]
      exact Nat.le_of_not_gt hj
    rw [if_neg hj, List.getElem?_eq_none hlen]

@[simp] theorem slice_entry (z : List Nat × List A) (i j : Nat) (fallback : A) :
    ((slice z i)[j]?).getD fallback = entry z i j fallback := by
  rw [slice_getElem?]
  unfold entry
  split <;> rfl

@[simp] theorem slice_getD (z : List Nat × List A) (i j : Nat) (fallback : A) :
    (slice z i).getD j fallback = entry z i j fallback := by
  rw [List.getD_eq_getElem?_getD, slice_entry]

@[simp] theorem decode_entry (z : List Nat × List A) (i j : Nat) (fallback : A) :
    ((((decode z)[i]?).getD [])[j]?).getD fallback = entry z i j fallback := by
  rw [decode_row, slice_entry]

@[simp] theorem decode_entry_getD (z : List Nat × List A) (i j : Nat) (fallback : A) :
    (((decode z)[i]?).getD []).getD j fallback = entry z i j fallback := by
  rw [decode_row, slice_getD]

@[simp] theorem decode_getD_entry (z : List Nat × List A) (i j : Nat) (fallback : A) :
    (((decode z).getD i [])[j]?).getD fallback = entry z i j fallback := by
  rw [decode_getD_row, slice_entry]

@[simp] theorem decode_getD_getD (z : List Nat × List A) (i j : Nat) (fallback : A) :
    ((decode z).getD i []).getD j fallback = entry z i j fallback := by
  rw [decode_getD_row, slice_getD]

/-- The total length law specializes to ordinary encoded rows, including
the default empty row at invalid indices. -/
theorem rowLength_encode (xs : List (List A)) (i : Nat) :
    rowLength (encode xs) i = ((xs[i]?).getD []).length := by
  rw [← decode_rowLength, decode_encode]

theorem entry_encode (xs : List (List A)) (i j : Nat) (fallback : A) :
    entry (encode xs) i j fallback = (((xs[i]?).getD [])[j]?).getD fallback := by
  rw [← decode_entry, decode_encode]

theorem rowLength_encode_of_lt {xs : List (List A)} {i : Nat} (hi : i < xs.length) :
    rowLength (encode xs) i = xs[i].length := by
  rw [rowLength_encode, List.getElem?_eq_getElem hi, Option.getD_some]

theorem entry_encode_of_lt {xs : List (List A)} {i j : Nat} (hi : i < xs.length)
    (hj : j < xs[i].length) (fallback : A) : entry (encode xs) i j fallback = xs[i][j] := by
  rw [entry_encode, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem?_eq_getElem hj, Option.getD_some]

end Engine.Segments

import Engine.AccessPlan
import Engine.SegmentReads

/-! Indexed views of individual segmented rows. The row view observes
the same list as the decoder, including the behavior of malformed
offsets, without materializing the row. -/

namespace Engine.IndexView
variable {X A : Type}

/-- A total observation of a view's item list uses an explicit fallback
when its index is outside the view. -/
theorem getElem?_items_getD (v : IndexView X A) (x : X) (i : Nat) (fallback : A) :
    ((v.items x)[i]?).getD fallback =
      if i < v.length x then v.get x i else fallback := by
  rw [getElem?_items]
  split <;> rfl

theorem getD_items (v : IndexView X A) (x : X) (i : Nat) (fallback : A) :
    (v.items x).getD i fallback = if i < v.length x then v.get x i else fallback := by
  rw [List.getD_eq_getElem?_getD, getElem?_items_getD]

end Engine.IndexView

namespace Engine.Segments
variable {A : Type}

/-- The clamped row length never exceeds the available payload. -/
theorem rowLength_le_payload (z : List Nat × List A) (i : Nat) :
    rowLength z i ≤ z.2.length :=
  Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)

/-- An indexed view of a row, with the representation and row index as
its fixed parameter. -/
def rowView (A : Type) [Inhabited A] : IndexView ((List Nat × List A) × Nat) A where
  length x := rowLength x.1 x.2
  get x j := entry x.1 x.2 j default

@[simp] theorem rowView_length [Inhabited A] (z : List Nat × List A) (i : Nat) :
    (rowView A).length (z, i) = rowLength z i := rfl

@[simp] theorem rowView_get [Inhabited A] (z : List Nat × List A) (i j : Nat) :
    (rowView A).get (z, i) j = entry z i j default := rfl

theorem slice_eq_items [Inhabited A] (z : List Nat × List A) (i : Nat) :
    slice z i = (rowView A).items (z, i) := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    rw [IndexView.getElem_items, rowView_get, ← slice_entry,
      List.getElem?_eq_getElem hj, Option.getD_some]

/-- Explicit rewrite laws for using a row as an indexed traversal. -/
theorem decode_row_items [Inhabited A] (z : List Nat × List A) (i : Nat) :
    ((decode z)[i]?).getD [] = (rowView A).items (z, i) := by
  rw [decode_row, slice_eq_items]

theorem decode_getD_row_items [Inhabited A] (z : List Nat × List A) (i : Nat) :
    (decode z).getD i [] = (rowView A).items (z, i) := by
  rw [decode_getD_row, slice_eq_items]

theorem rowView_getElem?_getD [Inhabited A] (z : List Nat × List A) (i j : Nat)
    (fallback : A) : (((rowView A).items (z, i))[j]?).getD fallback = entry z i j fallback := by
  rw [← slice_eq_items, slice_entry]

theorem rowView_getD [Inhabited A] (z : List Nat × List A) (i j : Nat) (fallback : A) :
    ((rowView A).items (z, i)).getD j fallback = entry z i j fallback := by
  rw [← slice_eq_items, slice_getD]

/-- The view itself defaults on every column outside the clamped row. -/
theorem rowView_get_outside [Inhabited A] (z : List Nat × List A) (i j : Nat)
    (hj : rowLength z i ≤ j) : (rowView A).get (z, i) j = default := by
  simp [entry, Nat.not_lt.mpr hj]

/-- A valid column reads a payload value regardless of the fallback. -/
theorem rowView_get_eq_entry [Inhabited A] (z : List Nat × List A) (i j : Nat)
    (fallback : A) (hj : j < rowLength z i) :
    (rowView A).get (z, i) j = entry z i j fallback := by
  have hremaining : j < z.2.length - start z i :=
    Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
  have hpos : start z i + j < z.2.length := by omega
  simp [entry, hj, List.getElem?_eq_getElem hpos]

end Engine.Segments

import Engine.Library.HeapWords

/-! The preallocated node arena is an exact active prefix of
the growing logical heap store. A new node occupies the next
unused row, and every represented old reference survives. -/

namespace Engine.Library.HeapWords

open Engine Engine.Heap

def rows (a : Arena) : List Node := a.2.take a.1

def fits (a : Arena) : Prop := a.1 ≤ a.2.length

-- Sketch: The occupied prefix has precisely the cursor's
-- length, so all legal references have the same addresses.
theorem rows_length (a : Arena) (h : fits a) : (rows a).length = a.1 := by simp [rows,fits] at *; omega

-- Sketch: Reads beyond the active prefix see the null dummy
-- exactly as the logical total lookup. Within the prefix,
-- indexing the original allocation selects the same row.
theorem read_eq (a : Arena) (h : Nat) : read a h = Engine.Heap.read (rows a) h := by
  by_cases hz : h = 0
  · simp [read,Engine.Heap.read,hz]
    rfl
  · by_cases hfit : h ≤ a.1
    · have hi : h-1 < a.1 := by omega
      simp [read,Engine.Heap.read,hz,hfit,rows,List.getElem?_take_of_lt hi,Coordinates.read]
      rfl
    · have hi : a.1 ≤ h-1 := by omega
      have hn : (a.2.take a.1).length ≤ h-1 := (List.length_take_le _ _).trans hi
      simp [read,Engine.Heap.read,hz,hfit,rows,List.getElem?_eq_none hn]
      rfl

-- Sketch: Filling precisely the next slot extends the
-- active prefix by one row. No old node changes.
theorem take_set_succ {A : Type} (xs : List A) (i : Nat) (v : A) (hi : i < xs.length) :
    (xs.set i v).take (i+1) = xs.take i++[v] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.succ_le_of_lt hi),Nat.min_eq_left hi.le]
  · intro j hj hk
    have hj' : j < i+1 := by simp at hj; omega
    by_cases hji : j < i
    · rw [List.getElem_take,List.getElem_set,List.getElem_append_left (by simpa [Nat.min_eq_left hi.le] using hji)]
      simp [Nat.ne_of_lt hji,Ne.symm (Nat.ne_of_lt hji)]
    · have he : j = i := by omega
      subst j
      rw [List.getElem_take,List.getElem_set_self,List.getElem_append_right (by simp)]
      simp [Nat.min_eq_left hi.le]

-- Sketch: The allocated handle is the previous occupied
-- length plus one, matching the old growing store exactly.
theorem allocate_eq (a : Arena) (r : Node) (ha : a.1 < a.2.length) :
    ((allocate a r).1,rows (allocate a r).2) = Engine.Heap.allocate (rows a) r.1.1 r.1.2 r.2.1 r.2.2 := by
  unfold allocate Engine.Heap.allocate
  rw [if_pos ha]
  change (a.1+1,(a.2.set a.1 r).take (a.1+1)) = ((rows a).length+1,rows a++[r])
  rw [rows_length a ha.le,take_set_succ _ _ _ ha]
  rfl

theorem allocate_count (a : Arena) (r : Node) (ha : a.1 < a.2.length) : (allocate a r).2.1 = a.1+1 := by
  simp [allocate,ha]

theorem allocate_length (a : Arena) (r : Node) : (allocate a r).2.2.length = a.2.length := by
  unfold allocate
  split <;> simp

end Engine.Library.HeapWords

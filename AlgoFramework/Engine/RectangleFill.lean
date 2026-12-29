import Engine.Rectangle

/-! Sequential writes into a rectangular table preserve its untouched
suffix and produce the row-major tabulation. -/

namespace Engine.Rectangle

variable {α : Type*}

/-- Fill the first part of a row after a fixed prefix, preserving both
the prefix and the unwritten suffix. -/
theorem fill_row (f : Nat → α) (pre xs : List α) (n : Nat) (h : n ≤ xs.length) :
    (List.range n).foldl (fun ys j => ys.set (pre.length + j) (f j)) (pre ++ xs) =
      pre ++ (List.range n).map f ++ xs.drop n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    rw [List.set_append_right _ _ (by simp), List.length_append, List.length_map,
      List.length_range, Nat.sub_self]
    rw [List.drop_eq_getElem_cons (l := xs) (i := n) (by omega)]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]
    rfl

/-- Filling each row in order computes the rectangle and leaves all entries
beyond it untouched. -/
theorem fill_eq (f : Nat → Nat → α) (xs : List α) (m n : Nat) (h : m * n ≤ xs.length) :
    (List.range m).foldl
      (fun ys i => (List.range n).foldl (fun zs j => zs.set (i * n + j) (f i j)) ys) xs =
      tabulate m n f ++ xs.drop (m * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul] at h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      tabulate_succ]
    have row := fill_row (f m) (tabulate m n f) (xs.drop (m * n)) n (by
      rw [List.length_drop]
      omega)
    rw [length_tabulate] at row
    rw [row, List.drop_drop, Nat.succ_mul]

end Engine.Rectangle


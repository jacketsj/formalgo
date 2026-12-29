import Mathlib.Algebra.Group.Nat.Defs

/-! A client can use the rows it reasons about directly. -/
namespace Applications.Grouped

def total (rows : List (List Nat)) :=
  rows.foldl (fun n row => row.foldl (· + ·) n) 0

theorem agrees (rows : List (List Nat)) : total rows = rows.flatten.sum := by
  rw [List.sum_eq_foldl_nat, List.foldl_flatten]
  rfl

end Applications.Grouped

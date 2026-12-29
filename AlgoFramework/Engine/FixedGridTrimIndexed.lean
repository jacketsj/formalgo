import Engine.FixedGridTrim
import Engine.AccessPlan
import Engine.IndexFold

/-! An indexed presentation of the fixed-grid trim. The row observation
may read shared storage. Only the observed row count and indexed entries
are used by the arithmetic and control source. -/

namespace Engine.FixedGridTrim.Indexed

open FixedGridFraction

/-- A reduction through the row index, without constructing the list. -/
def sum (S lam n : Nat) (read : Nat → Row) : Nat :=
  IndexFold.sum n (fun i => term S lam (read i))

theorem sum_eq (S lam n : Nat) (read : Nat → Row) :
    sum S lam n read = FixedGridFraction.sum S lam ((List.range n).map read) := by
  unfold sum IndexFold.sum FixedGridFraction.sum
  rw [List.foldr_map]
  have h (xs : List Nat) (a : Nat) :
      xs.foldl (fun s i => s + term S lam (read i)) a =
        a + xs.foldr (fun i s => term S lam (read i) + s) 0 := by
    induction xs generalizing a with
    | nil => simp
    | cons i rest ih => simp [ih, Nat.add_assoc]
  simpa using h (List.range n) 0

def accept (S Z n : Nat) (read : Nat → Row) (i : Nat) : Bool :=
  decide (2 * sum S i n read ≤ 5 * Z)

def choose (S Z nb n : Nat) (read : Nat → Row) : Nat :=
  GridBracket.search (accept S Z n read) (upperIndex S n Z) nb

theorem choose_eq (S Z nb n : Nat) (read : Nat → Row) :
    choose S Z nb n read = chooseIndex S Z nb ((List.range n).map read) := by
  unfold choose chooseIndex
  have ha : accept S Z n read = FixedGridTrim.accept S Z ((List.range n).map read) := by
    funext i
    simp only [accept, FixedGridTrim.accept, sum_eq]
  rw [ha, List.length_map, List.length_range]

end Engine.FixedGridTrim.Indexed

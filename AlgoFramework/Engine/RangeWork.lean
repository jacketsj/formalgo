import Engine.SegmentWork
import Engine.SegmentView

/-! Explicit normalization laws for aggregate charges over indexed
traversals. -/

namespace Engine.RangeWork

theorem add (n : Nat) (f g : Nat → Nat) :
    ((List.range n).map (fun i => f i + g i)).sum =
      ((List.range n).map f).sum + ((List.range n).map g).sum := by
  induction List.range n with
  | nil => simp
  | cons i rest ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

theorem scale (n c : Nat) (f : Nat → Nat) :
    ((List.range n).map (fun i => c * f i)).sum =
      c * ((List.range n).map f).sum := by
  induction List.range n with
  | nil => simp
  | cons i rest ih => simp [ih, Nat.mul_add]

theorem scaleRight (n c : Nat) (f : Nat → Nat) :
    ((List.range n).map (fun i => f i * c)).sum =
      ((List.range n).map f).sum * c := by
  induction List.range n with
  | nil => simp
  | cons i rest ih => simp [ih, Nat.add_mul]

theorem constant (n c : Nat) : ((List.range n).map (fun _ => c)).sum = c * n := by
  have h : ∀ xs : List Nat, (xs.map (fun _ => c)).sum = c * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons i rest ih => simp [ih, Nat.mul_succ, Nat.add_comm]
  simpa only [List.length_range] using h (List.range n)

end Engine.RangeWork

namespace Engine.Segments
variable {A S : Type}

theorem total_rowLengths_length (xs : List (List A)) :
    ((List.range xs.length).map (rowLength (encode xs))).sum = xs.flatten.length := by
  simpa only [encode_count] using total_rowLengths xs

/-- Traverse the mathematical decoded rows using their indexed row
views, without constructing the full decoded list. -/
theorem fold_decode [Inhabited A] (z : List Nat × List A) (f : S → List A → S) (s : S) :
    (decode z).foldl f s =
      (List.range z.1.length).foldl (fun t i => f t ((rowView A).items (z, i))) s := by
  simp only [decode, List.foldl_map, slice_eq_items]

/-- A list of indexed lengths accounts for the entire collection. -/
theorem sum_indexed_lengths (xs : List (List A)) :
    ((List.range xs.length).map (fun i => ((xs[i]?).getD []).length)).sum =
      xs.flatten.length := by
  rw [← total_rowLengths_length]
  have eq : (fun i => ((xs[i]?).getD []).length) = rowLength (encode xs) :=
    funext (fun i => (rowLength_encode xs i).symm)
  rw [eq]

end Engine.Segments

import Engine.SegmentReads
import Engine.WorkEstimate

/-! Charges for traversing variable-size rows add up to the number of rows
and the number of stored entries. The estimate uses the logical rows only
at valid indices of their encoded representation. -/
namespace Engine.Segments
variable {A : Type}

/-- Enumerating row lengths through the representation recovers the
original sequence of row lengths. -/
theorem rowLengths_encode (xs : List (List A)) :
    (List.range (encode xs).1.length).map (rowLength (encode xs)) = xs.map List.length := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have hlt : i < xs.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, rowLength_encode_of_lt hlt]

theorem total_rowLengths (xs : List (List A)) :
    ((List.range (encode xs).1.length).map (rowLength (encode xs))).sum = xs.flatten.length := by
  rw [rowLengths_encode, List.length_flatten]

/-- A single row can never exceed the flattened payload. -/
theorem rowLength_encode_le_flatten (xs : List (List A)) (i : Nat) :
    rowLength (encode xs) i ≤ xs.flatten.length :=
  Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)

private theorem sum_charge {B : Type} (xs : List B) (fee mass : B → Nat) (C : Nat)
    (bound : ∀ i ∈ xs, fee i ≤ C * (mass i + 1)) :
    (xs.map fee).sum ≤ C * ((xs.map mass).sum + xs.length) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hhead := bound i List.mem_cons_self
    have htail := ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc
      fee i + (xs.map fee).sum ≤ C * (mass i + 1) + C * ((xs.map mass).sum + xs.length) :=
        Nat.add_le_add hhead htail
      _ = C * (mass i + (xs.map mass).sum + (xs.length + 1)) := by
        rw [← Nat.mul_add]
        congr 1
        omega

/-- A uniform per-row charge proportional to the row's length plus one
is bounded over the whole representation by its rows and stored entries. -/
theorem sum_fees_encode (xs : List (List A)) (fee : Nat → Nat) (C : Nat)
    (bound : ∀ i, i < xs.length → fee i ≤ C * (rowLength (encode xs) i + 1)) :
    ((List.range (encode xs).1.length).map fee).sum ≤ C * (xs.length + xs.flatten.length) := by
  have h := sum_charge (List.range (encode xs).1.length) fee (rowLength (encode xs)) C
    (fun i hi => bound i (by simpa only [encode_count] using List.mem_range.mp hi))
  rw [total_rowLengths, List.length_range, encode_count,
    Nat.add_comm xs.flatten.length xs.length] at h
  simpa only [encode_count] using h

/-- A pointwise asymptotic charge on valid row indices gives a single
uniform bound for the aggregate charge. -/
theorem dominated_sum_fees (fee : (List Nat × List A) → Nat → Nat)
    (bound : Dominated
      (fun x : (Σ xs : List (List A), Fin xs.length) => fee (encode x.1) x.2.val)
      (fun x => rowLength (encode x.1) x.2.val)) :
    Dominated (fun xs => ((List.range (encode xs).1.length).map (fee (encode xs))).sum)
      (fun xs => xs.length + xs.flatten.length) := by
  obtain ⟨C, hc⟩ := bound
  refine ⟨C, fun xs => ?_⟩
  have hs := sum_fees_encode xs (fee (encode xs)) C (fun i hi => hc ⟨xs, ⟨i, hi⟩⟩)
  exact Nat.le_trans hs (Nat.mul_le_mul_left C (Nat.le_succ _))

end Engine.Segments

import Engine.Library.IndexedSortCSRRead

/-! Gather any retained projection through the sorted source indices.
The source record type needs no default element, even if its
dependent key type is empty. -/

namespace Engine.Library.IndexedSortCSR
open Engine
variable {A B : Type} [Inhabited B] {p q : Nat}

theorem project_row (r : A→Fin p) (k : A→Fin q) (f : A→B)
    (xs : List A) (i : Fin p) :
    ((orderedRows (pack r k xs))[i.val]'(by simp [orderedRows,pack,i.isLt])).map
      (Coordinates.read (xs.map f)) =
      ((xs.filter (fun a => decide (r a=i))).mergeSort (Buckets.before k)).map f := by
  cases xs with
  | nil =>
    simp [orderedRows,orderRows,fiber,pack,len]
  | cons a xs =>
    letI : Inhabited A := ⟨a⟩
    have hb : ∀ j∈(orderedRows (pack r k (a::xs)))[i.val]'(by simp [orderedRows,pack,i.isLt]),
        j<(a::xs).length := by
      intro j hj
      have hm := List.getElem_mem (l := orderedRows (pack r k (a::xs)))
        (n := i.val) (by simp [orderedRows,pack,i.isLt])
      simpa [len,pack] using orderedRows_indices _ hm hj
    rw [gather_map _ _ _ hb,materialize_row]

theorem project_row_const (r : A→Fin p) (f : A→B) (xs : List A) (i : Fin p) :
    ((orderedRows (pack r (fun _ => (0:Fin 1)) xs))[i.val]'(by simp [orderedRows,pack,i.isLt])).map
      (Coordinates.read (xs.map f)) =
      (xs.filter (fun a => decide (r a=i))).map f := by
  rw [project_row,← Buckets.collect_eq_sort]
  simp [Buckets.fiber,List.finRange_succ]

end Engine.Library.IndexedSortCSR

import Engine.Library.IndexedSortCSRExact
import Engine.Library.StableFibers

/-! Materializing a sorted index row gives the stable sorted fiber of
the original represented records. A constant secondary key preserves
the original row's occurrence order. -/

namespace Engine.Library.IndexedSortCSR
open Engine Engine.Library

variable {A : Type} [Inhabited A] {p q : Nat}

def pack (r : A→Fin p) (k : A→Fin q) (xs : List A) : Input :=
  (p,q,xs.map (fun a => ((r a).val,(k a).val)))

theorem pack_valid (r : A→Fin p) (k : A→Fin q) (xs : List A) (hq : 0<q) :
    Valid (pack r k xs) := by
  refine ⟨hq,?_⟩
  intro v hv
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
  exact ⟨(r a).isLt,(k a).isLt⟩

private theorem fiber_materialize (r : A→Fin p) (k : A→Fin q) (xs : List A)
    (i : Fin p) (j : Fin q) :
    (fiber (pack r k xs) i.val j.val).map (Coordinates.read xs) =
      Buckets.fiber k (xs.filter (fun a => decide (r a=i))) j := by
  unfold fiber len pack Buckets.fiber
  simp only [List.length_map]
  have he : (List.range xs.length).filter
      (fun l => decide (Coordinates.read (xs.map (fun a => ((r a).val,(k a).val))) l=(i.val,j.val))) =
    (List.range xs.length).filter (fun l =>
      decide (r (Coordinates.read xs l)=i) && decide (k (Coordinates.read xs l)=j)) := by
    apply List.filter_congr
    intro l hl
    have hl' := List.mem_range.mp hl
    simp [Coordinates.read,hl',Fin.val_inj]
  rw [he]
  change ((List.range xs.length).filter
    ((fun a => decide (r a=i) && decide (k a=j)) ∘ Coordinates.read xs)).map (Coordinates.read xs) = _
  rw [← List.filter_map,FlatRuns.read_range,List.filter_filter]
  simp only [Bool.and_comm]

/-- The indexed output row, once read through the shared record
table, has exactly the source stable secondary ordering. -/
theorem materialize_row (r : A→Fin p) (k : A→Fin q) (xs : List A) (i : Fin p) :
    ((orderedRows (pack r k xs))[i.val]'(by simp [orderedRows,pack,i.isLt])).map
      (Coordinates.read xs) =
      (xs.filter (fun a => decide (r a=i))).mergeSort (Buckets.before k) := by
  unfold orderedRows
  rw [List.getElem_ofFn]
  change ((orderRows (pack r k xs) i.val).flatten).map (Coordinates.read xs) = _
  unfold orderRows
  rw [List.map_flatten,List.map_ofFn]
  change (List.ofFn (fun j : Fin q => (fiber (pack r k xs) i.val j.val).map
    (Coordinates.read xs))).flatten = _
  have hf : (fun j : Fin q => (fiber (pack r k xs) i.val j.val).map (Coordinates.read xs)) =
      fun j => Buckets.fiber k (xs.filter (fun a => decide (r a=i))) j :=
    funext (fiber_materialize r k xs i)
  rw [hf,List.ofFn_eq_map]
  exact Buckets.collect_eq_sort k _

theorem materialize_row_const (r : A→Fin p) (xs : List A) (i : Fin p) :
    ((orderedRows (pack r (fun _ => (0:Fin 1)) xs))[i.val]'(by simp [orderedRows,pack,i.isLt])).map
      (Coordinates.read xs) =
      xs.filter (fun a => decide (r a=i)) := by
  rw [materialize_row,← Buckets.collect_eq_sort]
  simp [Buckets.fiber,List.finRange_succ]

end Engine.Library.IndexedSortCSR

import Engine.Library.IndexedSortCSRMaterialize

/-! Every index in the stable sparse order is a genuine source
position. Gather through a represented mapped table without consulting
any default value, including when every row is empty. -/

namespace Engine.Library.IndexedSortCSR
open Engine

theorem orderedRows_indices (x : Input) {r : List Nat} (hr : r∈orderedRows x)
    {i : Nat} (hi : i∈r) : i<len x := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨s,hs,hi⟩ := List.mem_flatten.mp hi
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hs
  exact List.mem_range.mp (List.mem_filter.mp hi).1

theorem gather_map {A B : Type} [Inhabited A] [Inhabited B]
    (xs : List A) (f : A→B) (is : List Nat)
    (h : ∀ i∈is,i<xs.length) :
    is.map (Coordinates.read (xs.map f))=(is.map (Coordinates.read xs)).map f := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hl := h i hi
  simp [Coordinates.read,hl]

end Engine.Library.IndexedSortCSR

import Engine.Library.StableFibers

/-!
# Simultaneous stable counting sort on sparse rows

Scatter every payload by its key with a row tag. Visit those buckets
in key order and scatter back by the tag. Both passes are stable.
The two head arrays have lengths m and n, and each pass inserts one
record per payload, even when rows contain arbitrarily many ties.
-/

namespace Engine.Buckets

variable {n m : ℕ} {α : Type} (key : α → Fin m)

/-- First scatter input, in row order. -/
def tagged (r : Fin n → List α) : List (Fin m × Fin n × α) :=
  (List.finRange n).flatMap fun i => (r i).map fun a => (key a, i, a)

/-- One bucket per key. -/
def byKey (r : Fin n → List α) : Vector (List (Fin n × α)) m :=
  build (tagged key r)

/-- Restore original row indices in increasing key order. -/
def sortRows (r : Fin n → List α) : Vector (List α) n :=
  let t := byKey key r
  build ((List.finRange m).flatMap (row t))

private def pick {β : Type} (i : Fin n) (x : Fin n × β) : Option β :=
  if x.1 = i then some x.2 else none

private theorem lookup {β : Type} (l : List (Fin n × β)) (i : Fin n) :
    row (build l) i = l.filterMap (pick i) := by
  simpa [pick] using row_build_map l id i

private theorem select_tags (xs : List α) (i j : Fin n) (k : Fin m) :
    (((xs.map fun a => (key a, j, a)).filterMap (pick k)).filterMap (pick i)) =
      if j = i then fiber key xs k else [] := by
  induction xs with
  | nil => simp [fiber]
  | cons x xs ih =>
    by_cases h : key x = k <;> by_cases e : j = i <;>
      simpa [pick, h, e, fiber] using ih

private theorem unique_tag (r : Fin n → List α) (i : Fin n) :
    (List.finRange n).flatMap (fun j => if j = i then r j else []) = r i := by
  obtain ⟨u, v, he⟩ := List.append_of_mem (List.mem_finRange i)
  have hn := List.nodup_finRange n
  rw [he, List.nodup_append, List.nodup_cons] at hn
  have hz (l : List (Fin n)) (h : i ∉ l) :
      l.flatMap (fun j => if j = i then r j else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj
    exact if_neg (show j ≠ i from fun e => h (e ▸ hj))
  have hu : i ∉ u := fun hi => hn.2.2 i hi i (by simp) rfl
  rw [he, List.flatMap_append, List.flatMap_cons, hz u hu, hz v hn.2.1.1]
  simp

-- Sketch: Filter both scatters by their output key. The first one
-- selects a key fiber and the second one isolates its original row.
theorem sortRows_eq (r : Fin n → List α) (i : Fin n) :
    row (sortRows key r) i = (r i).mergeSort (before key) := by
  rw [sortRows, lookup, List.filterMap_flatMap, ← collect_eq_sort]
  apply List.flatMap_congr
  intro k _
  simp only [byKey, lookup, tagged, List.filterMap_flatMap, select_tags]
  exact unique_tag (fun j => fiber key (r j) k) i

-- Sketch: There is exactly one tag for every element.
theorem size_byKey (r : Fin n → List α) :
    size (byKey key r) = ∑ i, (r i).length := by
  rw [byKey, size_build, tagged, List.length_flatMap, sum_finRange]
  simp

-- Sketch: Every key-bucket occurrence is scattered exactly once.
theorem size_sortRows (r : Fin n → List α) :
    size (sortRows key r) = ∑ i, (r i).length := by
  simp only [sortRows, size_build, List.length_flatMap, sum_finRange]
  exact size_byKey key r

end Engine.Buckets

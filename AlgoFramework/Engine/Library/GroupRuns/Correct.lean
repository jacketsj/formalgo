import Engine.Library.GroupRuns.Rows
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise

/-!
# A sparse table of nonempty buckets

Each encountered key occurs once. Expansion is a permutation of the
input, so the representation also preserves multiplicities and total
size in the presence of repeated records.
-/

namespace Engine.Library.GroupRuns

variable {u : Nat} {α : Type}

def group (xs : List (Fin u × α)) := runs (sorted xs)

-- Sketch: Remove grouping and then remove sorting.
theorem expand_perm (xs : List (Fin u × α)) :
    ((group xs).flatMap expand).Perm xs := by
  rw [group, expand_runs]
  exact sorted_perm xs

-- Sketch: Apply the strict run invariant to the sorted stream.
theorem strict (xs : List (Fin u × α)) :
    (group xs).Pairwise (fun a b => a.1 < b.1) :=
  runs_strict (sorted_mono xs)

-- Sketch: Project the strict key order into a duplicate-free key list.
theorem keys (xs : List (Fin u × α)) : ((group xs).map Prod.fst).Nodup :=
  List.pairwise_map.mpr ((strict xs).imp fun h => ne_of_lt h)

-- Sketch: If two positions differ, their keys are strictly ordered.
theorem unique {xs : List (Fin u × α)} {r s} (hr : r ∈ group xs) (hs : s ∈ group xs)
    (he : r.1 = s.1) : r = s := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hr
  obtain ⟨j, rfl⟩ := List.get_of_mem hs
  have ho := List.pairwise_iff_get.1 (strict xs)
  rcases lt_trichotomy i j with h | h | h
  · exact (ne_of_lt (ho i j h) he).elim
  · rw [h]
  · exact (ne_of_lt (ho j i h) he.symm).elim

-- Sketch: Invert membership in the flattened list of records.
theorem mem_iff {xs : List (Fin u × α)} {i : Fin u} {v : α} :
    (i, v) ∈ xs ↔ ∃ r ∈ group xs, r.1 = i ∧ v ∈ r.2 := by
  rw [← (expand_perm xs).mem_iff]
  simp [expand]

-- Sketch: Uniqueness identifies the row witnessing membership.
theorem row_iff {xs : List (Fin u × α)} {r} (hr : r ∈ group xs) (v : α) :
    v ∈ r.2 ↔ (r.1, v) ∈ xs := by
  rw [mem_iff]
  refine ⟨fun h => ⟨_, hr, rfl, h⟩, ?_⟩
  rintro ⟨s, hs, he, hv⟩
  rwa [← unique hs hr he]

-- Sketch: A repeated value inside a row would repeat a record.
theorem nodup {xs : List (Fin u × α)} (h : xs.Nodup) {r} (hr : r ∈ group xs) :
    r.2.Nodup := by
  have he := (expand_perm xs).nodup_iff.mpr h
  exact List.Nodup.of_map (fun a => (r.1, a)) ((List.nodup_flatMap.mp he).1 r hr)

-- Sketch: Take lengths of the expansion.
theorem total (xs : List (Fin u × α)) :
    ((group xs).map (fun r => r.2.length)).sum = xs.length := by
  simpa [List.length_flatMap, expand] using (expand_perm xs).length_eq

end Engine.Library.GroupRuns

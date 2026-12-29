import Engine.Library.Buckets
import Mathlib.Data.List.Sort

/-!
# Stable order from finite-key fibers

The standard comparison sort can be specified by enumerating the keys
and taking each fiber in input order. Values with equal keys need no
comparison or equality test on the payload.
-/

namespace Engine.Buckets

variable {n : ℕ} {α : Type} (key : α → Fin n)

def before (a b : α) := decide (key a ≤ key b)

private theorem trans_before (a b c : α) (ha : before key a b) (hb : before key b c) :
    before key a c :=
  decide_eq_true (le_trans (of_decide_eq_true ha) (of_decide_eq_true hb))

private theorem total_before (a b : α) : (before key a b || before key b a) = true := by
  simp only [before, Bool.or_eq_true, decide_eq_true_eq]
  exact le_total _ _

/-- A single key in original order, used only for the specification. -/
def fiber (xs : List α) (i : Fin n) := xs.filter fun x => key x = i

-- Sketch: A fiber is already sorted. Stability keeps it as a sublist,
-- and the permutation theorem excludes any additional occurrences.
theorem fiber_sort (xs : List α) (i : Fin n) :
    fiber key (xs.mergeSort (before key)) i = fiber key xs i := by
  let keep := fun x => decide (key x = i)
  have hp : (xs.filter keep).Pairwise (fun x y => before key x y = true) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rw [List.filter_cons]
      split
      · next h =>
        refine .cons (fun y hy => ?_) ih
        have he : key x = i := of_decide_eq_true h
        have hf : key y = i := of_decide_eq_true (List.mem_filter.mp hy).2
        simp [before, he, hf]
      · exact ih
  have hs := List.sublist_mergeSort (trans_before key) (total_before key)
    hp List.filter_sublist
  have ht := hs.filter keep
  rw [List.filter_filter, show (fun x => keep x && keep x) = keep from by funext x; simp] at ht
  exact (ht.eq_of_length ((List.mergeSort_perm xs _).filter keep).length_eq.symm).symm

-- Sketch: Split the ordered key list at the first element's key.
-- Every earlier bucket is empty and every later one ignores this element.
theorem collect_sorted {xs : List α} (hs : xs.Pairwise (fun x y => before key x y = true)) :
    (List.finRange n).flatMap (fiber key xs) = xs := by
  induction xs with
  | nil => simp [fiber]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hs
    obtain ⟨u, v, he⟩ := List.append_of_mem (List.mem_finRange (key x))
    have hk := (List.sortedLT_finRange n).pairwise
    rw [he, List.pairwise_append, List.pairwise_cons] at hk
    have low (i) (hi : i ∈ u) : i < key x := hk.2.2 i hi _ (by simp)
    have hz : u.flatMap (fiber key xs) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro i hi
      apply List.filter_eq_nil_iff.mpr
      intro a ha h
      have ha' : key x ≤ key a := of_decide_eq_true (hx a ha)
      exact (not_lt_of_ge ha') ((of_decide_eq_true h : key a = i).symm ▸ low i hi)
    have skip (i) (hi : i ≠ key x) : fiber key (x :: xs) i = fiber key xs i := by
      simp [fiber, Ne.symm hi]
    have hu : u.flatMap (fiber key (x :: xs)) = u.flatMap (fiber key xs) :=
      List.flatMap_congr fun i hi => skip i (low i hi).ne
    have hv : v.flatMap (fiber key (x :: xs)) = v.flatMap (fiber key xs) :=
      List.flatMap_congr fun i hi => skip i (hk.2.1.1 i hi).ne'
    specialize ih ht
    rw [he, List.flatMap_append, List.flatMap_cons, hz, List.nil_append] at ih
    rw [he, List.flatMap_append, List.flatMap_cons, hu, hz, List.nil_append, hv]
    simpa [fiber] using congrArg (List.cons x) ih

-- Sketch: Apply the decomposition to the sorted list and then use
-- stability separately at each key.
theorem collect_eq_sort (xs : List α) :
    (List.finRange n).flatMap (fiber key xs) = xs.mergeSort (before key) := by
  have h := collect_sorted key (List.pairwise_mergeSort (trans_before key) (total_before key) xs)
  exact (List.flatMap_congr fun i _ => (fiber_sort key xs i).symm).trans h

end Engine.Buckets

import Engine.Library.MergeSort.Correct
import Engine.Library.MergeSort.Work
import Engine.Library.GroupRuns.Rows

/-!
# Pure comparison grouping for hierarchy labels

The public label keys are integer records. Sort them by the charged
list merge plan with a pure comparator, then group adjacent equal
keys by the existing cons-only run fold. This does not index a list
by its vertex position or allocate a table on the key universe.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library GroupRuns

variable {u : ℕ} {A : Type}

/-- A pure finite-key comparison. The empty request type makes the
sort a deterministic structural computation. -/
def keyCompare (a b : Fin u × A) : Method (fun _ : Empty => Unit) Bool :=
  pure (decide (a.1 ≤ b.1))

/-- The deterministic charged merge-sort on the actual key records. -/
def orderPlan (xs : List (Fin u × A)) : Charged (List (Fin u × A)) :=
  let out := (Method.sortPlanM keyCompare xs).interpret (M := Id) (fun _ => ())
  -- Charge the comparisons separately from the recorded list traversals.
  ⟨out.value, out.cost + xs.length * Nat.clog 2 xs.length⟩

-- Sketch: The interpreted comparator is the ordinary total ordering
-- on keys. The merge-sort theorem gives ordering and permutation.
theorem orderPlan_spec (xs : List (Fin u × A)) :
    (orderPlan xs).value.Perm xs ∧
      (orderPlan xs).value.Pairwise (fun a b => a.1 ≤ b.1) := by
  have h := Method.sortM_interpret_sorted (R := fun _ : Empty => Unit)
    keyCompare (fun _ => ()) (fun a b : Fin u × A => decide (a.1 ≤ b.1))
    (fun _ _ => rfl) (by intro a b c; simp; exact le_trans)
    (by intro a b; simp; exact le_total _ _) xs
  simpa only [Method.sortM, Method.interpretId_bind, Method.interpretId_pure, orderPlan,
    decide_eq_true_eq] using h

-- Sketch: The merge plan's own traversal meter and the comparison
-- allowance both grow linearly per sorting depth.
theorem orderPlan_cost (xs : List (Fin u × A)) :
    (orderPlan xs).cost ≤ Method.sortLocalBudget xs.length + xs.length * Nat.clog 2 xs.length := by
  have h := (Method.sortPlanM_work keyCompare xs).interpretId (fun _ => ())
  exact Nat.add_le_add_right h _

/-- The grouping uses the same sorted record list and a cons-only
run fold. Each record pays one key comparison and one row insertion. -/
def groupPlan (xs : List (Fin u × A)) : Charged (List (Fin u × List A)) :=
  (orderPlan xs).thenDo fun ys => Charged.pay (4 * ys.length + 1) (runs ys)

-- Sketch: Expand consecutive runs to recover the sorted permutation.
theorem groupPlan_perm (xs : List (Fin u × A)) :
    ((groupPlan xs).value.flatMap expand).Perm xs := by
  simp only [groupPlan, Charged.thenDo_value, Charged.pay_value, expand_runs]
  exact (orderPlan_spec xs).1

-- Sketch: Sorted keys make each run strictly precede the next key.
theorem groupPlan_strict (xs : List (Fin u × A)) :
    (groupPlan xs).value.Pairwise (fun a b => a.1 < b.1) :=
  runs_strict (orderPlan_spec xs).2

-- Sketch: The push operation always emits a nonempty run.
theorem groupPlan_nonempty (xs : List (Fin u × A)) :
    ∀ r ∈ (groupPlan xs).value, r.2 ≠ [] :=
  runs_nonempty _

-- Sketch: Each run's members are precisely the matching records.
-- Strict ordering makes the row of an encountered key unique.
theorem groupPlan_row {xs : List (Fin u × A)} {r : Fin u × List A}
    (hr : r ∈ (groupPlan xs).value) (v : A) :
    v ∈ r.2 ↔ (r.1, v) ∈ xs := by
  rw [← (groupPlan_perm xs).mem_iff]
  constructor
  · intro hv
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
  · intro hv
    obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp hv
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
    have he : s.1 = r.1 := congrArg (fun p : Fin u × A => p.1) heq
    have hv' : a = v := congrArg (fun p : Fin u × A => p.2) heq
    have hu : s = r := by
      obtain ⟨i, hi⟩ := List.get_of_mem hs
      obtain ⟨j, hj⟩ := List.get_of_mem hr
      have ho := List.pairwise_iff_get.mp (groupPlan_strict xs)
      rcases lt_trichotomy i j with h | h | h
      · have hh := ho i j h
        rw [hi, hj, he] at hh
        exact (lt_irrefl _ hh).elim
      · rw [← hi, ← hj, h]
      · have hh := ho j i h
        rw [hi, hj, he] at hh
        exact (lt_irrefl _ hh).elim
    rwa [hu, hv'] at ha

-- Sketch: A repeated vertex in a run would repeat its key record.
theorem groupPlan_nodup {xs : List (Fin u × A)} (h : xs.Nodup)
    {r : Fin u × List A} (hr : r ∈ (groupPlan xs).value) : r.2.Nodup := by
  have he := (groupPlan_perm xs).nodup_iff.mpr h
  exact List.Nodup.of_map (fun a => (r.1, a)) ((List.nodup_flatMap.mp he).1 r hr)

-- Sketch: Expansion uses each member once and has the input length.
theorem groupPlan_total (xs : List (Fin u × A)) :
    (((groupPlan xs).value.map fun r => r.2.length).sum) = xs.length := by
  simpa [List.length_flatMap, expand] using (groupPlan_perm xs).length_eq

-- Sketch: The order preserves the input length. Pay the linear
-- run-fold charge on that same number of records.
theorem groupPlan_cost (xs : List (Fin u × A)) :
    (groupPlan xs).cost ≤ Method.sortLocalBudget xs.length +
      xs.length * Nat.clog 2 xs.length + 4 * xs.length + 1 := by
  simp only [groupPlan, Charged.thenDo_cost, Charged.pay_cost, (orderPlan_spec xs).1.length_eq]
  have h := orderPlan_cost xs
  omega

end BlockFlow.Impl.Hierarchy

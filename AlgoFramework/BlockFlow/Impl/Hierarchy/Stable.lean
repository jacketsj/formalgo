import BlockFlow.Impl.Hierarchy.Layer
import Engine.Library.MergeSort.Refine

/-! # Stable order of the source hierarchy rows

The source compares keys alone. The merge implementation always
takes equal keys from the earlier half, so expanding the runs also
orders the members of each run by vertex number.
-/

namespace BlockFlow.Impl.Hierarchy.Stable

open Engine Engine.Library GroupRuns

variable {n : ℕ} (f : Fin n → ℕ)

abbrev groups := (keyedGroups f).value
abbrev Index := Fin (groups f).length
def label (i : Index f) := ((groups f).get i).1.val
def members (i : Index f) := ((groups f).get i).2
def rank (v : Fin n) := (Method.readVector (layerPlan f).value.ranks v).val

-- Sketch: Refine each comparison with the input order on ties.
theorem sorted :
    ((groups f).flatMap expand).Pairwise
      (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) := by
  let cmp := fun a b : Fin (keyBound f) × Fin n =>
    decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))
  have h := Method.sortM_interpret_refined (R := fun _ : Empty => Unit)
    keyCompare (fun _ => ()) (fun a b => a.2 < b.2) cmp
    (by intro a b hab; change decide (a.1 ≤ b.1) = _; unfold cmp
        exact decide_eq_decide.mpr (by omega))
    (by simp only [cmp, decide_eq_true_eq]; intros; omega)
    (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; intros; omega)
    (keyRecords f) (by rw [keyRecords, List.pairwise_map]; exact List.pairwise_lt_finRange n)
  simpa only [groups, keyedGroups, groupPlan, Charged.thenDo_value, Charged.pay_value,
    expand_runs, Method.sortM, Method.interpretId_bind, Method.interpretId_pure, orderPlan,
    cmp, decide_eq_true_eq] using h.2

-- Sketch: Project the order on one expanded run.
theorem members_sorted (i : Index f) :
    (members f i).Pairwise (· ≤ ·) := by
  have h := (List.pairwise_flatMap.mp (sorted f)).1 _ (List.get_mem (groups f) i)
  simpa only [expand, List.pairwise_map, lt_self_iff_false, false_or, true_and,
    members] using h

theorem strict : StrictMono (label f) := by
  intro i j h
  exact List.pairwise_iff_get.mp (groupPlan_strict (keyRecords f)) i j h

theorem mem (i : Index f) (v : Fin n) :
    v ∈ members f i ↔ label f i = f v :=
  (groupPlan_row (xs := keyRecords f) (List.get_mem (groups f) i) v).trans
    (mem_keyRecords f _ v)

-- Sketch: An encountered key has a nonempty run. Conversely
-- every vertex belongs to one of the expanded rows.
theorem covers (a : ℕ) : (∃ v, f v = a) ↔ ∃ i, label f i = a := by
  constructor
  · rintro ⟨v,rfl⟩
    have h := (groupPlan_perm (keyRecords f)).mem_iff.mpr
      ((mem_keyRecords f ⟨f v,key_lt f v⟩ v).mpr rfl)
    obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨i,rfl⟩ := List.get_of_mem hs
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hm
    exact ⟨i,congrArg (fun p : Fin (keyBound f) × Fin n => p.1.val) he⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _
      (groupPlan_nonempty (keyRecords f) _ (List.get_mem (groups f) i))
    exact ⟨v,((mem f i v).mp hv).symm⟩

-- Sketch: The position of a run in the list is exactly the
-- row number used in the transpose that defines source ranks.
theorem rank_eq (i : Index f) (v : Fin n) (hv : v ∈ members f i) :
    rank f v = i.val := by
  let p := (groupedPartitionPlan f).value
  have hp : p.rows = (groups f).map Prod.snd := rfl
  let j : Fin p.rows.length := ⟨i.val,by rw [hp, List.length_map]; exact i.isLt⟩
  have hx : v ∈ Buckets.row p.table j := by
    rw [p.row]
    change v ∈ (List.map Prod.snd (groups f))[i.val]'(by simp)
    rw [List.getElem_map]
    exact hv
  exact congrArg Fin.val (p.rank_eq v j hx)

theorem rank_label (v : Fin n) : ∃ i, label f i = f v ∧ rank f v = i.val := by
  obtain ⟨i,hi⟩ := (covers f (f v)).mp ⟨v,rfl⟩
  exact ⟨i,hi,rank_eq f i v ((mem f i v).mpr hi)⟩

theorem mem_rank (i : Index f) (v : Fin n) :
    v ∈ members f i ↔ rank f v = i.val := by
  refine ⟨rank_eq f i v,fun hv => ?_⟩
  obtain ⟨j,hj,h⟩ := rank_label f v
  obtain rfl : j = i := Fin.ext (h.symm.trans hv)
  exact (mem f _ _).mpr hj

end BlockFlow.Impl.Hierarchy.Stable

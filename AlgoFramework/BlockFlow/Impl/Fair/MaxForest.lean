import BlockFlow.Spec.SortM
import Engine.Library.MergeSort.Work
import Engine.Library.MergeSort.Enumeration
import BlockFlow.Gen.ForestSelect.ScanCorrect
import BlockFlow.Gen.ForestRoute.Discovery.Forest

/-!
# L8: an executable opaque-capacity maximum spanning forest

Sort the stored edge indices through exact scalar comparisons,
run the already verified charged Kruskal scan, then discover
parent arcs and a postorder through its selected mask. The
only capacity-dependent operation is the comparison. The
forest and route structure are reusable over all correction
calls even when the capacities are not integral or dyadic.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRoute.Discovery
open BlockFlow.Gen.ForestRouting BlockFlow.Gen.ForestSelect

variable {n m : ℕ}

/-- Maximum forest construction on represented endpoints with
opaque ordered capacities. Retain its charged integer/storage
work and represented postorder in the result. -/
def maxForestM {V : Type} (x : Euler.Input n m) (c : Fin m → V) :
    Method (OpRet V) (Charged (Postorder n m)) := do
  let enumeration := Method.finRangePlan m
  let sorted ← Method.sortPlanM (fun e f => Method.ask (R := OpRet V) (.le (c f) (c e)))
    enumeration.value
  let selected := selectPlan x sorted.value
  let post := representPlan selected.value
  pure (enumeration.thenDo fun _ => sorted.thenDo fun _ => selected.thenDo fun _ => post)

/-- The only scalar requests are those of the descending sort. -/
-- Sketch: One comparison per merge decision; the following
-- Kruskal and postorder plans use integer/indexed operations.
theorem maxForestM_within {V : Type} (x : Euler.Input n m) (c : Fin m → V) (hCost : ℕ) :
    (maxForestM x c).Within (opFee hCost) (m * Nat.clog 2 m) := by
  have h := Method.sortPlanM_within
    (fun e f => Method.ask (R := OpRet V) (.le (c f) (c e))) (opFee hCost) 1
    (fun _ _ => Method.within_ask _ _) (Method.finRangePlan m).value
  simp only [Method.finRangePlan_value, List.length_finRange, Nat.one_mul] at h
  simp only [maxForestM, Method.finRangePlan_value]
  exact h.bind (m := 0) (fun _ => Method.within_pure _ _)

/-- Every discovered postorder has exactly n entries,
independently of the supplied mask. -/
-- Sketch: The completed DFS visits every vertex exactly once.
theorem representPlan_vertices_length (x : Euler.Input n m) :
    (representPlan x).value.vertices.length = n := by
  let s := Discovery.run x (ticks n m)
  have h := run_valid x (ticks n m)
  obtain ⟨hr, hs⟩ := h.finished_of_more_false (run_finished x)
  rw [representPlan_value]
  change s.doneRev.reverse.length = n
  rw [List.length_reverse]
  exact h.done_length hr hs

/-- Every path, including arbitrary comparator replies, produces
a postorder with exactly the vertex count in its stored list. -/
-- Sketch: The sorting result only affects the selected mask.
theorem maxForestM_length {V : Type} (x : Euler.Input n m) (c : Fin m → V) :
    (maxForestM x c).Ensures (fun z => z.value.vertices.length = n) := by
  simp only [maxForestM, Method.ensures_bind, Method.ensures_pure, Charged.thenDo_value]
  exact Method.any_reply _ _ (fun _ => representPlan_vertices_length _)

/-- Charged work of forest construction: index enumeration,
sorting, logarithmic union-find scan and final linear DFS. -/
def maxForestBudget (n m : ℕ) : ℕ :=
  3 * m + 1 + Method.sortLocalBudget m + scanBudget n m m + Discovery.workBudget n m

/-- Every path of the opaque forest constructor pays its
charged storage/traversal allowance. -/
-- Sketch: Sorting preserves list length on every reply path.
-- Bound the subsequent Kruskal scan by exactly m entries.
theorem maxForestM_work {V : Type} (x : Euler.Input n m) (c : Fin m → V) :
    (maxForestM x c).Ensures (fun z => z.cost ≤ maxForestBudget n m) := by
  let cmp := fun e f => Method.ask (R := OpRet V) (.le (c f) (c e))
  have hw := Method.sortPlanM_work cmp (Method.finRangePlan m).value
  have hp := Method.sortPlanM_perm cmp (Method.finRangePlan m).value
  simp only [maxForestM, Method.ensures_bind, Method.ensures_pure]
  refine (Method.ensures_both hw hp).weaken ?_
  intro sorted h
  have hlen : sorted.value.length = m := by
    have hh := h.2.length_eq
    simpa using hh
  have hs := selectPlan_cost x sorted.value
  rw [hlen] at hs
  have hc := h.1
  simp only [Method.finRangePlan_value, List.length_finRange] at hc
  simp only [Charged.thenDo_cost, Method.finRangePlan_cost, representPlan_cost, maxForestBudget]
  omega

/-- Exact comparisons yield a maximum spanning forest and
the actual postorder represents exactly its selected edges. -/
-- Sketch: Interpret sorting as the descending total order,
-- apply the ordered Kruskal theorem, then the represented
-- DFS theorem on that forest mask.
theorem maxForestM_correct (x : Euler.Input n m) (c : Fin m → ℝ) :
    let p := (evalExact (maxForestM x c)).value
    ∃ F, p.Rep x F ∧ MaxSpanningForest (storedGraph x) c F := by
  let cmp := fun e f => Method.ask (R := OpRet ℝ) (.le (c f) (c e))
  let es := (evalExact (Method.sortPlanM cmp (Method.finRangePlan m).value)).value
  have he : evalExact (sortDownM c (List.finRange m)) = es := by
    simp only [sortDownM, Method.sortM, evalExact_bind, evalExact_pure, es, cmp,
      Method.finRangePlan_value]
  have hs := sortDownM_eval c (List.finRange m)
  change (evalExact (sortDownM c (List.finRange m))).Perm (List.finRange m) ∧ _ at hs
  rw [he] at hs
  have hsorted : SortedEdges c es := ⟨hs.1, hs.2⟩
  let selected := (selectPlan x es).value
  let F := enabledSet selected
  have hf : MaxSpanningForest (storedGraph x) c F := selectPlan_correct x c es hsorted
  have hforest : IsForest (storedGraph selected) F := by
    rw [selectPlan_graph]
    exact hf.1
  have hp := representPlan_correct selected hforest
  have hpx : (representPlan selected).value.Rep x F :=
    ⟨hp.nodup, hp.cover, hp.child, hp.nonloop, hp.order, hp.unique, hp.selected⟩
  simp only [maxForestM, evalExact_bind, evalExact_pure, Charged.thenDo_value]
  exact ⟨F, hpx, hf⟩

end BlockFlow.Impl.Fair

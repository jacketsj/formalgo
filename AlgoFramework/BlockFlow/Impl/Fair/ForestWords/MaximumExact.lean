import BlockFlow.Impl.Fair.ForestWords.Maximum
import BlockFlow.Impl.Fair.ForestWords.KruskalExact
import BlockFlow.Impl.Fair.MaxForest
import BlockFlow.Impl.RationalOrder
import BlockFlow.Gen.RatWidthOps

/-! The stable physical maximum-forest sort makes the same decisions
as the opaque descending rational comparison sort, including ties.
The exact ordered scan and existing physical DFS then return the
actual parent and postorder arrays of maxForestM. -/
namespace BlockFlow.Impl.Fair.ForestWords.Maximum
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Gen.ForestRoute.Discovery
open BlockFlow.Gen.ForestSelect
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m : Nat} (x : Euler.Input n m) (c : Fin m → ℚ)

def sourceInput (W : Nat) : Input :=
  (ArcRowsWords.sourceInput x,List.ofFn (fun e => encode (c e)),2^W)

theorem sortInput_source (W : Nat) :
    sortInput (sourceInput x c W)=RationalOrder.input (fun e => -c e) W := by
  simp [sortInput,sourceInput,RationalOrder.input,List.map_ofFn,Function.comp_def,negateWord_encode]

private theorem sort_source {W : Nat} (h : ∀ e, RatWidth W (c e)) :
    ∃ z, evalRat (Method.sortPlanM (fun e f => Method.ask (R := OpRet ℚ) (.le (c f) (c e)))
      (List.finRange m))=some z ∧
      (ordered (sourceInput x c W)).2=z.value.map Fin.val := by
  let cmp := fun e f => Method.ask (R := OpRet ℝ) (.le (c f : ℝ) (c e : ℝ))
  obtain ⟨z,hz,he⟩ := sortPlanM_rat _ cmp (fun e f => ratLink_le
    (show ScalarRep (c f) (c f : ℝ) from rfl)
    (show ScalarRep (c e) (c e : ℝ) from rfl)) (List.finRange m)
  refine ⟨z,hz,?_⟩
  unfold ordered
  rw [sortInput_source]
  let p := fun e => -c e
  have hr := Radix.order_eq_sort Rank.Sort.len Rank.Sort.bound Rank.Sort.value
    (RationalOrder.table p W) (RationalOrder.table_length p W) ?_ cmp evalOp ?_
  · rw [← evalExact_interpretId] at hr
    change Rank.Sort.output (RationalOrder.input p W) =
      (evalExact (Method.sortM cmp (List.finRange m))).map Fin.val at hr
    rw [hr]
    have hh : evalExact (Method.sortM cmp (List.finRange m))=z.value := by
      rw [he]
      simp only [Method.sortM,evalExact_bind,evalExact_pure]
    rw [hh]
  · intro i hi
    rw [RationalOrder.table_length p W] at hi
    rw [RationalOrder.table_key p W ⟨i,hi⟩]
    exact Rank.key_le _ _
  · intro i j
    rw [RationalOrder.table_key p W i,RationalOrder.table_key p W j]
    change decide ((c j : ℝ) ≤ (c i : ℝ)) = _
    apply decide_eq_decide.mpr
    rw [Rank.key_order (width_fits (RatWidth.neg (h i))) (width_fits (RatWidth.neg (h j)))
      (encode_den_pos _) (encode_den_pos _),le_encode,decide_eq_true_eq]
    rw [neg_le_neg_iff]
    exact_mod_cast Iff.rfl

/-- Exact original maximum forest, including the selected parent's
orientation and the original deterministic completion order. -/
theorem output_source {W : Nat} (h : ∀ e, RatWidth W (c e)) :
    ∃ z, evalRat (maxForestM x c)=some z ∧
      output (sourceInput x c W)=(ArcRowsWords.sourceInput x,Words.postorderWords z.value) := by
  obtain ⟨s,hs,ho⟩ := sort_source x c h
  let z := (Method.finRangePlan m).thenDo fun _ => s.thenDo fun es =>
    (selectPlan x es).thenDo fun y => representPlan y
  refine ⟨z,?_,?_⟩
  · simp only [maxForestM,Method.finRangePlan_value,evalRat_bind,hs,Option.bind_some,evalRat_pure]
    rfl
  · unfold output selected
    have hordered : ordered (sourceInput x c W)=ForestWords.scanInput x s.value := by
      unfold ForestWords.scanInput
      exact Prod.ext rfl ho
    rw [hordered,ForestWords.kruskal_source,BlockFlow.Gen.ForestRoute.Words.graph_output]
    change _ = (ArcRowsWords.sourceInput x,Words.postorderWords
      ((representPlan (selectPlan x s.value).value).value))
    rw [representPlan_value]
    rfl

end BlockFlow.Impl.Fair.ForestWords.Maximum

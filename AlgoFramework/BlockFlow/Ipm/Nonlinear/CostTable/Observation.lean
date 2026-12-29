import BlockFlow.Ipm.Nonlinear.CostTable.Arithmetic
import BlockFlow.Ipm.Nonlinear.CostTable.LocalCost

/-! # Exact observation of the sparse full callback

An arbitrary local provider may return a value and gradient
vector on its selected row. The full fold sums those values and
writes each row to the original coordinates. The observation
proof tracks both the visited rows and unchanged outside cells;
no proof of differentiation is needed for this traversal. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding Gen.Curvature Finset

variable {J K : Nat} {L : Layout J K} {key : Fin J→Fin K}

noncomputable def observed (calls : Calls L ℝ) (x : Fin J→ℝ) (B : Fin K) :=
  (evalExact (calls B (extract L B x))).value

-- Sketch: The charged input gather observes exactly the local
-- vector. The sole value addition and indexed scatter then give
-- the claimed state, independent of the oracle's charges.
theorem stepM_eval (calls : Calls L ℝ) (x : Fin J→ℝ) (zero : ℝ) (acc : Acc ℝ J) (B : Fin K) :
    (evalExact (stepM L calls x zero acc B)).value=
      (acc.1+(observed calls x B).1,(scatterPlan L B (observed calls x B).2 acc.2).value) := by
  unfold stepM
  simp only [evalExact_bind,evalExact_ask,evalOp,evalExact_pure]
  rw [inputPlan_read]
  rfl

-- Sketch: The next callback adds its own value and writes just
-- its row. Inducting over the remaining block indices preserves
-- that row unless it is visited again, and preserves all other
-- unvisited coordinates. The sum records each visited value.
theorem fold_observe (h : Valid L key) (calls : Calls L ℝ) (x : Fin J→ℝ) (zero : ℝ)
    (es : List (Fin K)) (seed : Charged (Acc ℝ J)) :
    let out := (evalExact (Method.foldWork (stepM L calls x zero) es seed)).value
    out.1=seed.value.1+(es.map fun B=>(observed calls x B).1).sum ∧
      (∀ B∈es,∀ l,vectorFn out.2 (slot L B l)=vectorFn (observed calls x B).2 l) ∧
      (∀ j,key j∉es→vectorFn out.2 j=vectorFn seed.value.2 j) := by
  induction es generalizing seed with
  | nil => simp [Method.foldWork]
  | cons B bs ih =>
    simp only [Method.foldWork,evalExact_bind,List.map_cons,List.sum_cons]
    let next := evalExact (stepM L calls x zero seed.value B)
    let seed' : Charged (Acc ℝ J) := ⟨next.value,seed.cost+next.cost+1⟩
    have he := stepM_eval calls x zero seed.value B
    change next.value=(seed.value.1+(observed calls x B).1,(scatterPlan L B (observed calls x B).2 seed.value.2).value) at he
    obtain ⟨hv,hvis,haway⟩ := ih seed'
    let out := (evalExact (Method.foldWork (stepM L calls x zero) bs seed')).value
    change out.1=seed.value.1+((observed calls x B).1+(bs.map fun b=>(observed calls x b).1).sum) ∧
      (∀ b∈B::bs,∀ l,vectorFn out.2 (slot L b l)=vectorFn (observed calls x b).2 l) ∧
      (∀ j,key j∉B::bs→vectorFn out.2 j=vectorFn seed.value.2 j)
    refine ⟨?_,?_,?_⟩
    · change out.1=seed'.value.1+(bs.map fun b=>(observed calls x b).1).sum at hv
      rw [hv]
      change next.value.1+(bs.map fun b=>(observed calls x b).1).sum=_
      rw [he]
      ring
    · intro b hb l
      by_cases htail : b∈bs
      · exact hvis b htail l
      · have hB := (List.mem_cons.mp hb).resolve_right htail
        subst b
        have hnot : key (slot L B l)∉bs := by rw [h.belongs B l]; exact htail
        calc
          _ = vectorFn seed'.value.2 (slot L B l) := haway _ hnot
          _ = vectorFn (scatterPlan L B (observed calls x B).2 seed.value.2).value (slot L B l) := by
            change vectorFn next.value.2 _=_
            rw [he]
          _ = _ := scatterPlan_at h B _ _ l
    · intro j hj
      have hnot : key j∉bs := fun hmem=>hj (List.mem_cons_of_mem _ hmem)
      have hne : key j≠B := fun hmem=>hj (by rw [hmem]; exact List.mem_cons_self)
      calc
        _ = vectorFn seed'.value.2 j := haway j hnot
        _ = vectorFn (scatterPlan L B (observed calls x B).2 seed.value.2).value j := by
          change vectorFn next.value.2 _=_
          rw [he]
        _ = _ := scatterPlan_away h B _ _ j hne

-- Sketch: The complete block enumeration writes every row.
-- Erasing the recorded costs gives precisely the same result of
-- the actual fold from the initialized global gradient array.
theorem fullM_observe (h : Valid L key) (calls : Calls L ℝ) (x : Fin J→ℝ) :
    (evalExact (fullM L calls x)).1=∑ B,(observed calls x B).1 ∧
    ∀ B l,(evalExact (fullM L calls x)).2 (slot L B l)=vectorFn (observed calls x B).2 l := by
  unfold fullM fullCountedM
  simp only [← bind_pure_comp,evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,evalExact_pure,Function.comp_apply]
  obtain ⟨hv,hh,_⟩ := fold_observe h calls x 0 (List.finRange K)
    (Charged.pay (J+K+1) (0,Vector.replicate J (0:ℝ)))
  refine ⟨?_,fun B l=>hh B (List.mem_finRange B) l⟩
  simpa only [Charged.pay_value,zero_add,← List.sum_toFinset _ (List.nodup_finRange K),List.toFinset_finRange] using hv

end BlockFlow.Ipm.Nonlinear.CostTable

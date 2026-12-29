import BlockFlow.Ipm.Nonlinear.Concrete.Load
import BlockFlow.Core.System

/-! # Sparse load scan on shifted flows

The ready predicate is expressed using P, which takes shifted
flows. The already verified load method is supplied a zero lower
bound; its single edge pass adds each product to the correct
group accumulator.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Ipm.Nonlinear.Concrete Finset

private theorem shiftedLoadFold {m J : Nat} (group : Fin m→Fin J) (coeff f : Fin m→ℝ)
    (es : List (Fin m)) (a : Fin J→ℝ) (j : Fin J) :
    (es.foldl (loadStep group (fun _=>0) coeff f) a) j =
      a j+(es.map (fun e=>if group e=j then coeff e*f e else 0)).sum := by
  induction es generalizing a with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    unfold loadStep
    by_cases h : group e=j <;> simp [Function.update_apply,h,Ne.symm,add_assoc]

-- Sketch: Observe the actual fold with the zero lower array and
-- rewrite its exhaustive finite-range sum as the group filter.
theorem shiftedLoad_eval (I : BlockInstance) (f : Fin I.m→ℝ) :
    evalExact (loadM I.group (fun _=>0) I.coeff f)=I.P f := by
  unfold loadM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,evalExact_pure]
  rw [eval_fold_sim (loadStepM I.group (fun _=>0) I.coeff f) _ _ _
    (loadStepM_eval I.group (fun _=>0) I.coeff f),List.map_id']
  funext j
  rw [shiftedLoadFold]
  simp only [Method.readVector,Vector.getElem_replicate,zero_add]
  rw [← List.sum_toFinset _ (List.nodup_finRange I.m),List.toFinset_finRange]
  unfold BlockInstance.P
  rw [sum_filter]

end BlockFlow.Ipm.Nonlinear.Parameters

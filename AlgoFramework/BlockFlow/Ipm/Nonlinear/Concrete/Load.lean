import BlockFlow.Spec.EvalGather
import BlockFlow.Core.Problem

/-! # Group load evaluation for the exit test

Scan each edge once, subtract its lower bound, multiply by its
coefficient, and add the result to its indexed group. The exact
observation is the original block-flow load vector. -/
namespace BlockFlow.Ipm.Nonlinear.Concrete
open Engine BlockFlow.Spec Finset

variable {m J : Nat} {V : Type}

def loadStepM (group : Fin m→Fin J) (lower coeff f : Fin m→V) (acc : Vector V J) (e : Fin m) :
    Method (OpRet V) (Vector V J) := do
  let q : V ← Method.ask (R:=OpRet V) (.sub (f e) (lower e))
  let w : V ← Method.ask (R:=OpRet V) (.mul (coeff e) q)
  let v : V ← Method.ask (R:=OpRet V) (.add acc[(group e).val] w)
  pure (acc.set (group e).val v)

def loadM (group : Fin m→Fin J) (lower coeff f : Fin m→V) : Method (OpRet V) (Fin J→V) := do
  let zero : V ← Method.ask (R:=OpRet V) (.const 0)
  let out ← (List.finRange m).foldlM (loadStepM group lower coeff f) (Vector.replicate J zero)
  pure (Method.readVector out)

theorem loadStepM_within (group : Fin m→Fin J) (lower coeff f : Fin m→V) (acc : Vector V J)
    (e : Fin m) (hCost : Nat) : (loadStepM group lower coeff f acc e).Within (opFee hCost) 3 := by
  unfold loadStepM
  exact (Method.within_ask (R:=OpRet V) (.sub (f e) (lower e)) (opFee hCost)).bind (m:=2) fun q=>
    (Method.within_ask (R:=OpRet V) (.mul (coeff e) q) (opFee hCost)).bind (m:=1) fun w=>
    (Method.within_ask (R:=OpRet V) (.add acc[(group e).val] w) (opFee hCost)).bind (m:=0) fun _=>Method.within_pure _ _

-- Sketch: A single zero request and three operations per edge.
theorem loadM_within (group : Fin m→Fin J) (lower coeff f : Fin m→V) (hCost : Nat) :
    (loadM group lower coeff f).Within (opFee hCost) (1+3*m) := by
  unfold loadM
  refine (Method.within_ask (R:=OpRet V) (.const 0) (opFee hCost)).bind (m:=3*m) ?_
  intro zero
  have h := Method.Within.foldlM (fun _=>3) (fun acc e=>loadStepM_within group lower coeff f acc e hCost)
    (Vector.replicate J zero) (List.finRange m)
  have he : ((List.finRange m).map fun _=>3).sum=3*m := by simp [List.sum_replicate,mul_comm]
  rw [he] at h
  exact h.bind (m:=0) fun _=>Method.within_pure _ _

noncomputable def loadStep (group : Fin m→Fin J) (lower coeff f : Fin m→ℝ)
    (acc : Fin J→ℝ) (e : Fin m) : Fin J→ℝ :=
  Function.update acc (group e) (acc (group e)+coeff e*(f e-lower e))

theorem loadStepM_eval (group : Fin m→Fin J) (lower coeff f : Fin m→ℝ) (acc : Vector ℝ J) (e : Fin m) :
    Method.readVector (evalExact (loadStepM group lower coeff f acc e))=
      loadStep group lower coeff f (Method.readVector acc) e := by
  simp only [loadStepM,evalExact_bind,evalExact_ask,evalOp,evalExact_pure,loadStep,Method.readVector_set]
  rfl

private theorem loadFold_eq (group : Fin m→Fin J) (lower coeff f : Fin m→ℝ) (es : List (Fin m))
    (acc : Fin J→ℝ) (j : Fin J) :
    (es.foldl (loadStep group lower coeff f) acc) j=
      acc j+(es.map (fun e=>if group e=j then coeff e*(f e-lower e) else 0)).sum := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    unfold loadStep
    by_cases he : group e=j <;> simp [Function.update_apply,he,Ne.symm,add_assoc]

-- Sketch: The scan adds each edge to its single group. Use the
-- fold identity and the exhaustive finite-range enumeration.
theorem loadM_eval (I : BlockInstance) (f : Fin I.m→ℝ) :
    evalExact (loadM I.group I.lower I.coeff f)=I.load f := by
  unfold loadM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,evalExact_pure]
  rw [eval_fold_sim (loadStepM I.group I.lower I.coeff f) _ _ _ (loadStepM_eval I.group I.lower I.coeff f),List.map_id']
  funext j
  rw [loadFold_eq]
  simp only [Method.readVector,Vector.getElem_replicate,zero_add]
  rw [← List.sum_toFinset _ (List.nodup_finRange I.m),List.toFinset_finRange]
  unfold BlockInstance.load
  rw [sum_filter]

end BlockFlow.Ipm.Nonlinear.Concrete

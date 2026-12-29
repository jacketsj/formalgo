import BlockFlow.Applications.Power.Arithmetic.Vector
import BlockFlow.Gen.Curvature

/-! # Summing value/gradient services

Each component oracle is called once. Add its value to the
accumulator and add its gradient coordinate by coordinate. This
handles sums of weighted powers as well as clipped block costs.
-/
namespace BlockFlow.Applications.Power.Arithmetic

open Engine BlockFlow.Spec Gen.Curvature

variable {J n : ℕ} {V : Type} [Inhabited V]

abbrev Pair (V : Type) (J : ℕ) := V × (Fin J → V)

def addPairM (s t : Pair V J) : Method (OpRet V) (Pair V J) := do
  let v ← Method.ask (R := OpRet V) (.add s.1 t.1)
  let g ← Method.gather (fun j => Method.ask (R := OpRet V) (.add (s.2 j) (t.2 j)))
  pure (v,g)

def sumStepM (solve : Fin n → Method (OpRet V) (Pair V J))
    (s : Pair V J) (i : Fin n) : Method (OpRet V) (Pair V J) := do
  let t ← solve i
  addPairM s t

def sumValueGradM (solve : Fin n → Method (OpRet V) (Pair V J)) :
    Method (OpRet V) (Pair V J) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  (List.finRange n).foldlM (sumStepM solve) (zero,fun _ => zero)

theorem addPairM_exact (s t : Pair ℝ J) :
    evalExact (addPairM s t) = s+t := by
  simp only [addPairM,evalExact_bind,evalExact_ask,evalOp,eval_gather,evalExact_pure]
  rfl

theorem sumFold_exact (solve : Fin n → Method (OpRet ℝ) (Pair ℝ J))
    (s : Pair ℝ J) (xs : List (Fin n)) :
    evalExact (xs.foldlM (sumStepM solve) s) = s + (xs.map fun i => evalExact (solve i)).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldlM_cons,sumStepM,evalExact_bind,evalExact_bind,ih,addPairM_exact,
      List.map_cons,List.sum_cons,add_assoc]

-- Sketch: The finite range visits each indexed service once,
-- and the zero seed removes the initial accumulator term.
theorem sumValueGradM_exact (solve : Fin n → Method (OpRet ℝ) (Pair ℝ J)) :
    evalExact (sumValueGradM solve) = ∑ i, evalExact (solve i) := by
  simp only [sumValueGradM,evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero]
  change evalExact ((List.finRange n).foldlM (sumStepM solve) (0 : Pair ℝ J)) = _
  rw [sumFold_exact,zero_add,← List.ofFn_eq_map,List.sum_ofFn]

theorem addPairM_work (s t : Pair V J) (hCost : ℕ) :
    (addPairM s t).Within (opFee hCost) (J+1) := by
  have ha : (Method.ask (R := OpRet V) (.add s.1 t.1)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hg : (Method.gather (fun j : Fin J => Method.ask (R := OpRet V)
      (.add (s.2 j) (t.2 j)))).Within (opFee hCost) J := by
    simpa only [Nat.mul_one] using gather_within (hCost := hCost) (b := 1)
      (fun j : Fin J => Method.within_ask (R := OpRet V) (.add (s.2 j) (t.2 j)) _)
  exact (ha.bind fun v => hg.bind (m := 0) fun g => Method.within_pure (v,g) _).mono (by omega)

theorem sumValueGradM_work (solve : Fin n → Method (OpRet V) (Pair V J)) (hCost B : ℕ)
    (hsolve : ∀ i, (solve i).Within (opFee hCost) B) :
    (sumValueGradM solve).Within (opFee hCost) (1+n*(B+J+1)) := by
  have hz : (Method.ask (R := OpRet V) (.const 0)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  refine hz.bind fun zero => ?_
  refine (Method.Within.foldlM (fun _ => B+J+1) (step := sumStepM solve) ?_
    (zero,fun _ => zero) (List.finRange n)).mono ?_
  · intro s i
    exact ((hsolve i).bind fun t => addPairM_work s t hCost).mono (by omega)
  · simp [List.map_const']

-- The mathematical sum of the individual derivatives is the
-- derivative of the summed cost.
theorem costGrad_sum (F : Fin n → (Fin J → ℝ) → ℝ) (x : Fin J → ℝ)
    (hF : ∀ i, DifferentiableAt ℝ (F i) x) :
    costGrad (fun y => ∑ i,F i y) x = ∑ i,costGrad (F i) x := by
  funext j
  unfold costGrad
  rw [fderiv_fun_sum (fun i _ => hF i)]
  simp [Finset.sum_apply]

end BlockFlow.Applications.Power.Arithmetic

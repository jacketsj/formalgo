import BlockFlow.Rbcd.Ellipsoid.Solver.DenseBridge

/-! Initialize the dense method by asking for the two squared
public radii and materializing the diagonal shape of the starting
ball. No unknown optimizer or factor is supplied to the method. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec
open scoped RealInnerProductSpace

variable {V : Type} {n : Nat}

structure Initial (V : Type) (n : Nat) where
  zero : V
  radiusSq : V
  tolSq : V
  state : Frame V n

def initialM [Inhabited V] (c : Vec V n) (R tol : V) : Method (OpRet V) (Initial V n) := do
  let z : V ← Method.ask (R := OpRet V) (.const 0)
  let r : V ← Method.ask (R := OpRet V) (.mul R R)
  let t : V ← Method.ask (R := OpRet V) (.mul tol tol)
  let P ← Method.gather (fun i : Fin n => Method.gather (fun j : Fin n => pure (if i=j then r else z : V)))
  pure ⟨z,r,t,(c,P)⟩

-- Sketch: This is the scalar fee. Both index gathers merely
-- select an already available scalar (zero or the squared radius).
theorem initialM_within [Inhabited V] (c : Vec V n) (R tol : V) (hCost : Nat) :
    (initialM c R tol).Within (opFee hCost) 3 := by
  unfold initialM
  refine (Method.within_ask (R := OpRet V) (.const 0) (opFee hCost)).bind (m := 2) fun z => ?_
  refine (Method.within_ask (R := OpRet V) (.mul R R) (opFee hCost)).bind (m := 1) fun r => ?_
  refine (Method.within_ask (R := OpRet V) (.mul tol tol) (opFee hCost)).bind (m := 0) fun t => ?_
  have hm : (Method.gather (fun i : Fin n => Method.gather (fun j : Fin n => pure (if i=j then r else z : V))) :
      Method (OpRet V) (Mat V n)).Within (opFee hCost) 0 := by
    simpa using (gather_within (b := n*0) (hCost := hCost) (fun i : Fin n =>
      gather_within (b := 0) (hCost := hCost) (fun j : Fin n =>
        Method.within_pure (if i=j then r else z : V) (opFee hCost))))
  exact hm.bind (m := 0) fun _ => Method.within_pure _ _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

-- Sketch: Multiplying the scalar starting factor by its transpose
-- gives the squared radius times identity in any orthonormal basis.
theorem diagonal_eq (b : OrthonormalBasis (Fin n) ℝ E) (c : E) (R : ℝ) :
    ((coordinates b c,fun i j=>if i=j then R^2 else 0) : Frame ℝ n)=frame b (start c R) := by
  apply Prod.ext
  · rfl
  · funext i j
    change (if i=j then R^2 else 0)=coordinates b (R • (R • b j)) i
    rw [smul_smul,coordinate_inner,real_inner_smul_right,b.inner_eq_ite]
    by_cases h : i=j <;> simp [h,pow_two]

theorem initialM_eval (b : OrthonormalBasis (Fin n) ℝ E) (c : E) (R tol : ℝ) :
    evalExact (initialM (coordinates b c) R tol)=⟨0,R^2,tol^2,frame b (start c R)⟩ := by
  have hm (r : ℝ) : evalExact (Method.gather (fun i : Fin n => Method.gather (fun j : Fin n =>
      pure (if i=j then r else 0))) : Method (OpRet ℝ) (Mat ℝ n))=(fun i j=>if i=j then r else 0) := by
    rw [eval_gather]
    funext i
    rw [eval_gather]
    rfl
  unfold initialM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,hm,evalExact_pure]
  rw [← pow_two R,← pow_two tol,diagonal_eq b c R]

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense

import BlockFlow.Ipm.Nonlinear.Stage.Fields

/-!
# Arithmetic of scheduled stage changes

The stage is reconstructed from the prepared initial coefficients
and the current public index. Thus the exact equality applies even
when the input state is inconsistent with its phase. Powers of two
are evaluated by the existing logarithmic squaring plan.
-/
namespace BlockFlow.Ipm.Nonlinear.Stage
open Engine BlockFlow.Spec Driver Loop BlockFlow.Applications.Power.Arithmetic

/-- The scheduled power of two uses the phase's own index. -/
def phaseIndex : Phase → ℕ
  | .penalty k => k
  | .objective k => k

/-- Rebuild the stage parameters from the initial represented stage. -/
def stageAtM {I : BlockInstance} {V : Type} [Inhabited V] (initial : Params I V) (p : Phase) :
    Method (OpRet V) (Params I V) := do
  let one ← Method.ask (R := OpRet V) (.const 1)
  let two ← Method.ask (R := OpRet V) (.const 2)
  let q ← powM one two (phaseIndex p)
  match p with
  | .penalty _ =>
    let c ← gather3 (fun i => Method.ask (R := OpRet V) (.div (initial.c i) q))
    pure ⟨initial.tau,c⟩
  | .objective _ =>
    let zero ← Method.ask (R := OpRet V) (.const 0)
    let tau ← Method.ask (R := OpRet V) (.mul q initial.tau)
    pure ⟨tau,fun _ => zero⟩

-- Sketch: The finite power plan evaluates 2^k. The coefficient
-- gather or scale multiplication is the exact schedule formula.
theorem stageAtM_eval {I : BlockInstance} (a : Schedule I) (p : Phase) :
    (evalExact (stageAtM (Params.ofReal a.initial) p)).real = a.stage p := by
  cases p <;> simp only [stageAtM,phaseIndex,evalExact_bind,evalExact_ask,evalOp,
    Rat.cast_one,Rat.cast_ofNat,Rat.cast_zero,powM_exact,gather3_eval,evalExact_pure,
    Params.ofReal,Params.real,Schedule.stage]
  · congr 1
    funext i
    change a.initial.c i / evalExact (powM 1 2 _) = _
    rw [powM_exact]

/-- Scalar bill of a scheduled stage reconstruction. -/
def stageAtFee (I : BlockInstance) (p : Phase) := 4+2*bits (phaseIndex p)+2*I.m+I.J

-- Sketch: Two public constants and a logarithmic power calculation
-- precede either all coefficient divisions or two scalar requests.
theorem stageAtM_within {I : BlockInstance} {V : Type} [Inhabited V]
    (initial : Params I V) (p : Phase) (hCost : ℕ) :
    (stageAtM initial p).Within (opFee hCost) (stageAtFee I p) := by
  unfold stageAtM stageAtFee
  let C := 2*I.m+I.J+2
  refine Cache.ask_then_within (n := 1+2*bits (phaseIndex p)+C) (by unfold C; simp [opFee] <;> omega) ?_
  intro one
  refine Cache.ask_then_within (n := 2*bits (phaseIndex p)+C) (by simp [opFee] <;> omega) ?_
  intro two
  refine (powM_work one two (phaseIndex p) hCost).bind (m := C) ?_
  intro q
  cases p with
  | penalty k =>
    refine ((gather3_within (fun i => Method.ask (R := OpRet V) (.div (initial.c i) q)) hCost 1
      (fun _ => Method.within_ask _ _)).bind (m := 0) (fun _ => Method.within_pure _ _)).mono ?_
    unfold C
    simp
    omega
  | objective k =>
    refine Cache.ask_then_within (n := 1) (by unfold C; simp [opFee] <;> omega) ?_
    intro zero
    exact (Method.within_ask (R := OpRet V) (.mul q initial.tau) (opFee hCost)).bind (m := 0)
      (fun _ => Method.within_pure _ _)

/-- Reset the stage parameters and the error budget, preserving
provided primal and price arrays. -/
def enterM {I : BlockInstance} {V : Type} [Inhabited V] (initial : Params I V) (p : Phase)
    (X : I.Coord → V) (y : I.Row → V) : Method (OpRet V) (Point I V) := do
  let st ← stageAtM initial p
  let gamma ← Method.ask (R := OpRet V) (.const ((9*I.m : ℕ) : ℚ))
  pure ⟨X,y,st,gamma⟩

-- Sketch: Substitute the scheduled parameters and the exact reset
-- scalar 9m into the real point record.
theorem enterM_eval {I : BlockInstance} (a : Schedule I) (p : Phase)
    (X : I.Coord → ℝ) (y : I.Row → ℝ) :
    (evalExact (enterM (Params.ofReal a.initial) p X y)).real = enterStage a p X y := by
  simp only [enterM,evalExact_bind,evalExact_ask,evalOp,evalExact_pure,Point.real,stageAtM_eval,enterStage]
  push_cast
  rfl

-- Sketch: Charge the stage reconstruction and one reset constant.
theorem enterM_within {I : BlockInstance} {V : Type} [Inhabited V] (initial : Params I V)
    (p : Phase) (X : I.Coord → V) (y : I.Row → V) (hCost : ℕ) :
    (enterM initial p X y).Within (opFee hCost) (stageAtFee I p+1) := by
  unfold enterM
  exact (stageAtM_within initial p hCost).bind (m := 1) (fun _ =>
    (Method.within_ask (R := OpRet V) (.const ((9*I.m : ℕ) : ℚ)) (opFee hCost)).bind (m := 0)
      (fun _ => Method.within_pure _ _))

/-- Double every price using one constant and one gather. -/
def doubleM {I : BlockInstance} {V : Type} [Inhabited V] (y : I.Row → V) :
    Method (OpRet V) (I.Row → V) := do
  let two ← Method.ask (R := OpRet V) (.const 2)
  gather3 (fun r => Method.ask (R := OpRet V) (.mul two (y r)))

-- Sketch: Each price is exactly doubled.
theorem doubleM_eval {I : BlockInstance} (y : I.Row → ℝ) :
    evalExact (doubleM y) = fun r => 2*y r := by
  simp [doubleM,evalExact_bind,evalOp,gather3_eval]
  rfl

-- Sketch: One constant and one multiplication per price coordinate.
theorem doubleM_within {I : BlockInstance} {V : Type} [Inhabited V] (y : I.Row → V) (hCost : ℕ) :
    (doubleM y).Within (opFee hCost) (1+I.n+I.m+I.J) := by
  unfold doubleM
  refine ((Method.within_ask (R := OpRet V) (.const 2) (opFee hCost)).bind
    (m := (I.n+I.m+I.J)*1) ?_).mono (by simp [opFee] <;> omega)
  intro two
  exact gather3_within (fun r => Method.ask (R := OpRet V) (.mul two (y r))) hCost 1
    (fun _ => Method.within_ask _ _)

end BlockFlow.Ipm.Nonlinear.Stage

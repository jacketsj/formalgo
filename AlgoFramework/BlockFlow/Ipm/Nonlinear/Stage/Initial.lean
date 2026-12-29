import BlockFlow.Ipm.Nonlinear.Stage.Counts
import BlockFlow.Ipm.Nonlinear.Stage.Reset
import BlockFlow.Ipm.Start

/-!
# Actual initial stage and lifted starting point

The initial flow supplies shifted flow, slack and load arrays.
One group-count scan gives the load barrier multiplicities. One
full original cost-table call supplies the initial objective,
from which the first tau and penalty coefficients are computed.
-/
namespace BlockFlow.Ipm.Nonlinear.Stage
open Engine BlockFlow.Spec Driver Loop Concrete BlockFlow.Gen.Curvature

/-- Actual initialization, with dimensions and combinatorial grouping
from I and numerical data supplied as opaque scalars. -/
def initialM {I : BlockInstance} {V : Type} [Inhabited V]
    (lower upper coeff f : Fin I.m → V) (smooth : V) (cost : ValueGradient V I.J) :
    Method (OpRet V) (Point I V) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let one ← Method.ask (R := OpRet V) (.const 1)
  let ten ← Method.ask (R := OpRet V) (.const 10)
  let flow ← Method.gather fun e => Method.ask (R := OpRet V) (.sub (f e) (lower e))
  let slack ← Method.gather fun e => Method.ask (R := OpRet V) (.sub (upper e) (f e))
  let load ← loadM I.group lower coeff f
  let sizes ← countsM I.group zero one
  let vg ← cost load
  let cp ← Method.ask (R := OpRet V) (.add one vg.1)
  let l10 ← Method.ask (R := OpRet V) (.mul ten smooth)
  let denom ← Method.ask (R := OpRet V) (.mul l10 cp)
  let tau ← Method.ask (R := OpRet V) (.div one denom)
  let X : I.Coord → V := Sum.elim flow (Sum.elim slack load)
  let mult : I.Coord → V := Sum.elim (fun _ => one) (Sum.elim (fun _ => one) sizes)
  let c ← gather3 (fun i => Method.ask (R := OpRet V) (.div (mult i) (X i)))
  let gamma ← Method.ask (R := OpRet V) (.const ((9*I.m : ℕ) : ℚ))
  pure ⟨X,fun _ => zero,⟨tau,c⟩,gamma⟩

-- Sketch: The lifted primal arrays and group counts identify the
-- starting point and multiplicity. Substitute the exact objective
-- value of the full provider and evaluate the remaining scalar fields.
theorem initialM_eval (I : BlockInstance) (f : Fin I.m → ℝ) (smooth : ℝ)
    (cost : ValueGradient ℝ I.J) (hc : (evalExact (cost (I.load f))).1 = I.totalCost (I.load f)) :
    (evalExact (initialM (I:=I) I.lower I.upper I.coeff f smooth cost)).real =
      ⟨Start.liftStart I f,fun _ => 0,Start.startStage I f smooth,9*I.m⟩ := by
  unfold initialM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,
    eval_gather,loadM_eval,countsM_eval,hc,gather3_eval,evalExact_pure]
  unfold Point.real Params.real Start.startStage
  push_cast
  congr 1
  · funext i
    rcases i with e|e|j <;> rfl
  · congr 1
    funext i
    rcases i with e|e|j
    · change ((1:ℚ):ℝ)/(evalExact (Method.gather (fun e => Method.ask (R := OpRet ℝ) (.sub (f e) (I.lower e)))) e) = _
      rw [eval_gather]
      change ((1:ℚ):ℝ)/(f e-I.lower e) = _
      simp [BlockInstance.mult,Start.liftStart,BlockInstance.mkCoord]
    · change ((1:ℚ):ℝ)/(evalExact (Method.gather (fun e => Method.ask (R := OpRet ℝ) (.sub (I.upper e) (f e)))) e) = _
      rw [eval_gather]
      change ((1:ℚ):ℝ)/(I.upper e-f e) = _
      simp [BlockInstance.mult,Start.liftStart,BlockInstance.mkCoord]
    · change evalExact (countsM I.group (0:ℝ) 1) j / evalExact (loadM I.group I.lower I.coeff f) j = _
      rw [countsM_eval,loadM_eval]
      rfl

/-- Scalar allowance of the complete initial point and stage. -/
def initialFee (I : BlockInstance) (T : ℕ) := 9+8*I.m+I.J+T

-- Sketch: Charge two edge gathers, the load scan, the multiplicity
-- scan, the full cost callback, one coefficient division per primal
-- coordinate, and the fixed scalar initialization operations.
theorem initialM_within {I : BlockInstance} {V : Type} [Inhabited V]
    (lower upper coeff f : Fin I.m → V) (smooth : V) (cost : ValueGradient V I.J)
    (hCost T : ℕ) (hc : ∀ z,(cost z).Within (opFee hCost) T) :
    (initialM (I:=I) lower upper coeff f smooth cost).Within (opFee hCost) (initialFee I T) := by
  unfold initialM initialFee
  let C := 2*I.m+I.J
  let W := 1+3*I.m+I.m+T+4+C+1
  refine Cache.ask_then_within (n := 2+I.m+I.m+W) (by unfold W C; simp [opFee] <;> omega) ?_
  intro zero
  refine Cache.ask_then_within (n := 1+I.m+I.m+W) (by simp [opFee] <;> omega) ?_
  intro one
  refine Cache.ask_then_within (n := I.m+I.m+W) (by simp [opFee] <;> omega) ?_
  intro ten
  have hf := gather_within (b:=1) (hCost:=hCost) (fun e : Fin I.m =>
    Method.within_ask (R := OpRet V) (.sub (f e) (lower e)) (opFee hCost))
  refine (hf.bind (m := I.m+W) ?_).mono (by simp [Nat.mul_one] <;> omega)
  intro flow
  have hs := gather_within (b:=1) (hCost:=hCost) (fun e : Fin I.m =>
    Method.within_ask (R := OpRet V) (.sub (upper e) (f e)) (opFee hCost))
  refine (hs.bind (m := W) ?_).mono (by simp [Nat.mul_one])
  intro slack
  unfold W
  refine ((loadM_within I.group lower coeff f hCost).bind (m := I.m+T+4+C+1) ?_).mono (by omega)
  intro load
  refine ((countsM_within I.group zero one hCost).bind (m := T+4+C+1) ?_).mono (by omega)
  intro sizes
  refine ((hc load).bind (m := 4+C+1) ?_).mono (by omega)
  intro vg
  refine Cache.ask_then_within (n := 3+C+1) (by simp [opFee] <;> omega) ?_
  intro cp
  refine Cache.ask_then_within (n := 2+C+1) (by simp [opFee] <;> omega) ?_
  intro l10
  refine Cache.ask_then_within (n := 1+C+1) (by simp [opFee] <;> omega) ?_
  intro denom
  refine Cache.ask_then_within (n := C+1) (by simp [opFee] <;> omega) ?_
  intro tau
  refine ((gather3_within _ hCost 1 (fun _ => Method.within_ask _ _)).bind (m := 1) ?_).mono ?_
  · intro c
    exact (Method.within_ask (R := OpRet V) (.const ((9*I.m : ℕ) : ℚ)) (opFee hCost)).bind (m := 0)
      (fun _ => Method.within_pure _ _)
  · unfold C
    simp
    omega

variable {I : BlockInstance} {L : CostTable.Layout I.J I.K}

/-- The initial point of the given problem using the full original cost provider. -/
def startM (d : Problem I) (calls : CostTable.Calls L ℝ) : Method (OpRet ℝ) (Point I ℝ) :=
  initialM (I:=I) I.lower I.upper I.coeff d.f0 d.L (CostTable.fullM L calls)

-- Sketch: The supplied strictly feasible starting flow has positive
-- loads, so the exact local cost table identifies the initial value.
theorem startM_eval (d : Problem I) (hl : CostTable.Valid L I.block) (ranks : Vector Nat I.J)
    (hr : CostTable.RankRep L ranks) (calls : CostTable.Calls L ℝ)
    (hc : CostTable.LocalSpec I hl ranks hr calls) :
    (evalExact (startM d calls)).real = startPoint d.schedule (Start.liftStart I d.f0) := by
  have hp := d.feasible.positive
  have hd := (contDiffAt_of_mem_posOrthant d.curvature hp).differentiableAt (by norm_num)
  have hv := CostTable.fullM_correct I hl ranks hr calls hc _ hp hd
  rw [startM,initialM_eval I d.f0 d.L _ (congrArg Prod.fst hv)]
  unfold startPoint enterStage
  rw [Schedule.stage_initial]
  rfl

-- Sketch: Combine the initialization bill with the actual full
-- cost-provider allowance.
theorem startM_within (d : Problem I) (hl : CostTable.Valid L I.block) (calls : CostTable.Calls L ℝ)
    (hCost T : ℕ) (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun r t => r.cost+t ≤ T)) :
    (startM d calls).Within (opFee hCost) (initialFee I (CostTable.fullFee I.J I.K T)) :=
  initialM_within _ _ _ _ _ _ hCost _ (fun z => CostTable.fullM_within hl calls z hCost T hc)

end BlockFlow.Ipm.Nonlinear.Stage

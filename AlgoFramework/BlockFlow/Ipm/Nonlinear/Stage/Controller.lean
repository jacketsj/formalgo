import BlockFlow.Ipm.Nonlinear.Stage.Initial
import BlockFlow.Ipm.Nonlinear.Concrete.ExitExact

/-!
# Arithmetic stage controller on arbitrary numerical states

Penalty phases reconstruct the next scheduled parameters. At an
objective stage the actual forest exit is attempted, followed by
the strict feasibility and objective-gap tests. Only a feasible
but failed certificate triggers the doubled objective scale.
-/
namespace BlockFlow.Ipm.Nonlinear.Stage
open Engine Engine.Library BlockFlow.Spec Driver Loop Concrete

/-- Opaque result fields of a stage transition. -/
inductive Result (I : BlockInstance) (V : Type)
  | active (p : Phase) (remaining : ℕ) (s : Point I V)
  | finished (flow : Fin I.m → V) (price : Fin I.n → V)

def Result.real {I : BlockInstance} : Result I ℝ → State I
  | .active p r s => .active p r s.real
  | .finished f y => .finished ⟨f,y⟩

/-- Next phase after the penalty-stage loop. -/
def nextPenalty (halvings k : ℕ) : Phase :=
  if k < halvings then .penalty (k+1) else .objective 0

/-- Actual arithmetic controller with all scalar arrays supplied. -/
def controllerM {I : BlockInstance} {V : Type} [Inhabited V] (x : Euler.Input I.n I.m)
    (lower upper coeff : Fin I.m → V) (demand : Fin I.n → V)
    (cost : ValueGradient V I.J) (ε δ : V) (initial : Params I V)
    (halvings refinements : ℕ) (p : Phase) (s : Point I V) :
    Method (OpRet V) (Option (Result I V)) :=
  match p with
  | .penalty k => do
    let p' := nextPenalty halvings k
    let t ← enterM initial p' s.X s.y
    pure (some (.active p' refinements t))
  | .objective k => do
    let out ← exitM x lower upper (fun e => s.X (.inl e)) (fun e => s.X (.inr (.inl e))) demand
      (fun v => s.y (.inl v)) s.st.tau
    let status ← statusM I.G I.group lower upper coeff out.flow demand out.price cost ε δ
    match status with
    | none => pure none
    | some true => pure (some (.finished out.flow out.price))
    | some false =>
      let y ← doubleM s.y
      let t ← enterM initial (.objective (k+1)) s.X y
      pure (some (.active (.objective (k+1)) refinements t))

/-- Uniform scalar fee at a phase. The exponent index is public;
its contribution uses the actual logarithmic power schedule. -/
def controllerFee (I : BlockInstance) (halvings T : ℕ) : Phase → ℕ
  | .penalty k => stageAtFee I (nextPenalty halvings k)+1
  | .objective k => exitFee I.n I.m+statusFee I.n I.m T+
      (1+I.n+I.m+I.J)+(stageAtFee I (.objective (k+1))+1)

-- Sketch: Penalty transitions only reconstruct the stage. An
-- objective transition charges the exit and guarded certificate,
-- plus at most one price doubling and new-stage reconstruction.
theorem controllerM_within {I : BlockInstance} {V : Type} [Inhabited V] (x : Euler.Input I.n I.m)
    (lower upper coeff : Fin I.m → V) (demand : Fin I.n → V)
    (cost : ValueGradient V I.J) (ε δ : V) (initial : Params I V)
    (halvings refinements : ℕ) (p : Phase) (s : Point I V) (hCost T : ℕ)
    (hc : ∀ z,(cost z).Within (opFee hCost) T) :
    (controllerM x lower upper coeff demand cost ε δ initial halvings refinements p s).Within
      (opFee hCost) (controllerFee I halvings T p) := by
  cases p with
  | penalty k =>
    exact (enterM_within initial (nextPenalty halvings k) s.X s.y hCost).bind (m := 0)
      (fun _ => Method.within_pure _ _)
  | objective k =>
    simp only [controllerM,controllerFee]
    let W := 1+I.n+I.m+I.J
    let C := stageAtFee I (.objective (k+1))+1
    refine ((exitM_within x lower upper (fun e => s.X (.inl e)) (fun e => s.X (.inr (.inl e)))
      demand (fun v => s.y (.inl v)) s.st.tau hCost).bind (m := statusFee I.n I.m T+W+C) ?_).mono
        (by unfold W C; omega)
    intro out
    refine ((statusM_within I.G I.group lower upper coeff out.flow demand out.price cost ε δ hCost T hc).bind
      (m := W+C) ?_).mono (by omega)
    intro status
    cases status with
    | none => exact Method.within_pure _ _
    | some ok =>
      cases ok
      · refine (doubleM_within s.y hCost).bind (m := C) ?_
        intro y
        exact (enterM_within initial (.objective (k+1)) s.X y hCost).bind (m := 0)
          (fun _ => Method.within_pure _ _)
      · exact Method.within_pure _ _

variable {I : BlockInstance} {L : CostTable.Layout I.J I.K}

/-- Raw state interface used by the adaptive controller. The initial
parameters are supplied by the once-executed initialization method. -/
noncomputable def stageM (d : Problem I) (calls : CostTable.Calls L ℝ) (initial : Params I ℝ)
    (p : Phase) (s : IpmState I) : Method (OpRet ℝ) (Option (State I)) :=
  Option.map Result.real <$> controllerM (graphInput I.G) I.lower I.upper I.coeff I.demand
    (CostTable.fullM L calls) d.ε d.δ initial d.schedule.halvings d.schedule.refinements p (Point.ofReal s)

-- Sketch: Both penalty branches reconstruct Raw.stage's exact
-- scheduled state. The objective branch observes the actual exit,
-- then the same guarded certificate test and optional doubling.
theorem stageM_eval (d : Problem I) (hl : CostTable.Valid L I.block) (ranks : Vector Nat I.J)
    (hr : CostTable.RankRep L ranks) (calls : CostTable.Calls L ℝ)
    (hc : CostTable.LocalSpec I hl ranks hr calls) (p : Phase) (s : IpmState I) :
    evalExact (stageM d calls (Params.ofReal d.schedule.initial) p s) = Raw.stage d p s := by
  classical
  cases p with
  | penalty k =>
    simp only [stageM,controllerM,Cache.evalExact_map,evalExact_bind,evalExact_pure,Option.map_some,
      Result.real,Point.ofReal,enterM_eval,Raw.stage,nextPenalty]
    split <;> rfl
  | objective k =>
    simp only [stageM,controllerM,Cache.evalExact_map,evalExact_bind,Point.ofReal,Params.ofReal]
    change Option.map Result.real (evalExact (
      match evalExact (statusM I.G I.group I.lower I.upper I.coeff (exit s).flow I.demand (exit s).price
        (CostTable.fullM L calls) d.ε d.δ) with
      | none => pure none
      | some true => pure (some (.finished (exit s).flow (exit s).price))
      | some false => do
        let y ← doubleM s.y
        let t ← enterM (Params.ofReal d.schedule.initial) (.objective (k+1)) s.X y
        pure (some (.active (.objective (k+1)) d.schedule.refinements t)))) = _
    rw [statusM_eval hl ranks hr calls d hc]
    by_cases hf : I.StrictlyFeasible (exit s).flow
    · rw [if_pos hf]
      simp only [Raw.stage,if_pos hf]
      cases he : exitTest I (exit s) d.ε d.δ with
      | false => simp [he,evalExact_bind,doubleM_eval,Result.real,enterM_eval]
      | true => simp [he,Result.real]
    · simp [Raw.stage,hf]

-- Sketch: The pure result conversion uses the already established
-- all-reply scalar allowance of the actual opaque controller.
theorem stageM_within (d : Problem I) (hl : CostTable.Valid L I.block) (calls : CostTable.Calls L ℝ)
    (initial : Params I ℝ) (p : Phase) (s : IpmState I) (hCost T : ℕ)
    (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun r t => r.cost+t ≤ T)) :
    (stageM d calls initial p s).Within (opFee hCost)
      (controllerFee I d.schedule.halvings (CostTable.fullFee I.J I.K T) p) :=
  (controllerM_within _ _ _ _ _ _ _ _ _ _ _ p (Point.ofReal s) hCost _
    (fun z => CostTable.fullM_within hl calls z hCost T hc)).map _

end BlockFlow.Ipm.Nonlinear.Stage

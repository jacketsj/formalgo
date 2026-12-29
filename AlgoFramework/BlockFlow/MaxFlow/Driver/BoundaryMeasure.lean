import BlockFlow.MaxFlow.Online.Step
import BlockFlow.Impl.Services.MeasuredLink
import BlockFlow.Impl.Services.Primitives

/-!
# Measured objective and penalty boundaries

Penalty boundaries perform indexed stage-array materialization.
An objective boundary retains the actual charged rounded-grid
test and optional integral recovery, then may double the scale
and price arrays. The meter includes projection of the active
frame's columns. The returned state is exactly the original
boundary action.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Ipm.Driver
open BlockFlow.Impl.Services

variable (P : Input) {V : Type} [Inhabited V]

/-- Retain the actual grid reply meter and frame-column allowance. -/
def checkMeasured (orig : Euler.Input P.n P.m) (b : P.Setup)
    (f : Frame V P.n P.redEdges P.redEdges) :
    Method (OpRet V) (Charged (Option P.Answer)) := do
  let columns := P.columns f
  let z ← P.roundGridDecisionM orig b.data b.ell columns.value
  pure ⟨P.readReply z.value, columns.cost + z.cost + 2⟩

-- Sketch: The measured grid decision uses the original input
-- columns and erasure keeps its exact readReply.
theorem checkMeasured_value (orig : Euler.Input P.n P.m) (b : P.Setup) (k : ℕ)
    (f : Frame V P.n P.redEdges P.redEdges) :
    Charged.value <$> P.checkMeasured orig b f = P.checkM orig b.data b.ell k f := by
  unfold checkMeasured checkM
  rw [← bind_pure_comp, bind_assoc]
  simp only [pure_bind]

-- Sketch: Add the actual rounded decision meter and the linear
-- frame-column projection allowance.
theorem checkMeasured_work (orig : Euler.Input P.n P.m) (b : P.Setup)
    (f : Frame V P.n P.redEdges P.redEdges) :
    (P.checkMeasured orig b f).Ensures (fun z =>
      z.cost ≤ 2 * P.redEdges + P.n + 4 + P.roundGridDecisionBudget b.ell) := by
  unfold checkMeasured
  rw [Method.ensures_bind]
  refine (P.roundGridDecisionM_work orig b.data b.ell (P.columns f).value).weaken ?_
  intro out hout
  apply (Method.ensures_pure _ _).mpr
  change 2 * P.redEdges + P.n + 2 + out.cost + 2 ≤ _
  omega

/-- Local frame/control allowance for a boundary, including all
shifted-penalty or price-vector passes. -/
def boundaryScanBill : ℕ := 16 * (P.n + P.redEdges + 1)

/-- The boundary action with its full structural meter. -/
def boundaryMeasured (orig : Euler.Input P.n P.m) (b : P.Setup)
    (phase : Phase) (f : Frame V P.n P.redEdges P.redEdges) :
    Method (OpRet V) (Charged (MoveOut V P.Answer P.n P.redEdges P.redEdges)) := do
  match phase with
  | .penalty k =>
    let out ← Stage.penalty (loopLimits b.ell) k f
    pure ⟨out, P.boundaryScanBill⟩
  | .objective k =>
    let z ← P.checkMeasured orig b f
    let bill := P.boundaryScanBill + z.cost
    match z.value with
    | some answer => pure ⟨.inr (some answer), bill⟩
    | none =>
      if k < (loopLimits b.ell).doubles then
        let g ← Stage.double f
        pure ⟨.inl ⟨.objective (k + 1), (loopLimits b.ell).rounds, g⟩, bill⟩
      else pure ⟨.inr none, bill⟩

-- Sketch: A penalty action is unchanged. At an objective action,
-- erase the check meter and keep the same accept/retry test and
-- scalar stage transition.
theorem boundaryMeasured_value {T : Type} (orig : Euler.Input P.n P.m) (b : P.Setup)
    (u : P.Improver V T) (t : T) (phase : Phase) (f : Frame V P.n P.redEdges P.redEdges) :
    Charged.value <$> P.boundaryMeasured orig b phase f =
      Stage.step (loopLimits b.ell) (P.services orig u b) ⟨phase, 0, f⟩ t := by
  cases phase with
  | penalty k =>
    simp only [boundaryMeasured, Stage.step, ← bind_pure_comp, bind_assoc, pure_bind, bind_pure]
  | objective k =>
    simp only [boundaryMeasured, Stage.step, Stage.objective, services]
    rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← P.checkMeasured_value orig b k f, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun h => P.checkMeasured orig b f >>= h)
    funext z
    simp only [pure_bind]
    cases hz : z.value with
    | some x => rfl
    | none =>
      dsimp only
      split
      · rw [bind_assoc]
        simp only [pure_bind]
      · rfl

/-- Uniform structural allowance for either boundary branch. -/
def boundaryStructuralFee (ell : ℕ) : ℕ :=
  P.boundaryScanBill + 2 * P.redEdges + P.n + 4 + P.roundGridDecisionBudget ell

-- Sketch: Only an objective boundary calls the measured grid
-- service; every other branch fits the fixed scan allowance.
theorem boundaryMeasured_work (orig : Euler.Input P.n P.m) (b : P.Setup)
    (phase : Phase) (f : Frame V P.n P.redEdges P.redEdges) :
    (P.boundaryMeasured orig b phase f).Ensures (fun out =>
      out.cost ≤ P.boundaryStructuralFee b.ell) := by
  unfold boundaryMeasured
  cases phase
  · rw [Method.ensures_bind]
    apply Method.any_reply
    intro out
    exact (Method.ensures_pure _ _).mpr (by dsimp [boundaryStructuralFee]; omega)
  · rw [Method.ensures_bind]
    refine (P.checkMeasured_work orig b f).weaken ?_
    intro z hz
    have h : P.boundaryScanBill + z.cost ≤ P.boundaryStructuralFee b.ell := by
      unfold boundaryStructuralFee
      omega
    cases hv : z.value with
    | some x => exact h
    | none =>
      dsimp only
      split
      · rw [Method.ensures_bind]
        apply Method.any_reply
        intro _
        exact (Method.ensures_pure _ _).mpr h
      · exact h

end BlockFlow.MaxFlow.Input

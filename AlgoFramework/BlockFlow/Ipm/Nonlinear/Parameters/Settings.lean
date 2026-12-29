import BlockFlow.Ipm.Nonlinear.Parameters.Geometry
import BlockFlow.Ipm.Nonlinear.Parameters.Trial

/-! # Compose the numerical settings methods

Retain both the actual refinement parameters and the settings of the
saddle trial. The caller supplies bounded search fuel for the parameter
selection and for the sampling/stopping counts separately.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec
variable {V : Type}

structure SettingsOutput (V : Type) where
  initial : V
  b : TrialOutput V
  radius : V
  lip : V

def trialInput (p : RefineOutput V) (g : Geometry V) (prices blocks overlap k : Nat) : TrialInput V :=
  ⟨g.U,g.row,g.width,g.Y,g.callRadius,g.callLip,p.eta,p.mu,prices,blocks,k*(2*overlap+1)⟩

noncomputable def settingsSource (d : RefineInput ℝ) (p : RefineOutput ℝ)
    (prices blocks overlap k : Nat) : SettingsOutput ℝ :=
  let g := geometrySource d p overlap k
  ⟨g.U,trialSource (trialInput p g prices blocks overlap k),g.radius,g.lip⟩

def settingsM (d : RefineInput V) (p : RefineOutput V) (prices blocks overlap k fuel : Nat) :
    Method (OpRet V) (Option (SettingsOutput V)) := do
  let g ← geometryM d p overlap k
  match ← trialM (trialInput p g prices blocks overlap k) fuel with
  | none => pure none
  | some b => pure (some ⟨g.U,b,g.radius,g.lip⟩)

def SettingsFunded (d : RefineInput ℝ) (p : RefineOutput ℝ) (prices blocks overlap k fuel : Nat) : Prop :=
  TrialFunded (trialInput p (geometrySource d p overlap k) prices blocks overlap k) fuel

-- Sketch: First observe the geometry, then the funded trial
-- settings. The result is exactly the source's numerical record.
theorem settingsM_eval (d : RefineInput ℝ) (p : RefineOutput ℝ)
    (prices blocks overlap k fuel : Nat) (hf : SettingsFunded d p prices blocks overlap k fuel) :
    evalExact (settingsM d p prices blocks overlap k fuel)=some (settingsSource d p prices blocks overlap k) := by
  unfold settingsM settingsSource
  rw [evalExact_bind,geometryM_eval,evalExact_bind,trialM_eval _ _ hf]
  rfl

set_option maxHeartbeats 1500000 in
theorem settingsM_within (d : RefineInput V) (p : RefineOutput V)
    (prices blocks overlap k fuel hCost : Nat) :
    (settingsM d p prices blocks overlap k fuel).Within (opFee hCost) (200+trialFee fuel) := by
  unfold settingsM
  exact (geometryM_within d p overlap k hCost).bind fun g=>
    (trialM_within (trialInput p g prices blocks overlap k) fuel hCost).bind
      (m:=0) (fun _=>by split <;> exact Method.within_pure _ _)

def parametersM (d : RefineInput V) (prices blocks overlap k rootFuel countFuel : Nat) :
    Method (OpRet V) (Option (RefineOutput V × SettingsOutput V)) := do
  match ← refineParametersM d rootFuel with
  | none => pure none
  | some p =>
    match ← settingsM d p prices blocks overlap k countFuel with
    | none => pure none
    | some b => pure (some (p,b))

theorem parametersM_eval (d : RefineInput ℝ) (prices blocks overlap k rootFuel countFuel : Nat)
    (hr : RefineFunded d rootFuel)
    (hc : SettingsFunded d (sourceRefine d) prices blocks overlap k countFuel) :
    evalExact (parametersM d prices blocks overlap k rootFuel countFuel)=
      some (sourceRefine d,settingsSource d (sourceRefine d) prices blocks overlap k) := by
  unfold parametersM
  rw [evalExact_bind,refineParametersM_eval _ _ hr,evalExact_bind,settingsM_eval _ _ _ _ _ _ _ hc]
  rfl

set_option maxHeartbeats 1500000 in
theorem parametersM_within (d : RefineInput V) (prices blocks overlap k rootFuel countFuel hCost : Nat) :
    (parametersM d prices blocks overlap k rootFuel countFuel).Within (opFee hCost)
      (refineParameterFee rootFuel+200+trialFee countFuel) := by
  unfold parametersM
  refine ((refineParametersM_within d rootFuel hCost).bind (m:=200+trialFee countFuel) (fun p=>?_)).mono (by omega)
  cases p with
  | none => exact Method.within_pure _ _
  | some p =>
    exact (settingsM_within d p prices blocks overlap k countFuel hCost).bind
      (m:=0) (fun _=>by split <;> exact Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Parameters

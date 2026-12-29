import BlockFlow.Impl.Settings.Plan
import BlockFlow.Impl.Settings.Law

/-!
# Exact D12 materialization of rational settings

Only integer constants enter the opaque scalar channel. Each of the
three fractions is loaded by two integer constants and one division.
The other three scalar fields are integral constants. Counts are
retained in their existing natural-number form.
-/

namespace BlockFlow.Impl.Settings

open Engine BlockFlow.Spec BlockFlow.Impl.Sampling

/-- Load an unreduced rational into the opaque scalar representation
using integer constants and a scalar division. -/
def fractionM {V : Type} (x : Fraction) : Method (OpRet V) V := do
  let num ← Method.ask (R := OpRet V) (.const x.num)
  let den ← Method.ask (R := OpRet V) (.const x.den)
  Method.ask (R := OpRet V) (.div num den)

/-- Exact linked interpretation of an integer fraction load. -/
-- Sketch: Interpret the two constants and division by their defining equations.
theorem fractionM_eval (x : Fraction) : evalExact (fractionM (V := ℝ) x) = x.model := by
  change (((x.num : ℚ) : ℝ) / ((x.den : ℚ) : ℝ)) = (x.num : ℝ) / x.den
  push_cast
  rfl

/-- Three scalar requests suffice to load any represented fraction. -/
-- Sketch: Each integer constant and division has unit scalar fee.
theorem fractionM_within {V : Type} (x : Fraction) (hCost : ℕ) :
    (fractionM (V := V) x).Within (opFee hCost) 3 := by
  unfold fractionM
  exact (Method.within_ask _ _).bind (m := 2) fun _ =>
    (Method.within_ask _ _).bind (m := 1) fun _ => Method.within_ask _ _

/-- Materialize the scalar fields while retaining all five integer counts. -/
def dataM {V : Type} (x : SettingsData) : Method (OpRet V) (Sampling.Settings V) := do
  let alpha ← Method.ask (R := OpRet V) (.const x.param.alpha)
  let h ← fractionM x.param.h
  let mu ← fractionM x.param.mu
  let eta ← fractionM x.param.eta
  let rate ← Method.ask (R := OpRet V) (.const x.geom.rate)
  let cutoff ← Method.ask (R := OpRet V) (.const x.geom.cutoff)
  pure ⟨alpha, h, mu, eta, rate, cutoff, x.trial.bits, x.trial.up, x.trial.down, x.trial.bis, x.trial.K⟩

/-- The opaque materialization agrees with the represented settings model. -/
-- Sketch: Apply the fraction load theorem and exact integer constants.
theorem dataM_eval (x : SettingsData) : evalExact (dataM (V := ℝ) x) = x.model := by
  simp only [dataM, evalExact_bind, evalExact_ask, evalOp, fractionM_eval,
    evalExact_pure, Rat.cast_natCast, SettingsData.model]

/-- The complete materialization uses twelve scalar requests on every path. -/
-- Sketch: Add three single integer loads and three fraction loads.
theorem dataM_within {V : Type} (x : SettingsData) (hCost : ℕ) :
    (dataM (V := V) x).Within (opFee hCost) 12 := by
  unfold dataM
  exact (Method.within_ask _ _).bind (m := 11) fun _ =>
    (fractionM_within _ hCost).bind (m := 8) fun _ =>
      (fractionM_within _ hCost).bind (m := 5) fun _ =>
        (fractionM_within _ hCost).bind (m := 2) fun _ =>
          (Method.within_ask _ _).bind (m := 1) fun _ =>
            (Method.within_ask _ _).bind (m := 0) fun _ => Method.within_pure _ _

/-- Actual deterministic settings service, parameterized solely by
the public risk exponent and shape. -/
def settingsM {V : Type} (a : ℕ) (s : Shape) : Method (OpRet V) (Sampling.Settings V) :=
  dataM (settingsPlan a s).value

/-- Exact interpretation realizes the certified rational settings model. -/
-- Sketch: Apply the integer settings-plan value and opaque materialization.
theorem settingsM_eval (a : ℕ) (s : Shape) :
    evalExact (settingsM (V := ℝ) a s) = modelOptions a s :=
  (dataM_eval (settingsPlan a s).value).trans (settingsPlan_model a s)

/-- Every path of the concrete settings service fits twelve scalar requests. -/
-- Sketch: Integer preparation uses its separately charged plan and
-- adds no opaque scalar requests.
theorem settingsM_within {V : Type} (a : ℕ) (s : Shape) (hCost : ℕ) :
    (settingsM (V := V) a s).Within (opFee hCost) 12 :=
  dataM_within (settingsPlan a s).value hCost

end BlockFlow.Impl.Settings

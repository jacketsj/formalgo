import BlockFlow.Impl.Settings.TrialPlan

/-!
# Public exact integer settings plan

Compose the two verified parameter preparations and the complete
trial settings planner. Its represented result contains only natural
numbers and unreduced nonnegative fractions. All formulas agree with
the rational settings model already shown to satisfy SettingsOK.
-/

namespace BlockFlow.Impl.Settings

open Engine BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Algo
open BlockFlow.Impl.Sampling BlockFlow.Impl.Online BlockFlow.Approx.Level

/-- The actual geometry planner uses the same dimensions and sparse U
as the singleton shape formula. -/
-- Sketch: Substitute the natural-to-real casts and the interpreted
-- regularizer, then identify the three index sizes.
theorem geometryPlan_settings (m count overlap : ℕ) (p : ParameterData)
    (hmu : p.mu.model = p.model.mu) :
    let g := (geometryPlan m count overlap p).value
    (g.publicData p).settings g.U g.mass p.eta.model g.lo.model g.hi.model =
      (RefineShape.mk m m m count).plan p.model overlap := by
  let g := (geometryPlan m count overlap p).value
  have hN : 3 * m = m + (m + m) := by omega
  have hdim : (dim m count : ℝ) = (RefineShape.mk m m m count).dim := by
    simp only [dim, RefineShape.dim, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hU : (g.U : ℝ) = (RefineShape.mk m m m count).dim +
      1200 * m * p.model.ell + 9 * m * (2 * (overlap : ℝ) + 1) + 12 * m := by
    simp only [g, geometryPlan, Charged.pay_value, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, ParameterData.model, hdim]
  have hpub : g.publicData p =
      ⟨m + (m + m), count + m, m + (m + m), p.model.h, p.model.mu⟩ := by
    simp only [g, geometryPlan, Charged.pay_value, TrialGeometry.publicData,
      hN, ParameterData.model, hmu]
  have hlo : g.lo.model = 1 / (p.model.alpha * p.model.h) := by
    simp only [g, geometryPlan, Charged.pay_value, ParameterData.model, Fraction.model_div,
      Fraction.model_nat, Fraction.model_natCast, Fraction.model_mul, Nat.cast_one]
  have hhi : g.hi.model = ((m : ℝ) + 1) / (p.model.alpha * p.model.h) := by
    simp only [g, geometryPlan, Charged.pay_value, ParameterData.model,
      Fraction.model_div, Fraction.model_nat, Fraction.model_natCast, Fraction.model_mul,
      Nat.cast_add, Nat.cast_one]
  change (g.publicData p).settings g.U g.mass p.eta.model g.lo.model g.hi.model = _
  rw [hpub, hU, hlo, hhi]
  rfl

/-- Fully represented deterministic settings, including the intermediate
geometry and geometric count for the structural cost theorem. -/
structure SettingsData where
  param : ParameterData
  geom : TrialGeometry
  trial : TrialCounts

/-- Mathematical record produced from the represented settings. -/
noncomputable def SettingsData.model (x : SettingsData) : Sampling.Settings ℝ :=
  ⟨x.param.alpha, x.param.h.model, x.param.mu.model, x.param.eta.model,
    x.geom.rate, x.geom.cutoff, x.trial.bits, x.trial.up, x.trial.down, x.trial.bis, x.trial.K⟩

/-- Compose all public charged integer computations. -/
def settingsPlan (a : ℕ) (s : Shape) : Charged SettingsData :=
  let qu := qualityPlan a s.ell
  let p := parameterPlan s.m (169 * s.ell - s.left) s.count qu.value.1
  let g := geometryPlan s.m s.count qu.value.2 p.value
  let t := trialPlan g.value p.value
  ⟨⟨p.value, g.value, t.value⟩, qu.cost + (p.cost + (g.cost + (t.cost + 1)))⟩

/-- Assemble the exact settings model from interpreted parameter and trial records. -/
-- Sketch: The two records provide the scalar fields and counts directly.
theorem settingsData_model_eq (a : ℕ) (s : Shape)
    (p : ParameterData) (g : TrialGeometry) (t : TrialCounts)
    (hp : p.model = shapeParams a s)
    (hmu : p.mu.model = (shapeParams a s).mu)
    (ht : t.model g p = shapePlan a s) :
    (SettingsData.mk p g t).model = modelOptions a s := by
  change (⟨p.model.alpha, p.model.h, p.mu.model, (t.model g p).η,
    (t.model g p).B', (t.model g p).Bcut, (t.model g p).bits, (t.model g p).nUp,
    (t.model g p).nDown, (t.model g p).nBis, (t.model g p).K⟩ : Sampling.Settings ℝ) = _
  rw [hp, hmu, ht]
  rfl

/-- The actual charged settings agree exactly with the certified model. -/
-- Sketch: Substitute the shared quality and parameter values,
-- and the exact scalar planner at the singleton geometry.
theorem settingsPlan_model (a : ℕ) (s : Shape) :
    (settingsPlan a s).value.model = modelOptions a s := by
  let q := (qualityPlan a s.ell).value
  let p := (parameterPlan s.m (169 * s.ell - s.left) s.count q.1).value
  let g := (geometryPlan s.m s.count q.2 p).value
  let t := (trialPlan g p).value
  have hq : q = (shapeQuality a s, levelCountBound (Online.bound s.ell)) :=
    qualityPlan_value a s.ell
  have hp : p.model = shapeParams a s := by
    unfold p
    rw [hq]
    exact parameterPlan_model s.m (169 * s.ell - s.left) s.count (shapeQuality a s)
  have hmu : p.mu.model = (shapeParams a s).mu := by
    unfold p
    rw [hq]
    exact parameterPlan_mu s.m (169 * s.ell - s.left) s.count (shapeQuality a s)
  have ht : t.model g p = shapePlan a s := by
    unfold t
    rw [trialPlan_model]
    have hm : p.mu.model = p.model.mu := hmu.trans (congrArg RefineParameters.mu hp).symm
    have hg := geometryPlan_settings s.m s.count q.2 p hm
    change (g.publicData p).settings g.U g.mass p.eta.model g.lo.model g.hi.model = _ at hg
    rw [hg, hp, hq]
    rfl
  exact settingsData_model_eq a s p g t hp hmu ht

/-- The recorded structural work uses only the public shape logarithm,
the dyadic step exponent and the actual computed logarithmic counts. -/
-- Sketch: Compose the charged fixed quality block, parameter and geometry
-- setup, and the complete charged logarithmic trial plan.
theorem settingsPlan_cost (a : ℕ) (s : Shape) :
    let t := (settingsPlan a s).value.trial
    (settingsPlan a s).cost ≤ 543 + 169 * s.ell +
      2 * Nat.clog 2 (1 + 1300 * s.m + dim s.m s.count) +
      4 * t.up + 6 * t.down + 2 * t.halves + 2 * t.bits + 2 * t.bis := by
  let q := (qualityPlan a s.ell).value
  let p := (parameterPlan s.m (169 * s.ell - s.left) s.count q.1).value
  let g := (geometryPlan s.m s.count q.2 p).value
  let t := (trialPlan g p).value
  have hP := parameterPlan_cost s.m (169 * s.ell - s.left) s.count q.1
  have hT : (trialPlan g p).cost ≤ 283 + 4 * t.up + 6 * t.down +
      2 * t.halves + 2 * t.bits + 2 * t.bis := trialPlan_cost g p
  have hQ : (qualityPlan a s.ell).cost = 48 := rfl
  have hG : (geometryPlan s.m s.count q.2 p).cost = 40 := rfl
  change (qualityPlan a s.ell).cost +
    ((parameterPlan s.m (169 * s.ell - s.left) s.count q.1).cost +
      ((geometryPlan s.m s.count q.2 p).cost + ((trialPlan g p).cost + 1))) ≤
      543 + 169 * s.ell + 2 * Nat.clog 2 (1 + 1300 * s.m + dim s.m s.count) +
        4 * t.up + 6 * t.down + 2 * t.halves + 2 * t.bits + 2 * t.bis
  omega

end BlockFlow.Impl.Settings

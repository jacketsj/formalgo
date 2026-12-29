import BlockFlow.Impl.Finite.Serialization.Header
import BlockFlow.Impl.Finite.ReducedTrimmed

/-!
# Public settings determine the finite solver constants

Expose the intermediate geometry retained by the charged settings
computation. This lets the serializer use the exact integer scale,
mass, bounds and trial counters without recovering them from reals.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl.Settings BlockFlow.Impl.Sampling
open BlockFlow.Impl.Online BlockFlow.Approx.Level BlockFlow.Ipm.Loop
open BlockFlow.Gen.Curvature BlockFlow.Ipm.PriceRep

private theorem partsOf (a : ℕ) (s : Sampling.Shape) (p : ParameterData)
    (g : TrialGeometry) (t : TrialCounts) (hp : p.model = shapeParams a s)
    (hg : g = (geometryPlan s.m s.count (levelCountBound (Online.bound s.ell)) p).value)
    (ht : t.model g p = Settings.shapePlan a s) :
    let z := SettingsData.mk p g t
    z.param.model = shapeParams a s ∧
    z.geom = (geometryPlan s.m s.count (levelCountBound (Online.bound s.ell)) z.param).value ∧
    z.trial.model z.geom z.param = Settings.shapePlan a s :=
  ⟨hp, hg, ht⟩

-- Sketch: The quality and parameter computations occur once.
-- Project their retained outputs before interpreting any trials.
theorem settings_parts (a : ℕ) (s : Sampling.Shape) :
    let z := (settingsPlan a s).value
    z.param.model = shapeParams a s ∧
    z.geom = (geometryPlan s.m s.count (levelCountBound (Online.bound s.ell)) z.param).value ∧
    z.trial.model z.geom z.param = Settings.shapePlan a s := by
  let q := (qualityPlan a s.ell).value
  let p := (parameterPlan s.m (169 * s.ell - s.left) s.count q.1).value
  let g := (geometryPlan s.m s.count q.2 p).value
  let t := (trialPlan g p).value
  have hq : q = (shapeQuality a s, levelCountBound (Online.bound s.ell)) :=
    qualityPlan_value a s.ell
  have hp : p.model = shapeParams a s := by
    unfold p
    rw [hq]
    exact parameterPlan_model _ _ _ _
  have hg : g =
      (geometryPlan s.m s.count (levelCountBound (Online.bound s.ell)) p).value := by
    unfold g
    rw [hq]
  have ht : t.model g p = Settings.shapePlan a s := by
    have hmu : p.mu.model = p.model.mu := by
      rw [hp]
      unfold p
      rw [hq]
      exact parameterPlan_mu _ _ _ _
    unfold t
    rw [trialPlan_model]
    have he := geometryPlan_settings s.m s.count q.2 p hmu
    change (g.publicData p).settings g.U g.mass p.eta.model g.lo.model g.hi.model = _ at he
    rw [he, hp, hq]
    rfl
  exact partsOf a s p g t hp hg ht

variable {I : BlockInstance} (d : LinearProblem I)
variable {t : IpmState I} {hτ : 0 ≤ t.st.tau}
variable (c : TrimmedCallInput t d.w d.L d.ε hτ)

-- Sketch: Compare the three dimensions and reindex the public
-- geometry through the singleton identities. Both bound fractions
-- use the same represented product of alpha and h.
theorem geometry_matches (hJ : I.J = I.m) (hK : I.K = I.m)
    (p : ParameterData) (hp : p.model = c.params) :
    let g := (geometryPlan I.m c.cuts.length c.overlap p).value
    g.N = c.saddle.N ∧ g.p = c.saddle.p ∧ g.q = c.saddle.q ∧
    (g.U : ℝ) = refinementU I c.cuts.length c.params (2 * c.overlap + 1) ∧
    g.mass = 2 * c.overlap + 1 ∧
    g.lo.model = 1 / (c.params.alpha * c.params.h) ∧
    g.hi.model = ((I.m : ℝ) + 1) / (c.params.alpha * c.params.h) := by
  intro g
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · change 3 * I.m = I.m + (I.m + I.J)
    omega
  · change c.cuts.length + I.m = c.cuts.length + I.J
    omega
  · change 3 * I.m = I.m + (I.m + I.K)
    omega
  · rw [refinementU, ← hp, ← reduced_dim hJ]
    simp only [g, geometryPlan, Engine.Charged.pay_value, ParameterData.model,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  · rw [← hp]
    simp [g, geometryPlan, ParameterData.model]
  · rw [← hp]
    simp [g, geometryPlan, ParameterData.model]

end BlockFlow.Impl.Finite.Serialization

import BlockFlow.Impl.Settings.Parameters

/-!
# Shape-only rational settings model

All six scalar settings and five public counts are fixed by the
same four dimensions and the public risk exponent. The revised
dyadic refinement choice uses the existing scalar solver plan.
-/

namespace BlockFlow.Impl.Settings

open BlockFlow.Impl.Sampling BlockFlow.Impl.Online
open BlockFlow.Ipm.Driver BlockFlow.Approx.Level BlockFlow.Algo

/-- Integral quality and overlap envelopes for this public shape. -/
def shapeQuality (a : ℕ) (s : Shape) : ℕ :=
  qualityBound (Online.bound s.ell) (gameExponent (a + 1))

/-- The exact rational refinement parameters selected before trial draws. -/
noncomputable def shapeParams (a : ℕ) (s : Shape) : RefineParameters :=
  params s.m (169 * s.ell - s.left) s.count (shapeQuality a s)

/-- The unchanged solver-plan formulas with rational refinement data. -/
noncomputable def shapePlan (a : ℕ) (s : Shape) : SolvePlan :=
  let x : RefineShape := ⟨s.m, s.m, s.m, s.count⟩
  x.plan (shapeParams a s) (levelCountBound (Online.bound s.ell))

/-- Mathematical interpretation of the new deterministic settings service. -/
noncomputable def modelOptions (a : ℕ) (s : Shape) : Sampling.Settings ℝ :=
  let p := shapeParams a s
  let u := shapePlan a s
  ⟨p.alpha, p.h, p.mu, u.η, u.B', u.Bcut, u.bits, u.nUp, u.nDown, u.nBis, u.K⟩

end BlockFlow.Impl.Settings

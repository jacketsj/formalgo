import BlockFlow.Algo.ScalarPlan

/-!
# Scalar trial settings without a saddle system

Paper §5.2. The public dimensions, mass bound, regularizer and
barrier data determine every iteration count. Expose those formulas
separately so a cut sampler does not need to supply a certificate
of the represented system or a valid active iterate.
-/

namespace BlockFlow.Algo

open BlockFlow.Rbcd BlockFlow.Rbcd.Budget

/-- All parameters required to choose the scalar solver's draw law. -/
structure PublicPlan where
  N : ℕ
  p : ℕ
  q : ℕ
  h : ℝ
  mu : ℝ

namespace PublicPlan

variable (d : PublicPlan)

/-- Range of responses for all scalar coordinates. -/
noncomputable def bound (cut : ℝ) : ℝ :=
  max cut (max (7 * (d.N + d.p + cut)) (max (1 / d.h) (2 ^ ScalarData.upCap cut)))

/-- Compute the bisection count from public accuracy and range. -/
noncomputable def depth (cut U R lo hi ε : ℝ) : ℕ :=
  Gen.halvingsFor
    ((1 + hi * d.h * 4 ^ ScalarData.downCap cut U R lo hi / 200) *
      (2 ^ ScalarData.upCap cut + 1 / d.h))
    (min ε 1 / (1 + d.bound cut))

/-- Numerical settings, sample alphabet and loop lengths. -/
noncomputable def settings (U : ℝ) (L : ℕ) (η lo hi : ℝ) : SolvePlan :=
  let Y := 2 * (1 + d.bound (cutoff U))
  let m := ScalarData.margin U L lo hi
  let ζ := accuracy Y (m / (2 * d.h)) η (hi * d.h / (m / 2) ^ 2) L
  let K := steps U L d.mu ζ
  let ε := localError ζ K (SaddleSystem.lam Y L)
  { η := η
    B' := rate U L
    Bcut := cutoff U
    bits := drawBits U ζ d.p d.q L K
    nUp := ScalarData.upCap (cutoff U)
    nDown := ScalarData.downCap (cutoff U) U (rate U L) lo hi
    nBis := d.depth (cutoff U) U (rate U L) lo hi ε
    K := K }

-- Sketch: The scalar response range and regularity estimates use
-- only the size and barrier parameters. Substitution is definitional.
theorem settings_eq {S : SaddleSystem} (a : ScalarData S) (U : ℝ) (L : ℕ) (η lo hi : ℝ) :
    settings ⟨S.N, S.p, S.q, a.h, S.mu⟩ U L η lo hi = scalarPlan a U L η lo hi := by
  rfl

end PublicPlan

end BlockFlow.Algo

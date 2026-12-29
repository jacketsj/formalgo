import BlockFlow.Impl.SolverBlock

/-!
# L5: local response guarantees for a solver attempt

Paper §§4–5.2. Separate the scalar search analysis from the choice of
sampling precision and trial length. The response comparison is required
only before the stopping rule fires. The Lipschitz estimate is local to
the exact solution and uses a radius fixed before choosing the trial error.
-/

namespace BlockFlow.Algo

open BlockFlow.Rbcd BlockFlow.Impl Finset

/-- Uniform controls used to convert a small Lyapunov gap to small residuals. -/
structure AttemptRegion (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (rs : Fin S.N → ℝ)
    (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (Bcut Y ε LF radius : ℝ) (nUp nDown nBis : ℕ) : Prop where
  cover : Bcut ≤ Y
  radius_pos : 0 < radius
  lip_nonneg : 0 ≤ LF
  domain : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i,
    S.Dom (respFun S d nUp nDown nBis r v i)
  bounds : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i c,
    |resp r v i c| ≤ Y ∧ |respFun S d nUp nDown nBis r v i c| ≤ Y ∧
      ∀ j, |(S.blockStep r v i (resp r v i)).2 j| ≤ Y ∧
        |(S.blockStep r v i (respFun S d nUp nDown nBis r v i)).2 j| ≤ Y
  close : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i,
    ∑ c with S.blk c = i, |respFun S d nUp nDown nBis r v i c - resp r v i c| ≤ ε
  lip : ∀ r, S.Dom r → (∀ c, |r c - rs c| ≤ radius) →
    ∀ δ', (∀ c, |r c - rs c| ≤ δ') → ∀ c, |S.F r c - S.F rs c| ≤ LF * δ'

end BlockFlow.Algo

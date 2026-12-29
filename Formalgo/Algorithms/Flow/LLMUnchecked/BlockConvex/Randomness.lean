import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Tape
import BlockFlow.Ipm.Nonlinear.Tape.Installed.TotalBound

set_option linter.all false

/-! # Fair bits for the complete solver, including adaptive retries -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Ipm.Nonlinear

/-- For a fixed risk exponent, the same constants apply to every graph.
The extra factor is two when each block contains at least one load.
If the input declares more blocks than edges it pays for the longer
block indices used by the sampler. -/
theorem blockRandomBits (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
        (h : Valid I f₀ L ε δ),
      let k : ℝ := ↑(max 1 I.arity)
      let b := Gen.scaleBits (max 2 (I.R f₀ L ε δ))
      let w : ℕ := if I.K ≤ I.m then 1 else Gen.scaleBits I.K
      (bitBudget h a : ℝ) ≤ C * I.m * k * (L / Real.sqrt ε) * (w+1 : ℝ) * (b+1 : ℝ)^p := by
  obtain ⟨C,hC,p,hp⟩ := Tape.Installed.installedBudget_nearlinear a
  refine ⟨C,hC,p,?_⟩
  intro I f₀ L ε δ h
  by_cases hm : 1 ≤ I.m
  · rw [bitBudget, dif_pos hm]
    exact hp (h.problem hm)
  · have he : I.m = 0 := by omega
    simp [bitBudget, he]

end Formalgo.Algorithms.BlockConvexFlow

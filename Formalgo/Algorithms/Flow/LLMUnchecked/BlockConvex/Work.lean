import BlockFlow.Ipm.Nonlinear.Tape.Installed.Record
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Law
import BlockFlow.Ipm.Nonlinear.Raw.Price

set_option linter.all false

/-! # Work of the block-response subroutine

The allocations cover all retries even on aborted paths. The scalar
price includes the rounded ellipsoid iterations, the selected block
map, and a local gradient call of cost T at each probe. The H operation
must fit the common precision allowance. This accounts for local solves
only. It excludes constructing the data, sampling and driver overhead.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Ipm.Nonlinear.Raw Ipm.Nonlinear.Tape

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

/-- Charge the hard block cap of each recorded trial at the uniform
price proved in `BlockFlow.Ipm.Nonlinear.Raw.priced_response`. -/
noncomputable def withResponseBudget (h : Valid I f₀ L ε δ) (a T : ℕ) :
    PMF (ℕ × Option (Ipm.Driver.ExitResult I)) :=
  if hm : 1 ≤ I.m then
    let d := h.problem hm
    (Installed.logged (Installed.source d a)).map fun z =>
      (responseCount d a T z.1, z.2.map (I.restore f₀))
  else PMF.pure (0, some ⟨f₀, 0⟩)

/-- For a fixed risk exponent the constant is independent of the
instance, the accuracy and the gradient price. The second marginal
is precisely the flow-and-prices law from `blockConvexFlow`. -/
theorem blockResponseWork (a : ℕ) :
    ∃ C : ℝ, ∀ {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
        (h : Valid I f₀ L ε δ) (T : ℕ),
      let k : ℝ := ↑(max 1 I.arity)
      let b := Gen.scaleBits (max 2 (I.R f₀ L ε δ))
      (withResponseBudget h a T).map Prod.snd = solve h a ∧
      ∀ z ∈ (withResponseBudget h a T).support,
        (z.1 : ℝ) ≤ C * I.m * (L / Real.sqrt ε) * k^2 * (k^2 + T) * (b : ℝ)^29 := by
  refine ⟨Ipm.Nonlinear.Work.priceFactor a, ?_⟩
  intro I f₀ L ε δ h T
  by_cases hm : 1 ≤ I.m
  · simp only [withResponseBudget, solve, dif_pos hm]
    constructor
    · rw [← Installed.logged_eq, PMF.map_comp, PMF.map_comp]
      rfl
    · intro z hz
      rw [PMF.support_map] at hz
      obtain ⟨⟨l,out⟩, _, rfl⟩ := hz
      exact responseCount_le (h.problem hm) a T l
  · have he : I.m = 0 := by omega
    simp [withResponseBudget, solve, he, PMF.pure_map]

end Formalgo.Algorithms.BlockConvexFlow

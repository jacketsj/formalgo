import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Spec
import BlockFlow.Ipm.Nonlinear.Certified

set_option linter.all false

/-! # Restore an adaptive solve on the original graph
The component reduction and empty edge case apply unchanged to
every backend for the connected driver, including stored trials.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.Restored
open BlockFlow BlockFlow.Ipm.Driver

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
  (h : Valid I f₀ L ε δ) (a : ℕ)
  (backend : ∀ hm, (h.problem hm).Backend a)

noncomputable def solve (backend : ∀ hm, (h.problem hm).Backend a) :
    PMF (Option (ExitResult I)) :=
  if hm : 1 ≤ I.m then
    ((h.problem hm).solve (backend hm)).map (Option.map (I.restore f₀))
  else PMF.pure (some ⟨f₀,0⟩)

theorem failure :
    solve h a backend none ≤ ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) := by
  unfold solve
  split
  next hm =>
    rw [map_none,← PMF.toOuterMeasure_apply_singleton]
    refine le_trans (((h.problem hm).solve (backend hm)).toOuterMeasure.mono ?_)
      ((h.problem hm).solve_certified_almost (backend hm))
    rintro y (rfl : y = none) ⟨_,he,_⟩
    cases he
  · simp

theorem certified {out} (ho : some out ∈ (solve h a backend).support) :
    I.Certified ε δ out.flow out.price := by
  unfold solve at ho
  split at ho
  next hm =>
    rw [PMF.support_map] at ho
    obtain ⟨_ | r,hr,he⟩ := ho
    · contradiction
    cases Option.some.inj he
    exact BlockInstance.restore_certified h.start ((h.problem hm).solve_certified (backend hm) hr)
  next hm =>
    simp only [PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at ho
    subst out
    exact BlockInstance.empty_certified h.start hm h.relative.1 h.additive

end Formalgo.Algorithms.BlockConvexFlow.Restored

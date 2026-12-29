import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Application
import BlockFlow.Applications.Energy

set_option linter.all false

/-! # Overlapping powers of weighted group loads -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow BlockFlow.Applications

variable {n m J K r : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (W : Weights P r) {p : ℕ}

theorem validPowers (hp : 1 ≤ p) :
    Valid (W.problem N p) x.start p ε δ :=
  ⟨x.interior, W.smooth N hp, x.relative, x.additive⟩

/-- Rows may overlap within a block. The weights are nonnegative
and applied before taking the power. -/
theorem weightedPowers (hp : 1 ≤ p) (a : ℕ) :
    Optimizes N (W.energy N p) ε δ a (flows (validPowers x W hp) a) := by
  refine ⟨failure_le (validPowers x W hp) a, ?_⟩
  intro f hf
  obtain ⟨_,h⟩ := flows_certified (validPowers x W hp) a hf
  exact ⟨h.1, (W.compare N hp x.relative.1.le h).2⟩

end Formalgo.Algorithms.BlockConvexFlow

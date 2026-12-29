import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Powers
import BlockFlow.Applications.EdgeCosts

set_option linter.all false

/-! # Separable edge objectives -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow BlockFlow.Applications

variable {n m : ℕ} {N : Network n m} {ε δ : ℝ}
    (x : Request N ε δ) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)

/-- Linear cost on the original flow, including the lower bounds. -/
theorem linearCost (a : ℕ) :
    Optimizes N (fun f => ∑ e, w e * f e) ε δ a
      (flows (validPowers x (diagonal w hw) (p := 1) le_rfl) a) := by
  have h := validPowers x (diagonal w hw) (p := 1) le_rfl
  refine ⟨failure_le h a, ?_⟩
  intro f hf
  obtain ⟨_,hc⟩ := flows_certified h a hf
  exact ⟨hc.1, (linear_cost N w hw x.relative.1.le hc).2⟩

/-- Each contribution is the square of the weighted flow above
the lower bound. -/
theorem quadraticCost (a : ℕ) :
    Optimizes N (fun f => ∑ e, (w e * (f e - N.lower e)) ^ 2) ε δ a
      (flows (validPowers x (diagonal w hw) (p := 2) (by decide)) a) := by
  have h := validPowers x (diagonal w hw) (p := 2) (by decide)
  refine ⟨failure_le h a, ?_⟩
  intro f hf
  obtain ⟨_,hc⟩ := flows_certified h a hf
  exact ⟨hc.1, (quadratic_cost N w hw x.relative.1.le hc).2⟩

end Formalgo.Algorithms.BlockConvexFlow

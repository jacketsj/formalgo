import BlockFlow.Applications.Circuit.Aggregate
import BlockFlow.Applications.Circuit.Reverse.Gradient

/-! # The aggregated circuit evaluates the actual block objective

Agreement as functions on the full real load space also identifies
their derivative functions. At a positive input, the existing
reverse-mode service therefore returns precisely the block solver's
objective and gradient; no summation of separately returned dense
gradient arrays is necessary.
-/
namespace BlockFlow.Applications.Circuit

open Gen.Curvature BlockFlow.Spec

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
  (C : ∀ B, BlockCost P.block B)

/-- Extensional equality at all real inputs, including zero. -/
theorem aggregate_totalCost : (aggregate C).cost = (problem P N C).totalCost :=
  aggregate_cost C

theorem aggregate_objective (f : Fin m → ℝ) :
    (aggregate C).cost (P.load N f) = (problem P N C).objective f :=
  congrFun (aggregate_totalCost P N C) (P.load N f)

theorem aggregate_gradient (x : Fin J → ℝ) :
    costGrad (aggregate C).cost x = costGrad (problem P N C).totalCost x := by
  rw [aggregate_totalCost P N C]
  rfl

/-- The shared reverse service computes the value and all gradient
coordinates of the exact block cost function in one pair of passes. -/
theorem aggregate_valueGradient (x : Fin J → ℝ) (hx : x ∈ posOrthant) :
    let y := evalExact (Reverse.valueGradientM (aggregate C) id x)
    y.1 = (problem P N C).totalCost x ∧
      ∀ j : Fin J, y.2[j.val] = costGrad (problem P N C).totalCost x j := by
  obtain ⟨hv,hg⟩ := Reverse.valueGradientM_correct (aggregate C) (aggregate_safe C) hx
  exact ⟨hv.trans (congrFun (aggregate_totalCost P N C) x), fun j =>
    (hg j).trans (congrFun (aggregate_gradient P N C x) j)⟩

end BlockFlow.Applications.Circuit

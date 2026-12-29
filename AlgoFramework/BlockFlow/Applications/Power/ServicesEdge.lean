import BlockFlow.Applications.Power.Services
import BlockFlow.Applications.EdgeCosts

/-! # Linear and quadratic diagonal edge services

Each edge contributes one weighted-power row in a singleton
block. The same local arithmetic specializes to p=1 and p=2,
with a constant callback allowance independent of graph size.
-/
namespace BlockFlow.Applications.Power.Services
open BlockFlow.Ipm.Nonlinear.Adaptive Finset

variable {n m : Nat} (N : Network n m) (w : Fin m→ℝ) (hw : ∀ e,0 ≤ w e)

-- Sketch: Each declared block's original membership filter is
-- the singleton containing its own edge, hence each width is at
-- most one (also when the graph has no edges).
theorem diagonal_arity (p : Nat) :
    ((diagonal w hw).problem N p).arity ≤ 1 := by
  unfold BlockInstance.arity
  apply Finset.sup_le
  intro B _
  let e : Fin m := B
  change (univ.filter fun j : Fin m=>j=e).card ≤ 1
  have he : (univ.filter fun j : Fin m=>j=e)=({e}:Finset (Fin m)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
  rw [he,card_singleton]


/-- Actual adaptive linear edge-cost services. -/
def linearCosts : Costs ((diagonal w hw).problem N 1) := costs (diagonal w hw) N 1

/-- Actual adaptive quadratic edge-cost services. -/
def quadraticCosts : Costs ((diagonal w hw).problem N 2) := costs (diagonal w hw) N 2

theorem linearCosts_priced (hCost : Nat) : (linearCosts N w hw).Priced hCost 72 := by
  exact costs_priced_of_arity (diagonal w hw) N 1 hCost 1 (diagonal_arity N w hw 1)

theorem quadraticCosts_priced (hCost : Nat) : (quadraticCosts N w hw).Priced hCost 82 := by
  exact costs_priced_of_arity (diagonal w hw) N 2 hCost 1 (diagonal_arity N w hw 2)

end BlockFlow.Applications.Power.Services

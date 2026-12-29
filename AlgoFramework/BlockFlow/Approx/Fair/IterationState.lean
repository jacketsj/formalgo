import BlockFlow.Approx.Fair.CutUpdate
import BlockFlow.Approx.Fair.FlowUpdate
import BlockFlow.Gen.Geometric

/-!
# State and invariant of the outer fair-cut iteration

Li and Li, *A Simple and Fast Algorithm for Fair Cuts*, §2, with the
fixed-family accuracy rows of D26. The iteration tracks the accumulated
flow and the total requested terminal demand separately. Their discrepancy
is certified against the original cut family and grows by at most η per
augmentation. Every round contracts the residual of the current cut.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

/-- State of the outer residual iteration. -/
structure IterationState (n m : ℕ) where
  cut : Finset (Fin n)
  flow : Fin m → ℝ
  value : ℝ
  count : ℕ

namespace IterationState

/-- Start with the singleton source cut and zero flow and demand. -/
def initial (s : Fin n) : IterationState n m := ⟨{s}, fun _ => 0, 0, 0⟩

variable (G : Digraph n m) (c : Fin m → ℝ) (θ : ℝ)

/-- Current residual box using the frozen crossing edges. -/
noncomputable def box (a : IterationState n m) : Box m := residualBox G c a.flow a.cut θ

/-- Residual capacity leaving the current cut. -/
noncomputable def remaining (a : IterationState n m) : ℝ := residual G (a.box G c θ) a.cut

/-- Update the cut or augment the flow, consuming one residual primitive call.
Only a flow reply contributes to the requested terminal value. -/
noncomputable def advance (a : IterationState n m) : Finset (Fin n) ⊕ (Fin m → ℝ) → IterationState n m
  | .inl X => { a with cut := uncross G (a.box G c θ) a.cut X, count := a.count + 1 }
  | .inr h => { a with flow := fun e => a.flow e + h e,
                       value := a.value + a.remaining G c θ / 2, count := a.count + 1 }

end IterationState

variable (G : Digraph n m) (c : Fin m → ℝ) (cuts : List (Finset (Fin n)))
    (s t : Fin n) (θ η : ℝ)

/-- Invariant at every genuine step, with error charged by the actual call count. -/
structure IterationInv (a : IterationState n m) : Prop where
  source : s ∈ a.cut
  sink : t ∉ a.cut
  feasible : ∀ e, |a.flow e| ≤ c e
  value_nonneg : 0 ≤ a.value
  accurate : ∀ C ∈ cuts, Accurate G (target s t a.value) a.flow c C ((a.count : ℝ) * η)
  remaining_le : a.remaining G c θ ≤ (3 / 4 : ℝ) ^ a.count * ∑ e, c e

/-- Result available to the exact-conservation correction after at most N calls. -/
structure IterationSuccess (N : ℕ) (a : IterationState n m) : Prop where
  source : s ∈ a.cut
  sink : t ∉ a.cut
  feasible : ∀ e, |a.flow e| ≤ c e
  saturated : ∀ e, (G.tail e ∈ a.cut → G.head e ∉ a.cut → (1 - θ) * c e ≤ a.flow e) ∧
    (G.head e ∈ a.cut → G.tail e ∉ a.cut → (1 - θ) * c e ≤ -a.flow e)
  accurate : ∀ C ∈ cuts, Accurate G (target s t a.value) a.flow c C ((N : ℝ) * η)
  count_le : a.count ≤ N
  value_nonneg : 0 ≤ a.value

/-- Four calls reduce the residual by at least one half. The number of batches
is the dyadic count to reach θδ, where δ is a lower bound on positive capacity. -/
noncomputable def iterationBudget (c : Fin m → ℝ) (θ δ : ℝ) : ℕ :=
  4 * halvingsFor (∑ e, c e) (θ * δ)

end BlockFlow.Approx.Fair

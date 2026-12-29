import BlockFlow.Impl.Fair.InterfaceAt
import BlockFlow.Impl.Fair.IterationCorrect

/-!
# Bounded fair iteration at its assigned accuracy

The residual iteration never changes its supplied accuracy. Its
actual method therefore agrees exactly with the mathematical
extension at that accuracy. Apply the existing outer proof without
requiring the opaque routine to solve arbitrarily smaller accuracies.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
variable (cuts : List (Finset (Fin n))) (s t : Fin n) (θ η : ℝ)
variable (call : RouteCall ℝ n m)

-- Sketch: The single directed call in a step uses the fixed η.
theorem stepM_extendAt (a : IterationData ℝ n m) :
    stepM G c s t θ η (call.extendAt G cuts η) a = stepM G c s t θ η call a := by
  simp only [stepM, RouteCall.extendAt_apply]

-- Sketch: Every recursive call uses the unchanged η.
theorem iterateM_extendAt (N : ℕ) (a : IterationData ℝ n m) :
    iterateM G c s t θ η (call.extendAt G cuts η) N a = iterateM G c s t θ η call N a := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih =>
    simp only [iterateM, stepM_extendAt]
    congr 1
    funext out
    cases out with
    | none => rfl
    | some r =>
      cases r with
      | inl _ => rfl
      | inr d => exact ih d

-- Sketch: Initial preparation is identical. The subsequent iterations
-- use the fixed-accuracy equality throughout.
theorem iterationM_extendAt (N : ℕ) :
    iterationM G c s t θ η (call.extendAt G cuts η) N = iterationM G c s t θ η call N := by
  simp only [iterationM, iterateM_extendAt]

-- Sketch: Apply the proven iteration guarantee to the mathematical
-- extension, then replace its method by the actual fixed-accuracy one.
theorem iterationM_correctAt (hcall : call.CorrectAt G cuts η) {δ : ℝ} {N : ℕ}
    (hst : s ≠ t) (hc : ∀ e, 0 ≤ c e)
    (hδ : 0 < δ) (hgap : ∀ e, 0 < c e → δ ≤ c e)
    (hθ : 0 < θ) (hη : 0 < η) (hη1 : η ≤ 1) (hθ' : η ≤ θ / 4)
    (hN : iterationBudget c θ δ ≤ N) :
    ∃ d, evalExact (iterationM G c s t θ η call N) = some d ∧
      IterationSuccess G c cuts s t θ η N d.model := by
  have h := iterationM_correct G c cuts s t θ η (call.extendAt G cuts η)
    (RouteCall.extendAt_correct hcall) hst hc hδ hgap hθ hη hη1 hθ' hN
  rwa [iterationM_extendAt] at h

end BlockFlow.Impl.Fair

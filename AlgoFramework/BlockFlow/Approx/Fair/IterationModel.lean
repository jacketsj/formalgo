import BlockFlow.Approx.Fair.IterationStop
import Engine.Duration

/-!
# Relational model of the outer residual iteration

A legal step consumes one residual primitive reply according to D26.
The caller's stopping rule is geometric exhaustion or vanishing
residual. This model permits any solver satisfying the primitive reply
contract, and its duration counts primitive calls.
-/

namespace BlockFlow.Approx.Fair

open Engine

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (cuts : List (Finset (Fin n))) (s t : Fin n) (θ η : ℝ) (N : ℕ)

/-- Each legal step uses a certified cut or augmentation, while budget and
positive-residual guard both hold. -/
def iterationModel : Dynamics (IterationState n m) (IterationState n m) where
  step a b := iterationMore G c θ N a ∧
    ∃ r, Reply G c cuts (a.box G c θ) a.cut s t (a.remaining G c θ / 2) η r ∧
      b = a.advance G c θ r
  returns a b := ¬ iterationMore G c θ N a ∧ b = a

-- Sketch: Every advance increases the call counter by one.
theorem iterationModel_count {a b : IterationState n m}
    (h : (iterationModel G c cuts s t θ η N).step a b) : b.count = a.count + 1 := by
  obtain ⟨_, r, _, rfl⟩ := h
  cases r <;> rfl

-- Sketch: The step guard allows one call only if the budget has room for it.
-- Rank N minus the number of completed calls therefore strictly decreases.
theorem iterationModel_duration : (iterationModel G c cuts s t θ η N).Duration
    (fun a => N - a.count) := by
  apply Dynamics.byRank
  intro a b h
  have hlt := h.1.1
  rw [iterationModel_count G c cuts s t θ η N h]
  omega

-- Sketch: Transport the invariant and the call bound along all legal
-- transitions, then apply the geometric stopping lemma when the guard fails.
theorem iterationModel_correct {δ : ℝ} (hθ : 0 < θ) (hδ0 : 0 < δ)
    (hδ : ∀ e, 0 < c e → δ ≤ c e) (hη0 : 0 ≤ η) (hη : η ≤ θ / 4)
    (hN : iterationBudget c θ δ ≤ N) : (iterationModel G c cuts s t θ η N).Correct
      (fun a b => IterationInv G c cuts s t θ η a → a.count ≤ N →
        IterationSuccess G c cuts s t θ η N b) := by
  refine (iterationModel G c cuts s t θ η N).byInvariant
    (fun a b => IterationInv G c cuts s t θ η a → a.count ≤ N → IterationSuccess G c cuts s t θ η N b)
    (fun i a => IterationInv G c cuts s t θ η i → i.count ≤ N →
      IterationInv G c cuts s t θ η a ∧ a.count ≤ N) ?_ ?_ ?_
  · intro a ha hn
    exact ⟨ha, hn⟩
  · intro i a b hi hstep hii hin
    obtain ⟨ha, _⟩ := hi hii hin
    have hcount := iterationModel_count G c cuts s t θ η N hstep
    obtain ⟨hmore, r, hr, rfl⟩ := hstep
    exact ⟨ha.advance hη0 hη hr, by have := hmore.1; omega⟩
  · intro i a b hi hret hii hin
    obtain ⟨ha, hn⟩ := hi hii hin
    obtain ⟨hstop, rfl⟩ := hret
    exact ha.finish hθ hδ0 hδ hη0 hN hn hstop

end BlockFlow.Approx.Fair

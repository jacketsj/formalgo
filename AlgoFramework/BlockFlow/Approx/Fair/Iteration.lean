import BlockFlow.Approx.Fair.IterationModel
import BlockFlow.Approx.Fair.Primitive
import Engine.StoppedHistory

/-!
# The outer iteration instantiated with the fixed-row primitive

D26. Use the guarded history in Engine to execute the relational
model, obtaining each reply from the normalized-row MWU primitive.
The explicit call budget yields a return with the saturation and
accuracy needed for the final exact-conservation correction.
-/

namespace BlockFlow.Approx.Fair

open Engine

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (cuts : List (Finset (Fin n))) (s t : Fin n) (θ η : ℝ)

/-- Make a residual primitive call for half the current residual. -/
noncomputable def iterationNext (a : IterationState n m) : IterationState n m :=
  a.advance G c θ (primitive G c cuts (a.box G c θ) a.cut s t (a.remaining G c θ / 2) η)

-- Sketch: The call guard makes the target strictly positive, and the invariant
-- supplies feasibility of the box. The primitive's established contract is
-- therefore a valid transition of the relational model.
theorem iterationNext_step {N : ℕ} {a : IterationState n m}
    (ha : IterationInv G c cuts s t θ η a) (hmore : iterationMore G c θ N a)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (iterationModel G c cuts s t θ η N).step a (iterationNext G c cuts s t θ η a) := by
  have hτ : 0 < a.remaining G c θ / 2 := div_pos hmore.2 (by norm_num)
  have hu := residualBox_valid G ha.feasible a.cut θ
  exact ⟨hmore, _, primitive_correct G cuts a.cut hu s t hτ hη0 hη1, rfl⟩

/-- Run the guarded history for at most N genuine residual calls. -/
noncomputable def iteration (N : ℕ) : IterationState n m := by
  classical
  exact History.runWhile (iterationMore G c θ N) (iterationNext G c cuts s t θ η)
    (.initial s) N

-- Sketch: The guarded history's invariant tracks both validity and a reachable
-- model state with call count equal to its number of genuine steps. Its deadline
-- predicate is forced by the count guard. Apply model correctness at the returned
-- state, discharged by the initially valid zero flow.
theorem iteration_correct {δ : ℝ} {N : ℕ} (hst : s ≠ t) (hc : ∀ e, 0 ≤ c e)
    (hθ : 0 < θ) (hδ0 : 0 < δ) (hδ : ∀ e, 0 < c e → δ ≤ c e)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hη : η ≤ θ / 4)
    (hN : iterationBudget c θ δ ≤ N) :
    IterationSuccess G c cuts s t θ η N (iteration G c cuts s t θ η N) := by
  classical
  let a := iterationModel G c cuts s t θ η N
  let init : IterationState n m := .initial s
  have hi : IterationInv G c cuts s t θ η init := IterationInv.initial hc hst
  let P (k : ℕ) (x : IterationState n m) : Prop :=
    IterationInv G c cuts s t θ η x ∧ x.count = k ∧ a.Reach init x
  have hstart : P 0 init := ⟨hi, rfl, .refl⟩
  have hmove (k : ℕ) (_ : k < N) (x : IterationState n m) (hx : P k x)
      (active : iterationMore G c θ N x) : P (k + 1) (iterationNext G c cuts s t θ η x) := by
    have hstep := iterationNext_step G c cuts s t θ η hx.1 active hη0 hη1
    have hcount := iterationModel_count G c cuts s t θ η N hstep
    refine ⟨?_, by rw [hcount, hx.2.1], hx.2.2.tail hstep⟩
    obtain ⟨_, r, hr, he⟩ := hstep
    rw [he]
    exact hx.1.advance hη0.le hη hr
  have hfinish (x : IterationState n m) (hx : P N x) : ¬ iterationMore G c θ N x := by
    intro active
    exact (Nat.lt_irrefl N) (hx.2.1 ▸ active.1)
  have hrun := History.runWhile_deadline (iterationMore G c θ N)
    (iterationNext G c cuts s t θ η) init N P hstart hmove hfinish
  change ¬ iterationMore G c θ N (iteration G c cuts s t θ η N) ∧
    ∃ k ≤ N, P k (iteration G c cuts s t θ η N) at hrun
  obtain ⟨hstop, k, hk, hx⟩ := hrun
  have hcorrect := iterationModel_correct G c cuts s t θ η N hθ hδ0 hδ hη0.le hη hN
  exact hcorrect hx.2.2 ⟨hstop, rfl⟩ hi (Nat.zero_le N)

end BlockFlow.Approx.Fair

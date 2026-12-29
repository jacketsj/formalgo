import BlockFlow.Impl.CMGGame.RoundedRoundEval
import BlockFlow.Impl.CMGGame.Game

/-!
# Bounded rounded game on the original sign tape

The represented run consumes at most the same public T draws.
Each unbalanced step uses the rounded selector and greedy matching,
and the exact representation observes the rounded reference process.
-/

namespace BlockFlow.Impl.CMGGame

open Engine Engine.Stochastic BlockFlow.Spec BlockFlow.Approx Finset

section Run

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)
variable (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
variable (round : V → Method (OpRet V) V) (p : Prepared V n) (call : FairCall V n m)

/-- Replay a bounded sign tape. Both the tape length and the explicit
fuel bound total work, even for arbitrary scalar and fair replies. -/
def roundedRunM : ℕ → List (Fin n → Bool) → State V n m → Method (OpRet V) (Option (State V n m))
  | 0, _, s => pure (some s)
  | _ + 1, [], s => pure (some s)
  | fuel + 1, σ :: xs, s => do
    let bal ← balancedM p s.removedBit
    if bal then pure (some s)
    else
      let next ← roundedRoundM G c parent φ ε round p call s σ
      match next with
      | none => pure none
      | some t => roundedRunM fuel xs t


end Run

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}

-- Sketch: Exact represented balance agrees with the mathematical
-- stop test. Fuel enforces the count bound, so the running branch
-- uses the rounded replay and exact greedy-round linkage.
theorem roundedRunM_eval (r : ℝ → Method (OpRet ℝ) ℝ) {p : Prepared ℝ n} (hp : p.Rep C)
    (q : CMGPrepared C) (parent : Fin n → Bool) (hparent : ∀ v, parent v = decide (v ∈ C.A))
    (call : FairCall ℝ n m) (oracle : CMGFairOracle C) (hcall : call.Refines C oracle)
    (fuel : ℕ) (xs : List (Fin n → Bool)) (s : State ℝ n m) (t : CMGSparseState C)
    (hs : s.Rep t) (hbudget : s.count + fuel = C.T) :
    ∃ u, evalExact (roundedRunM G c parent C.φ C.ε r p call fuel xs s) = some u ∧
      u.Rep ((cmgRoundedProcess (fun x => evalExact (r x)) C q (cmgGreedyScalarReply C q oracle)).run xs t) := by
  induction fuel generalizing xs s t with
  | zero =>
    have hct : C.T ≤ t.count := by rw [← hs.count]; omega
    refine ⟨s, rfl, ?_⟩
    cases xs with
    | nil => exact hs
    | cons σ xs =>
      rw [Process.run, show (cmgRoundedProcess (fun x => evalExact (r x)) C q (cmgGreedyScalarReply C q oracle)).stop t = true by simp [cmgRoundedProcess, hct], if_pos rfl]
      exact hs
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨s, rfl, hs⟩
    | cons σ xs =>
      have hb := balancedM_eval hp t.removed s.removedBit hs.removed
      by_cases hbal : C.balanced t.removed
      · refine ⟨s, ?_, ?_⟩
        · unfold roundedRunM
          rw [evalExact_bind, hb]
          simp [hbal, evalExact_pure]
        · rw [Process.run, show (cmgRoundedProcess (fun x => evalExact (r x)) C q (cmgGreedyScalarReply C q oracle)).stop t = true by simp [cmgRoundedProcess, hbal], if_pos rfl]
          exact hs
      · let z := cmgRoundedScalar (fun x => evalExact (r x)) C t σ
        let reply := cmgGreedyScalarReply C q oracle t.removed z t.removed_sub hbal
        have htc : t.count < C.T := by rw [← hs.count]; omega
        obtain ⟨next, he, hr⟩ := roundedRoundM_eval r hp hs q parent hparent call oracle hcall σ hbal htc
        have hnext : next.Rep (t.advance reply) := hr
        have hc : next.count + fuel = C.T := by
          rw [hnext.count]
          change t.count + 1 + fuel = C.T
          rw [← hs.count]
          omega
        obtain ⟨u, hu, hur⟩ := ih xs next (t.advance reply) hnext hc
        refine ⟨u, ?_, ?_⟩
        · unfold roundedRunM
          rw [evalExact_bind, hb]
          simp only [hbal, decide_false, Bool.false_eq_true, if_false, evalExact_bind, he]
          exact hu
        · rw [Process.run, show (cmgRoundedProcess (fun x => evalExact (r x)) C q (cmgGreedyScalarReply C q oracle)).stop t = false by simp [cmgRoundedProcess, hbal, not_le.mpr htc], if_neg (by decide : false ≠ true)]
          change u.Rep ((cmgRoundedProcess (fun x => evalExact (r x)) C q (cmgGreedyScalarReply C q oracle)).run xs (cmgRoundedStep (fun x => evalExact (r x)) C q (cmgGreedyScalarReply C q oracle) t σ))
          rw [cmgRoundedStep_eq _ C q _ t σ hbal]
          exact hur


end BlockFlow.Impl.CMGGame

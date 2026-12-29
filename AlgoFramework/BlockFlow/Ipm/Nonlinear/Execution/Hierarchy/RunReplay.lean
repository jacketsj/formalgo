import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.RoundReplay
import BlockFlow.Impl.CMGGame.RoundedRun

/-!
# Pointwise replay of the complete rounded game

Maintain record bounds and the remaining public round counter
through the deterministic game. Both versions use the same balanced
stop, cut and fair response on every tape, including unsuccessful
outcomes of the approximate hierarchy construction.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Impl.CMGGame

variable {n m : ℕ}

-- Sketch: Exact evaluation follows one of the paths quantified by
-- the all-reply postcondition.
theorem evalExact_ensures {A : Type} {p : Method (OpRet ℝ) A} {P : A → Prop}
    (h : p.Ensures P) : P (evalExact p) := by
  induction p with
  | done a => exact h
  | call q k ih => exact ih (evalOp q) (h (evalOp q))

-- Sketch: The replay range fits the bracket at each visited count.
-- Identical round results have the same next sparse state and count;
-- the total record range lemma supplies the induction invariant.
theorem roundedRunM_roundM (G : Digraph n m) (c : Fin m → ℝ)
    (parent : Fin n → Bool) (φ ε : ℝ) (p : Prepared ℝ n) (call : FairCall ℝ n m)
    (fuel : ℕ) (tape : List (Fin n → Bool)) (s : State ℝ n m)
    (T b D : ℕ) (M : ℝ) (hD : 0 < D) (hM : 0 ≤ M)
    (hs : RecordRange M s) (hcount : s.count + fuel ≤ T)
    (hdeg : ∀ u, 0 ≤ p.weights.actual u ∧ p.weights.actual u ≤ M)
    (hd : ∀ u, 1 ≤ p.weights.padded u)
    (hb : (D:ℝ)*(2+2*((m+2*n:ℕ):ℝ)*M)^T ≤ 2^b) :
    evalExact (roundedRunM G c parent φ ε (roundM b D) p call fuel tape s) =
      evalExact (roundedRunM G c parent φ ε (fun x => pure (gridFloorReal D x)) p call fuel tape s) := by
  induction fuel generalizing tape s with
  | zero => rfl
  | succ fuel ih =>
    cases tape with
    | nil => rfl
    | cons σ tape =>
      have hcount' : s.count ≤ T := by omega
      have hsize : (D:ℝ)*(2+2*((m+2*n:ℕ):ℝ)*M)^s.count ≤ 2^b :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [show 0 ≤ 2*((m+2*n:ℕ):ℝ)*M by positivity]) hcount') (by positivity)).trans hb
      unfold roundedRunM
      simp only [evalExact_bind]
      split
      · rfl
      · simp only [evalExact_bind]
        rw [roundedRoundM_roundM G c parent φ ε p call s σ b D M hD hM hs hd hsize]
        cases hnext : evalExact (roundedRoundM G c parent φ ε (fun x => pure (gridFloorReal D x)) p call s σ) with
        | none => rfl
        | some t =>
          have ht := roundedRoundM_recordRange G c parent φ ε p call s σ _ M hM hs hdeg t hnext
          have hct := evalExact_ensures
            (roundedRoundM_count G c parent φ ε (fun x => pure (gridFloorReal D x)) p call s σ)
          have hct' : t.count = s.count+1 := by
            apply hct t
            simp [hnext]
          exact ih tape t ht (by omega)

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy

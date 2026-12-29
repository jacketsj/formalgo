import BlockFlow.Ipm.Nonlinear.Tape.Installed.Hierarchy
import Engine.Allowance

/-!
# Preserve scalar requests during deterministic hierarchy replay

The sign channel is supplied by the existing indexed bit decoder.
Scalar requests remain actual opaque requests. The interpreter
threads the consumed cursor through precisely the chosen replies,
with a joint allowance for arithmetic and all consumed digits.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Gen BinaryReplay BlockFlow.Impl

/-- Lower scalar/sign methods to ordinary scalar requests on a
supplied deterministic tape. Sign requests consume their local table
slice even if the game later terminates early. -/
def replayM {V A : Type} (xs : List ℕ) : Method (Level.Ret V) A → ℕ →
    Method (OpRet V) (A × ℕ)
  | .done out, i => pure (out,i)
  | .call (.scalar q) next, i => do
    let answer ← Method.ask (R := OpRet V) q
    replayM xs (next answer) i
  | .call (.signs n t) next, i =>
    let table := run xs (signTape Tape.bitDraw n t) i
    replayM xs (next table.1) table.2

-- Sketch: Exact interpretation follows the same scalar answer as
-- bitReduction. For a sign query, run_bind executes the same local
-- table and threads exactly its resulting cursor into the continuation.
theorem replayM_eval {A : Type} (xs : List ℕ) (p : Method (Level.Ret ℝ) A) (i : ℕ) :
    evalExact (replayM xs p i) = run xs (p.link Tape.Installed.bitReduction) i := by
  induction p generalizing i with
  | done out => rfl
  | call q next ih =>
    cases q with
    | scalar q =>
      simp only [replayM,Method.link,Tape.Installed.bitReduction,run_bind,evalExact_bind,
        evalExact_ask,evalOp,run]
      exact ih _ _
    | signs n t =>
      simp only [replayM,Method.link,Tape.Installed.bitReduction]
      change _ = run xs (signTape Tape.bitDraw n t >>= fun x => (next x).link Tape.Installed.bitReduction) i
      rw [run_bind]
      exact ih _ _

-- Sketch: The finite sign-table decoder is funded by one digit
-- per table cell. This applies including empty tables and padding.
theorem signCursor_le (xs : List ℕ) (i n t : ℕ) :
    i ≤ (run xs (signTape Tape.bitDraw n t) i).2 ∧
      (run xs (signTape Tape.bitDraw n t) i).2 ≤ i+n*t :=
  run_count xs _ i _ (signTape_within Tape.bitDraw (show Tape.bitDraw.Within (fun _ => 1) 1 from Method.within_ask _ _) n t)

-- Sketch: Carry the original path's charged amount as a witness.
-- A scalar step retains its fee; a sign step advances the cursor
-- by at most its original local table allowance. The remaining
-- continuation uses the updated offset and the original postcondition.
theorem replayM_accounts {V A : Type} (xs : List ℕ) (p : Method (Level.Ret V) A)
    (hCost i : ℕ) {P : A → ℕ → Prop} (h : p.Accounts (Level.queryFee hCost) P) :
    (replayM xs p i).Accounts (opFee hCost)
      (fun out t => i ≤ out.2 ∧ ∃ b, P out.1 b ∧ t+(out.2-i) ≤ b) := by
  induction p generalizing i P with
  | done out => exact ⟨le_rfl,0,h,by simp⟩
  | call q next ih =>
    cases q with
    | scalar q =>
      intro answer
      have hn := ih answer i (P := fun out b => P out (Level.queryFee hCost (.scalar q)+b)) (h answer)
      refine hn.weaken ?_
      intro out t ht
      obtain ⟨hi,b,hp,hb⟩ := ht
      refine ⟨hi,Level.queryFee hCost (.scalar q)+b,hp,?_⟩
      rw [Level.queryFee]
      omega
    | signs n t =>
      let table := run xs (signTape Tape.bitDraw n t) i
      have hi := signCursor_le xs i n t
      have hn := ih table.1 table.2 (P := fun out b => P out (Level.queryFee hCost (.signs n t)+b)) (h table.1)
      refine hn.weaken ?_
      intro out u hu
      obtain ⟨hj,b,hp,hb⟩ := hu
      change i ≤ table.2 ∧ table.2 ≤ i+n*t at hi
      refine ⟨hi.1.trans hj,n*t+b,hp,?_⟩
      omega

-- Sketch: Specialize the charged witness to a public maximum.
-- The resulting postcondition combines actual digit advances and
-- scalar fees, without spending either allowance twice.
theorem replayM_joint {V A : Type} (xs : List ℕ) (p : Method (Level.Ret V) A)
    (hCost i B : ℕ) (h : p.Within (Level.queryFee hCost) B) :
    (replayM xs p i).Accounts (opFee hCost)
      (fun out t => i ≤ out.2 ∧ t+(out.2-i) ≤ B) :=
  (replayM_accounts xs p hCost i h).weaken (fun out t ht => by
    obtain ⟨hi,b,hb,hcost⟩ := ht
    exact ⟨hi,hcost.trans hb⟩)

-- Sketch: Ignoring the nonnegative consumed-digit contribution
-- gives the ordinary scalar allowance required by Method clients.
theorem replayM_within {V A : Type} (xs : List ℕ) (p : Method (Level.Ret V) A)
    (hCost i B : ℕ) (h : p.Within (Level.queryFee hCost) B) :
    (replayM xs p i).Within (opFee hCost) B :=
  (replayM_joint xs p hCost i B h).weaken (fun _ _ ht => by omega)

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy

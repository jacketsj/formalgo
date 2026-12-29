import BlockFlow.Ipm.Nonlinear.Tape.Draw

/-! # Exact cursor positions for the paired draw source

A trial is the decoded contiguous bit slice of its declared
width. Repeated trials use adjacent slices without overlap,
including zero-width and empty tables. Short inputs retain the
same padded semantics as the machine's bit loader.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine BlockFlow.Gen BinaryReplay

-- Sketch: Appending a new table entry reads exactly the next bit.
theorem table_run (xs : List ℕ) (i n : ℕ) :
    run xs (Coin.table bitDraw n) i =
      ((fun j : Fin n => read xs (i + j.val)), i + n) := by
  induction n with
  | zero =>
      apply Prod.ext
      · funext j
        exact Fin.elim0 j
      · rfl
  | succ n ih =>
      rw [Coin.table_succ, Coin.pair, run_bind, ih, run_bind]
      change ((Fin.snocEquiv (fun _ : Fin (n+1) => Fin 2))
        (read xs (i+n), fun j : Fin n => read xs (i+j.val)), i+n+1) = _
      apply Prod.ext
      · change Fin.snoc (α := fun _ : Fin (n+1) => Fin 2)
          (fun j : Fin n => read xs (i+j.val)) (read xs (i+n)) = _
        funext j
        cases j using Fin.lastCases with
        | last => simp
        | cast j => simp
      · omega

def trialAt (xs : List ℕ) (i b K : ℕ) : Trial b K :=
  BitWords.draws K b (fun j => read xs (i + j.val))

def trialsAt (xs : List ℕ) (i b K t : ℕ) : List (Trial b K) :=
  List.ofFn (fun j : Fin t => trialAt xs (i + j.val * trialBits b K) b K)

theorem trialM_run (xs : List ℕ) (i b K : ℕ) :
    run xs (trialM b K) i = (trialAt xs i b K, i + trialBits b K) := by
  rw [trialM,run_map,table_run]
  rfl

-- Sketch: Each recursive continuation starts at the end of the
-- previous fixed-width slice, and the list is in tape order.
theorem trialsM_run (xs : List ℕ) (i b K t : ℕ) :
    run xs (trialsM b K t) i = (trialsAt xs i b K t, i + retryBits b K t) := by
  induction t generalizing i with
  | zero =>
      change ([], i) = (trialsAt xs i b K 0, i + retryBits b K 0)
      simp [trialsAt, retryBits]
  | succ t ih =>
      rw [trialsM,repeatDraw,run_bind,trialM_run]
      change run xs (trialsM b K t >>= fun gs => pure (trialAt xs i b K :: gs))
        (i + trialBits b K) = _
      rw [run_bind,ih]
      change (trialAt xs i b K :: trialsAt xs (i + trialBits b K) b K t,
        i + trialBits b K + retryBits b K t) = _
      apply Prod.ext
      · unfold trialsAt
        rw [List.ofFn_succ]
        simp only [Nat.zero_mul, Nat.add_zero, Fin.val_zero, Fin.val_succ]
        congr 1
        apply congrArg List.ofFn
        funext j
        congr 1
        simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm]
      · unfold retryBits
        rw [Nat.succ_mul]
        omega

theorem guardedTrialsM_run (xs : List ℕ) (i budget b K t : ℕ) :
    run xs (guardedTrialsM budget b K t) i =
      if retryBits b K t ≤ budget then
        (some (trialsAt xs i b K t), i + retryBits b K t)
      else (none,i) := by
  unfold guardedTrialsM
  split
  · rw [run_map,trialsM_run]
  · rfl

end BlockFlow.Ipm.Nonlinear.Tape

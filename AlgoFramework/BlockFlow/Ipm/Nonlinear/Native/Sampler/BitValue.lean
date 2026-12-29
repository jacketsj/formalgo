import BlockFlow.Ipm.Nonlinear.Tape.Cursor

/-!
# Contiguous binary word value of the original replay tape

The numerical sampler consumes the same most-significant-first
words as Tape.trialAt. This fold description supports a streaming
native implementation, including the zero-width case.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Digits
open Engine BlockFlow.Gen BinaryReplay

def pull (xs : List Nat) (i : Nat) : Nat → Nat → Nat
  | 0,a => a
  | k+1,a => pull xs (i+1) k (2*a+(read xs i).val)

-- Sketch: The first digit advances both accumulator and cursor.
-- Every remaining index is the corresponding shifted range index.
theorem pull_fold (xs : List Nat) (i k a : Nat) :
    pull xs i k a=(List.range k).foldl (fun acc j => 2*acc+(read xs (i+j)).val) a := by
  induction k generalizing i a with
  | zero => rfl
  | succ k ih =>
    rw [pull,ih,List.range_succ_eq_map,List.foldl_cons,List.foldl_map]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

-- Sketch: Appending one digit multiplies the old binary value
-- by two and adds the final indexed digit, exactly as the
-- existing equivalence for fixed-width words.
theorem fold_binary (k : Nat) (f : Fin k → Fin 2) :
    (List.finRange k).foldl (fun a j => 2*a+(f j).val) 0 = (BitWords.binary k f).val := by
  induction k with
  | zero =>
    have h := (BitWords.binary 0 f).isLt
    simpa only [List.finRange_zero,List.foldl_nil,pow_zero] using
      (show (0:Nat)=(BitWords.binary 0 f).val by omega)
  | succ k ih =>
    rw [List.finRange_succ_last,List.foldl_append,List.foldl_map,List.foldl_cons,List.foldl_nil,ih]
    change 2*(BitWords.binary k (fun j => f j.castSucc)).val+(f (Fin.last k)).val =
      (f (Fin.last k)).val+2*(BitWords.binary k (fun j => f j.castSucc)).val
    omega

-- Sketch: The bounded indexed fold is the same contiguous range
-- traversal, with no conceptual copy of the tape slice.
theorem pull_binary (xs : List Nat) (i k : Nat) :
    pull xs i k 0 = (BitWords.binary k (fun j => read xs (i+j.val))).val := by
  rw [pull_fold,← fold_binary]
  have h : (List.finRange k).map Fin.val=List.range k := by
    apply List.ext_getElem <;> simp
  rw [← h,List.foldl_map]

-- Sketch: Each paired entry consists of the two successive
-- width-b slices used by the original tape table bijection.
theorem pair_value (xs : List Nat) (i b K : Nat) (j : Fin K) :
    let base := i+j.val*(2*b)
    ((BlockFlow.Ipm.Nonlinear.Tape.trialAt xs i b K j).1.val,
      (BlockFlow.Ipm.Nonlinear.Tape.trialAt xs i b K j).2.val) =
      (pull xs base b 0,pull xs (base+b) b 0) := by
  dsimp only
  rw [pull_binary,pull_binary]
  unfold BlockFlow.Ipm.Nonlinear.Tape.trialAt BitWords.draws BitWords.pairs BitWords.unpack BitWords.group
  apply Prod.ext <;> apply congrArg Fin.val <;> apply congrArg (BitWords.binary b) <;> funext k
  all_goals simp [finProdFinEquiv,finTwoArrowEquiv,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm]
  all_goals congr 2 <;> ring

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Digits

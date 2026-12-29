import BlockFlow.Ipm.Nonlinear.Tape.Cursor
import Engine.SlicedRetrySpec

/-! # Bridge to the installed sliced-retry and bit-word loaders

The machine's retry input has one flat reserved bit segment,
with the same row count and stride as the binary source.
Its existing slice and word decoding recover every trial's
paired draw words exactly.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine BlockFlow.Gen BinaryReplay

/-- Retain the machine payload and reserve its contiguous bit segment. -/
def sliceInput {A : Type} (a : A) (xs : List ℕ) (i b K t : ℕ) :
    SlicedRetry.Input A :=
  (a, t, trialBits b K, BitWords.encode (fun j : Fin (retryBits b K t) => read xs (i + j.val)))

theorem sliceInput_length {A : Type} (a : A) (xs : List ℕ) (i b K t : ℕ) :
    (sliceInput a xs i b K t).2.2.2.length = retryBits b K t := by
  simp [sliceInput, BitWords.encode]

-- Sketch: The machine groups the same consecutive bit positions
-- by the retry index and then by the pair's binary digits.
theorem trial_slice {A : Type} (a : A) (xs : List ℕ) (i b K t : ℕ) (j : Fin t) :
    SlicedRetry.slice (sliceInput a xs i b K t) j.val =
      BitWords.encode (fun l : Fin (trialBits b K) =>
        read xs (i + j.val * trialBits b K + l.val)) := by
  change SlicedRetry.slice (SlicedRetry.data a t (trialBits b K)
    (fun j => read xs (i + j.val))) j.val = _
  rw [SlicedRetry.slice_eq]
  congr 1
  funext l
  simp [BitWords.group, Equiv.arrowCongr_apply, Equiv.curry, finProdFinEquiv,
    Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]

theorem trial_load {A : Type} (a : A) (xs : List ℕ) (i b K t : ℕ) (j : Fin t) :
    BitWords.build (K * 2, b, 2 ^ b, SlicedRetry.slice (sliceInput a xs i b K t) j.val) =
      FixedGrid.Storage.packDraws
        ((List.ofFn (trialAt xs (i + j.val * trialBits b K) b K)).map
          fun q => (q.1.val,q.2.val)) := by
  rw [trial_slice]
  exact BitWords.build_draws K b _

/-- Actual existing bit loader work for one copied trial segment.
The bound charges all output words, including zero-width words. -/
theorem trial_load_work (xs : List ℕ) (b K : ℕ) :
    BitWords.plan.cost (K * 2, b, 2 ^ b, xs) = 2 * trialBits b K + 22 * K + 5 := by
  rw [BitWords.cost]
  unfold BitWords.work
  ring

end BlockFlow.Ipm.Nonlinear.Tape

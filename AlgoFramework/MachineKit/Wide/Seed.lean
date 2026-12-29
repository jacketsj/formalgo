import MachineKit.Wide.Initial
import MachineKit.Wide.PackedBits
import Engine.Wide.BankPlan

/-! # The physical wide-word input encoding

The seed consists of sixteen register words, T tape words, and T
memory words. The bank contains only binary cells. Its dimensions
are public, even when one represented input value is very large.
-/
namespace MachineKit.Wide

open Engine.Wide

/-- Initial value of each logical slot in the unified bank. -/
def seedValue (T : ℕ) (xs : List ℕ) (i : ℕ) : ℕ :=
  if i < 16 then 0 else if i < 16 + T then (initial xs).tape (i - 16) else 0

/-- The raw fixed-block bit encoding of the initial bank. -/
def seed (L T : ℕ) (xs : List ℕ) : List ℕ :=
  packBits L (16 + T + T) (seedValue T xs)

-- Sketch: The packed block count and each block slice give Bank.Rep.
theorem seed_rep (L T : ℕ) (xs : List ℕ) :
    Bank.Rep L (16 + T + T) (seedValue T xs) (seed L T xs) :=
  ⟨packBits_length _ _ _, fun _ hi => packBits_slice _ _ _ hi⟩

-- Sketch: Include every reserved register, tape and memory cell.
theorem seed_length (L T : ℕ) (xs : List ℕ) : (seed L T xs).length = (16 + T + T) * L :=
  (seed_rep L T xs).1

-- Sketch: Every input cell of the physical wide state is binary.
theorem seed_bit (L T : ℕ) (xs : List ℕ) {v : ℕ} (hv : v ∈ seed L T xs) : v ≤ 1 :=
  packBits_bit _ _ _ hv

-- Sketch: Initial registers and memory are zero. The allocated tape
-- inherits the bound on its represented natural values.
theorem seed_value_lt (T : ℕ) (xs : List ℕ) {W : ℕ}
    (hW : 0 < W) (ht : ∀ i, (initial xs).tape i < W) (i : ℕ) :
    seedValue T xs i < W := by
  unfold seedValue
  split
  · exact hW
  · split
    · exact ht _
    · exact hW

-- Sketch: The full input prefix lies within the tape portion.
theorem seed_tape (T : ℕ) (xs : List ℕ) {j : ℕ} (hj : j < T) :
    seedValue T xs (16 + j) = (initial xs).tape j := by
  simp only [seedValue, if_neg (by omega : ¬16 + j < 16),
    if_pos (by omega : 16 + j < 16 + T), Nat.add_sub_cancel_left]

end MachineKit.Wide

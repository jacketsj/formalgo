import MachineKit.Wide.Seed
import MachineKit.Decodes

/-! # Observe the wide bank's output packets

The arena export places the result immediately after the input
packets. The ordinary natural decoder consumes its encoded prefix
from the bit blocks in that tape range.
-/
namespace MachineKit.Wide

open Formalgo Formalgo.Lib.IR Engine.Wide

/-- Read one logical natural from its contiguous block of L bits. -/
def bankRead (L : ℕ) (bank : List ℕ) (slot : ℕ) : ℕ :=
  Bits.decode ((bank.drop (slot * L)).take L)

-- Sketch: Representation identifies the block and its value fits the width.
theorem bankRead_rep {L N : ℕ} {f : ℕ → ℕ} {bank : List ℕ}
    (h : Bank.Rep L N f bank) {i : ℕ} (hi : i < N) (hv : f i < 2 ^ L) :
    bankRead L bank i = f i := by
  rw [bankRead, h.2 i hi, Bits.decode_encode hv]

/-- Interpretation of the arena's physical output stream. Packet payloads
are one logical word after their marker. -/
def bankOutputStream (L inputLength : ℕ) (bank : List ℕ) (j : ℕ) : ℕ :=
  bankRead L bank (16 + (3 + 3 * inputLength + 3 * j + 1))

/-- Decode the output with its ordinary natural code. Its input stream is
read exclusively from the physical final bank. -/
def decodeBank {O : Type} [Code O ℕ] (L inputLength : ℕ) (bank : List ℕ) : O :=
  (Code.decode (α := O) (bankOutputStream L inputLength bank)).1

-- Sketch: Each payload address is inside the tape portion, so applying
-- the fixed-block decoder gives the complete output prefix.
theorem decodeBank_eq {O : Type} [Code O ℕ] [Framed.Decodes O]
    {L T inputLength : ℕ} {bank : List ℕ} {f : ℕ → ℕ}
    (hbank : Bank.Rep L (16 + T + T) f bank) (y : O)
    (hroom : 3 + 3 * (inputLength + (Code.encode (Value := ℕ) y).length) ≤ T)
    (hfit : ∀ v ∈ Code.encode (Value := ℕ) y, v < 2 ^ L)
    (hprefix : ∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
      f (16 + (3 + 3 * inputLength + 3 * j + 1)) = (Code.encode (Value := ℕ) y)[j]) :
    decodeBank L inputLength bank = y := by
  apply Framed.Decodes.decode_prefix
  intro j hj
  change bankRead L bank (16 + (3 + 3 * inputLength + 3 * j + 1)) = _
  have hslot : 16 + (3 + 3 * inputLength + 3 * j + 1) < 16 + T + T := by omega
  rw [bankRead_rep hbank hslot (by rw [hprefix j hj]; exact hfit _ (List.getElem_mem hj)),
    hprefix j hj]

-- Sketch: Match the payload addresses to the final natural state and
-- use its extracted output prefix. Register and memory contents are
-- immaterial to decoding.
theorem decodeBank_tape {O : Type} [Code O ℕ] [Framed.Decodes O]
    {L T inputLength : ℕ} {bank : List ℕ} {f : ℕ → ℕ} {st : NatState}
    (hbank : Bank.Rep L (16 + T + T) f bank) (y : O)
    (hroom : 3 + 3 * (inputLength + (Code.encode (Value := ℕ) y).length) ≤ T)
    (hfit : ∀ v ∈ Code.encode (Value := ℕ) y, v < 2 ^ L)
    (htape : ∀ j < T, f (16 + j) = st.tape j)
    (hprefix : ∀ j (hj : j < (Code.encode (Value := ℕ) y).length),
      st.tape (3 + 3 * inputLength + 3 * j + 1) = (Code.encode (Value := ℕ) y)[j]) :
    decodeBank L inputLength bank = y := by
  apply decodeBank_eq hbank y hroom hfit
  intro j hj
  rw [htape _ (by omega), hprefix j hj]

end MachineKit.Wide

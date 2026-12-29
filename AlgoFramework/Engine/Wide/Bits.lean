import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.List.Basic

/-! # Fixed-width natural arithmetic encoding

Each list has one bit per cell, least significant bit first. The
encoder retains the low `L` bits and pads with zeroes. All later
machine regions return exactly the same width. -/
namespace Engine.Wide.Bits

/-- Encode the low `L` binary digits of a natural number. -/
def encode : Nat → Nat → List Nat
  | 0, _ => []
  | L+1, n => n % 2 :: encode L (n / 2)

/-- Decode little-endian binary digits. -/
def decode : List Nat → Nat
  | [] => 0
  | b::xs => b + 2 * decode xs

-- Sketch: There is exactly one cell for each binary place.
@[simp] theorem length_encode (L n : Nat) : (encode L n).length=L := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih => simp [encode,ih]

-- Sketch: Each generated cell is a remainder modulo two.
theorem mem_encode {L n b : Nat} (h : b ∈ encode L n) : b≤1 := by
  induction L generalizing n with
  | zero => simp [encode] at h
  | succ L ih =>
    rw [encode,List.mem_cons] at h
    rcases h with rfl | hb
    · have ht := Nat.mod_lt n (by decide : 0<2)
      omega
    · exact ih hb

-- Sketch: The width assumption bounds the remaining quotient
-- after removal of the low digit. Euclidean division restores n.
theorem decode_encode {L n : Nat} (h : n<2^L) : decode (encode L n)=n := by
  induction L generalizing n with
  | zero => simp at h; subst n; rfl
  | succ L ih =>
    have hn : n/2<2^L := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).2 (by simpa [pow_succ] using h)
    simp only [encode,decode,ih hn]
    omega

-- Sketch: Each tail has one fewer bit, with value bounded by its
-- positional weight; adding the least significant bit preserves it.
theorem decode_lt {xs : List Nat} (h : ∀ b∈xs,b≤1) : decode xs<2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    have hb := h b (by simp)
    have ht := ih (fun v hv=>h v (by simp [hv]))
    simp only [decode,List.length_cons,pow_succ]
    omega

-- Sketch: The low bit and quotient of a decoded binary list
-- are exactly its head and decoded tail.
theorem encode_decode {xs : List Nat} (h : ∀ b∈xs,b≤1) : encode xs.length (decode xs)=xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb := h b (by simp)
    have ht := ih (fun v hv=>h v (by simp [hv]))
    simp only [decode,List.length_cons,encode]
    rw [show (b+2*decode xs)%2=b by omega,show (b+2*decode xs)/2=decode xs by omega,ht]

end Engine.Wide.Bits

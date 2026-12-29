import Engine.FixedGridEquationBracket
import Engine.WordMetric

/-! Uniform word-code size and work bounds for the finite scalar
response. The machine's input has a fixed number of natural words;
all scalar arithmetic fits polynomially bounded intermediates. -/

namespace Engine.FixedGrid.Equation
open Formalgo Formalgo.Lib.IR MachineKit

@[simp] theorem bracket_code_length (x : BracketInput) :
    (Code.encode (Value := Nat) x).length = 15 := rfl

/-- The bracket numerator envelope has logarithm linear in the input
word metric, irrespective of malformed signed coefficients. -/
theorem autoWork_le_bits (x : BracketInput) {bits : Nat}
    (h : inputMetric x ≤ 2 ^ bits) :
    Control.total autoWork x ≤ 4 * (bits + 1) + (bis x + 1) * (12 * bits + 31) + 32 := by
  let a := (2 : Nat) ^ bits
  have ha : 0 < a := by positivity
  have hS : x.1 ≤ a := (le_inputMetric x (n := x.1) (by
    change x.1 ∈ x.1 :: _; simp)).trans h
  have hcap : powerCap x ≤ a := (le_inputMetric x (n := powerCap x) (by
    change powerCap x ∈ [x.1,x.2.1.1.1,x.2.1.1.2,x.2.1.2.1.1,x.2.1.2.1.2,
      x.2.1.2.2.1.1,x.2.1.2.2.1.2,x.2.1.2.2.2.1.1,x.2.1.2.2.2.1.2,
      x.2.1.2.2.2.2.1,x.2.1.2.2.2.2.2,powerCap x,up x,down x,bis x]
    simp)).trans h
  have hpow : bracketWordBound x ≤ 2 ^ (3 * bits + 2) := by
    unfold bracketWordBound
    calc
      _ ≤ 2 * a * a * a + a * a + a := by gcongr
      _ ≤ 4 * a ^ 3 := by
        have ha2 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right ha (by decide)
        have ha1 : a ≤ a ^ 3 := by simpa using Nat.pow_le_pow_right ha (show 1 ≤ 3 by decide)
        nlinarith
      _ = _ := by
        unfold a
        rw [Nat.mul_comm 3 bits,pow_add,pow_mul]
        ring
  have hlog0 : (powerCap x).log2 ≤ bits := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right hcap).trans_eq (Nat.log_pow (by decide) bits)
  have hlog : (bracketWordBound x).log2 ≤ 3 * bits + 2 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right hpow).trans_eq (Nat.log_pow (by decide) _)
  have hterm : (bis x + 1) * (4 * (bracketWordBound x).log2 + 23) ≤
      (bis x + 1) * (12 * bits + 31) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold Control.total Control.words autoWork
  rw [bracket_code_length]
  omega

end Engine.FixedGrid.Equation

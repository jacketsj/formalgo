import Formalgo.Lib.IR.Pass2.Base
import Formalgo.Lib.IR.Specification

/-!
# Word-width bounds for the staged compiler

LLM-generated; not checked by a human.
-/

namespace Formalgo.Lib.IR

/-- A uniform multiple of the logarithm of the metric dominates a polynomial in the metric. -/
private theorem oneScale (C d : ℕ) :
    ∃ scale : ℕ, ∀ m w : ℕ, scale * (Nat.log 2 m + 1) ≤ w →
      C * (m + 2) ^ d < 2 ^ w := by
  let L := Nat.log 2 C + 1
  refine ⟨L + 2 * d, fun m w hw => ?_⟩
  let b := Nat.log 2 m + 1
  have hm : m < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) m
  have hbase : m + 2 ≤ 2 ^ (2 * b) := by
    have hb : 1 ≤ b := Nat.succ_pos _
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ 2 * b by omega)
    rw [Nat.pow_succ] at hp
    omega
  have hexp : L + 2 * b * d ≤ w := by
    change (L + 2 * d) * b ≤ w at hw
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_comm d b, ← Nat.mul_assoc] at hw
    have hC := Nat.mul_le_mul_left L (show 1 ≤ b from Nat.succ_pos _)
    omega
  calc
    _ < 2 ^ L * (m + 2) ^ d :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) C)
        (Nat.pow_pos (by omega))
    _ ≤ 2 ^ L * (2 ^ (2 * b)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ ≤ 2 ^ w := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) hexp

/-- One logarithmic word-width scale fits the input, compiler constants, tape, and memory. -/
theorem compilerScale {Input : Type*} [Code Input ℕ] (p : Prog) (W T : Input → ℕ)
    (hPoly : ∃ C d : ℕ, ∀ x, W x + T x ≤ C * (inputMetric x + 2) ^ d) :
    ∃ scale : ℕ, ∀ (x : Input) (w k : ℕ),
      scale * (Nat.log 2 (inputMetric x) + 1) ≤ w →
      k ≤ compileBlockStepFactor p * T x + 1 →
      1 ≤ w ∧ inputMetric x < 2 ^ w ∧ W x ≤ 2 ^ w ∧
        natProgMaxConst (compileNat (compileBlock p)) < 2 ^ w ∧
        (3 + 3 * (Code.encode (Value := ℕ) x).length + 3 * k + 3 * T x + 4) +
          compileNatMaxMem (compileBlock p) k + 64 < 2 ^ w := by
  obtain ⟨C, d, hPoly⟩ := hPoly
  let bp := compileBlock p
  let A := compileBlockStepFactor p
  let K := A * C + 1
  let slope := compileNatMemSlope bp
  let overhead := compileNatMemConst bp
  let literals := natProgMaxConst (compileNat bp)
  let space := 3 + (3 + slope) * K + 3 * C + (overhead + 71)
  let coefficient := 1 + C + literals + space
  obtain ⟨scale, hscale⟩ := oneScale coefficient (d + 1)
  refine ⟨scale + 1, ?_⟩
  intro x w k hw hk
  rw [Nat.add_mul, Nat.one_mul] at hw
  let m := inputMetric x
  change scale * (Nat.log 2 m + 1) + (Nat.log 2 m + 1) ≤ w at hw
  let N := (m + 2) ^ (d + 1)
  have hN : 1 ≤ N := Nat.pow_pos (by omega)
  have hm : m ≤ N := by
    have h := Nat.pow_le_pow_right (show 0 < m + 2 by omega) (show 1 ≤ d + 1 by omega)
    rw [Nat.pow_one] at h
    omega
  have hlen : (Code.encode (Value := ℕ) x).length ≤ N :=
    (length_le_inputMetric x).trans hm
  have hpow : (m + 2) ^ d ≤ N := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
  have hpolyN := (hPoly x).trans (Nat.mul_le_mul_left C hpow)
  have hW : W x ≤ C * N := by omega
  have hT : T x ≤ C * N := by omega
  have hK : k ≤ K * N := by
    have h := Nat.mul_le_mul_left A hT
    have hK_eq : K * N = A * (C * N) + N := by
      simp only [K, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    change k ≤ A * T x + 1 at hk
    omega
  have hspace :
      (3 + 3 * (Code.encode (Value := ℕ) x).length + 3 * k + 3 * T x + 4) +
        compileNatMaxMem bp k + 64 ≤ space * N := by
    calc
      _ = 3 * (Code.encode (Value := ℕ) x).length + (3 + slope) * k +
          3 * T x + (overhead + 71) := by
        simp only [compileNatMaxMem, Nat.add_mul]
        change 3 + 3 * _ + 3 * k + 3 * T x + 4 + (slope * k + overhead) + 64 =
          3 * _ + (3 * k + slope * k) + 3 * T x + (overhead + 71)
        omega
      _ ≤ 3 * N + (3 + slope) * (K * N) + 3 * (C * N) + (overhead + 71) * N := by
        exact Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_left 3 hlen) (Nat.mul_le_mul_left _ hK))
            (Nat.mul_le_mul_left 3 hT))
          (by simpa using Nat.mul_le_mul_left (overhead + 71) hN)
      _ = space * N := by simp only [space, Nat.add_mul, Nat.mul_assoc]
  have hwide : coefficient * N < 2 ^ w := hscale m w (by omega)
  have hcoef : coefficient * N = N + C * N + literals * N + space * N := by
    simp only [coefficient, Nat.add_mul, Nat.one_mul]
  have hliterals : literals ≤ literals * N := by
    simpa using Nat.mul_le_mul_left literals hN
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · change literals < 2 ^ w
    omega
  · change _ + compileNatMaxMem bp k + 64 < _
    omega

end Formalgo.Lib.IR

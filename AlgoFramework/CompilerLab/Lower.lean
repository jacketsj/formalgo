import CompilerLab.Source
import Formalgo.Lib.IR.Compile

/-!
# Synthesizing range proofs and word operations

LLM-generated; not checked by a human.

The expression compiler returns ordinary AlgoIR syntax. Its correctness theorem
checks every intermediate result, including products hidden under another operation.
-/

open Formalgo Formalgo.Lib.IR

namespace CompilerLab.Word

abbrev E := Term Arith

def lower : E → Expr
  | .left => .var 2
  | .right => .var 3
  | .app op a b => .bin (match op with | .add => .add | .mul => .mul) (lower a) (lower b)

theorem slots (e : E) : (lower e).maxVar ≤ 4 := by
  induction e with
  | left | right => decide
  | app op a b ha hb => exact max_le ha hb

/-- Overestimate every subexpression by a power of the same base. -/
def exponent : E → ℕ
  | .left | .right => 1
  | .app _ a b => exponent a + exponent b + 1

def value (e : E) (x y : ℕ) : ℕ := e.eval Arith.eval x y

private theorem bounds (m i j : ℕ) (hm : 2 ≤ m) :
    m ^ i ≤ m ^ (i + j + 1) ∧ m ^ j ≤ m ^ (i + j + 1) ∧
    m ^ i + m ^ j ≤ m ^ (i + j + 1) ∧ m ^ i * m ^ j ≤ m ^ (i + j + 1) := by
  have h₁ := Nat.pow_le_pow_right (by omega : 0 < m) (show i ≤ i + j by omega)
  have h₂ := Nat.pow_le_pow_right (by omega : 0 < m) (show j ≤ i + j by omega)
  have h₃ := Nat.mul_le_mul_left (m ^ (i+j)) hm
  rw [pow_succ, ← pow_add]
  omega

/-- A single induction computes the bound and certifies evaluation. -/
theorem correct (e : E) (x y m : ℕ) (hm : 2 ≤ m) (hx : x ≤ m) (hy : y ≤ m) :
    value e x y ≤ m ^ exponent e ∧
    ∀ W : ℕ, m ^ exponent e < W → ∀ env : Env, env 2 = x → env 3 = y →
      evalExpr W env (lower e) = some (value e x y) := by
  induction e with
  | left =>
    simp only [lower, exponent, pow_one, value, Term.eval]
    refine ⟨hx, fun W hW env h _ => ?_⟩
    simp [evalExpr, h, hx.trans_lt hW]
  | right =>
    simp only [lower, exponent, pow_one, value, Term.eval]
    refine ⟨hy, fun W hW env _ h => ?_⟩
    simp [evalExpr, h, hy.trans_lt hW]
  | app op a b ha hb =>
    obtain ⟨hla, hlb, hsum, hprod⟩ := bounds m (exponent a) (exponent b) hm
    have hv : value (.app op a b) x y ≤ m ^ (exponent a + exponent b + 1) := by
      cases op
      · exact (Nat.add_le_add ha.1 hb.1).trans hsum
      · exact (Nat.mul_le_mul ha.1 hb.1).trans hprod
    refine ⟨hv, fun W hW env ex ey => ?_⟩
    have h₁ := ha.2 W (hla.trans_lt hW) env ex ey
    have h₂ := hb.2 W (hlb.trans_lt hW) env ex ey
    have hvW := hv.trans_lt hW
    cases op <;> simp [lower, evalExpr, h₁, h₂, evalBinOp, value, Term.eval,
      Arith.eval] at hvW ⊢ <;> simp [hvW]

/-- Inspect emitted instructions. This detects multiplication and division independently. -/
def uses (op : NatBinOp) (code : NatProg) : Bool :=
  code.any (fun i => match i with
    | .bin b _ _ _ => decide (b = op)
    | _ => false)

def operations (code : NatProg) : List WordRAM.Operation :=
  [.less, .add, .sub] ++ (if uses .mul code then [.mul] else []) ++
    (if uses .div code then [.div] else [])

theorem supports (code : NatProg) : code.supported (operations code) := by
  refine ⟨by simp [operations], by simp [operations], by simp [operations], ?_⟩
  intro i hi
  cases i with
  | bin op d a b =>
    have h : uses op code = true := List.any_eq_true.mpr ⟨_, hi, by simp⟩
    cases op <;> simp [NatInstr.supported, NatBinOp.toWordOp, operations, h]
  | _ => trivial

end CompilerLab.Word

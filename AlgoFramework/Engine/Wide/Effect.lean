import Engine.Wide.Arithmetic
import Engine.Wide.Image

/-! # Logical effect of a small-word instruction

Each transition reads two words and replaces one word. An
indirect access uses the first operand for the address. A
branch writes the second operand back unchanged. Every
replacement has a bounded width independently of the counter.
-/
namespace Engine.Wide.VM
open Formalgo.Lib.IR

def source (T : Nat) (r : Row) (j : Nat) :=
  if tag r = 7 then 16+T+j else if tag r = 9 then 16+j else right r

def target (T : Nat) (r : Row) (j : Nat) :=
  if tag r = 8 then 16+T+j else if tag r = 10 then 16+j else dest r

def advance (r : Row) (e : Nat) := if e = 1 then yes r else no r
def stopped (r : Row) := if tag r = 13 then 1 else 0

def Fits (L : Nat) (f : Nat → Nat) := ∀ i, f i < 2^L

def Effect (L T : Nat) (r : Row) (f : Nat → Nat) (flag pc : Nat) (g : Nat → Nat) : Prop :=
  let a := f (left r)
  let j := min T a
  let b := f (source T r j)
  let v := calculate (tag r) (literal r) a b
  left r < slots T ∧ source T r j < slots T ∧ target T r j < slots T ∧
  (tag r = 2 → b ≤ a) ∧ v < 2^L ∧ stopped r = flag ∧
  advance r (result (tag r) (literal r) L a b).2 = pc ∧
  Function.update f (target T r j) v = g

variable {L T : Nat} {s : NatState}

theorem Fits.reg (h : Fits L (image T s)) (a : NReg) : s.reg a < 2^L := by
  simpa only [read_reg] using h a

theorem Effect.fits {r : Row} {f g : Nat → Nat} {flag pc : Nat}
    (h : Effect L T r f flag pc g) (hf : Fits L f) : Fits L g := by
  obtain ⟨_,_,_,_,hv,_,_,he⟩ := h
  rw [← he]
  intro i
  rw [Function.update_apply]
  split
  · exact hv
  · exact hf _

theorem reg_lt (a : NReg) (T : Nat) : a.val < slots T :=
  a.isLt.trans_le (by unfold slots; omega)

theorem arithmetic {W a b v : Nat} {op : NatBinOp} (h : op.eval W a b = some v) :
    calculate (opcode op) 0 a b = v ∧ (opcode op = 2 → b ≤ a) := by
  cases op <;> simp [NatBinOp.eval,opcode,calculate] at h ⊢ <;> grind

end Engine.Wide.VM

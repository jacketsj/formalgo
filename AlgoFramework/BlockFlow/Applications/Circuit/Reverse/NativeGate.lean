import BlockFlow.Applications.Circuit.Reverse.Gate
import Engine.NativeRealProgram.Basic

/-! Native reverse arithmetic for a single shared circuit vertex.
The saved value and adjoint tables are separate from each other and
from three reusable arithmetic scratch registers. Repeated operand
indices deliberately address the same adjoint cell.
-/

namespace BlockFlow.Applications.Circuit.Reverse.Native
open Engine.NativeReal.RegisterProgram
open BlockFlow.Spec

inductive Slot (J n : Nat) where
  | val (i : Fin n)
  | adj (i : Fin n)
  | grad (j : Fin J)
  | tmp (i : Fin 3)
deriving DecidableEq

variable {J n N : Nat}

def reverseGate (g : Gate J n) (slot : Slot J (n+1) → Fin N) : Program N :=
  let t := slot (.adj (Fin.last n))
  let a := fun i : Fin n => slot (.adj i.castSucc)
  let v := fun i : Fin n => slot (.val i.castSucc)
  let b := fun j : Fin J => slot (.grad j)
  let q := slot (.tmp 0)
  let r := slot (.tmp 1)
  let z := slot (.tmp 2)
  match g with
  | .input j => [.binary (b j) .add (b j) t]
  | .constant _ _ => []
  | .add i j => [.binary (a i) .add (a i) t, .binary (a j) .add (a j) t]
  | .mul i j =>
    [.binary q .mul t (v j), .binary r .mul t (v i),
      .binary (a i) .add (a i) q, .binary (a j) .add (a j) r]
  | .div i j =>
    [.binary q .div t (v j), .binary r .div (v i) (v j),
      .binary z .mul q r, .binary (a i) .add (a i) q, .binary (a j) .sub (a j) z]

theorem reverseGate_length (g : Gate J n) (slot : Slot J (n+1) → Fin N) :
    (reverseGate g slot).length ≤ 5 := by cases g <;> simp [reverseGate]

-- Sketch: Each instruction reads the current adjoint register and
-- writes its sum with the contribution. The semantic update law
-- consequently agrees even for coincident operands.
theorem reverseGate_exact (g : Gate J n) (slot : Slot J (n+1) → Fin N)
    (hi : Function.Injective slot) (reg : Fin N → ℝ)
    (v a : Vector ℝ n) (b : Vector ℝ J) (t : ℝ)
    (hv : ∀ i : Fin n, reg (slot (.val i.castSucc)) = v[i.val])
    (ha : ∀ i : Fin n, reg (slot (.adj i.castSucc)) = a[i.val])
    (hb : ∀ j : Fin J, reg (slot (.grad j)) = b[j.val])
    (ht : reg (slot (.adj (Fin.last n))) = t) :
    let u := run (reverseGate g slot) reg
    let out := evalExact (backwardGateM g v a b t)
    (∀ i : Fin n, u (slot (.adj i.castSucc)) = out.1[i.val]) ∧
      (∀ j : Fin J, u (slot (.grad j)) = out.2[j.val]) := by
  have hlast : ∀ i : Fin n, Fin.last n ≠ i.castSucc := by
    intro i h
    have he := congrArg Fin.val h
    simp at he
    omega
  have hlast' : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i h => hlast i h.symm
  cases g <;>
    simp only [reverseGate,run_cons,run_nil,Step.run,Step.target,Step.value,
      Engine.NativeReal.evalOp,Function.update_apply,hi.eq_iff,Slot.adj.injEq,
      Slot.grad.injEq,Slot.tmp.injEq,backwardGateM,evalExact_bind,evalExact_ask,
      evalExact_pure,addAtM,subAtM,BlockFlow.Spec.evalOp] <;>
    constructor <;> intro k <;>
    simp [hlast,hlast',hv,ha,hb,ht,Vector.getElem_set,Fin.ext_iff,eq_comm]

/-- An address disjoint from all adjoint, gradient and scratch slots
is preserved by every instruction in the reverse gate. -/
theorem reverseGate_frame (g : Gate J n) (slot : Slot J (n+1) → Fin N)
    (reg : Fin N → ℝ) (a : Fin N)
    (ha : ∀ i, a ≠ slot (.adj i)) (hb : ∀ j, a ≠ slot (.grad j))
    (ht : ∀ k, a ≠ slot (.tmp k)) :
    run (reverseGate g slot) reg a = reg a := by
  cases g <;> simp [reverseGate,Step.run,Step.target,Function.update_of_ne,ha,hb,ht]

end BlockFlow.Applications.Circuit.Reverse.Native

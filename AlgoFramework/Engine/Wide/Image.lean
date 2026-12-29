import Engine.Wide.Instruction

/-! # Register and tape layout of the binary interpreter

The sixteen registers precede two equal length address ranges.
The first holds the external tape. The last holds the work array.
All update lemmas are pointwise, including on unused addresses.
-/
namespace Engine.Wide.VM
open Formalgo.Lib.IR

def slots (T : Nat) := 16+T+T

def image (T : Nat) (s : NatState) (i : Nat) : Nat :=
  if h : i < 16 then s.reg ⟨i,h⟩
  else if i < 16+T then s.tape (i-16) else s.mem (i-(16+T))

variable (T : Nat) (s : NatState)

@[simp] theorem read_reg (a : NReg) : image T s a = s.reg a := by
  simp [image,a.isLt]

@[simp] theorem read_tape {i : Nat} (h : i < T) : image T s (16+i) = s.tape i := by
  simp [image,h]

@[simp] theorem read_mem (i : Nat) : image T s (16+T+i) = s.mem i := by
  simp [image,show ¬16+T+i < 16 by omega]

@[simp] theorem image_pc (p : Nat) : image T {s with pc := p} = image T s := rfl

theorem update_reg (p : Nat) (a : NReg) (v : Nat) :
    Function.update (image T s) a.val v =
      image T {s with pc := p, reg := Function.update s.reg a v} := by
  funext i
  by_cases h : i < 16
  · have he : (⟨i,h⟩ : NReg) = a ↔ i = a.val := Fin.ext_iff
    simp [image,h,Function.update_apply,he]
  · have := a.isLt
    simp [image,h,Function.update_apply,show i ≠ a.val by omega]

theorem update_mem (p j v : Nat) :
    Function.update (image T s) (16+T+j) v =
      image T {s with pc := p, mem := Function.update s.mem j v} := by
  funext i
  simp only [image,Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem update_tape (p : Nat) {j : Nat} (h : j < T) (v : Nat) :
    Function.update (image T s) (16+j) v =
      image T {s with pc := p, tape := Function.update s.tape j v} := by
  funext i
  simp only [image,Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem update_same (p : Nat) (i : Nat) :
    Function.update (image T s) i (image T s i) = image T {s with pc := p} :=
  Function.update_eq_self _ _

end Engine.Wide.VM

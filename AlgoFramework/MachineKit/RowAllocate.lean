import Engine.Collect
import MachineKit.RowAccess
import MachineKit.Recode
import MachineKit.Expansion

/-! A packed row allocation initializes the exact number of physical cells
and retains the logical row length. Its constant-factor work expansion and
its representation change are proved separately. -/
namespace MachineKit.Control
open Engine Layout

namespace Row
variable {A X R : Type}

/-- The payload of default zero rows consists of the corresponding number
of zero-valued words. -/
theorem rows_replicate_zero [Formalgo.Code R Nat] [Layout R] [Flat R] [Row R] (n : Nat) :
    rows (List.replicate n (zero (A := R))) = (n, List.replicate (n * width (A := R)) 0) := by
  apply Prod.ext
  · simp [rows]
  · induction n with
    | zero => simp [rows]
    | succ n ih =>
      change words (zero (A := R)) ++ (rows (List.replicate n (zero (A := R)))).2 =
        List.replicate ((n + 1) * width (A := R)) 0
      rw [zero_words, ih, List.replicate_append_replicate, Nat.succ_mul, Nat.add_comm]

/-- Give the mathematical row allocation the work of its packed
initialization and the ensuing length/payload regrouping action. -/
def logicalAllocate (R : Type) [Layout R] [Inhabited R] (len : A → Nat) :
    Kernel A (A × List R) where
  run x y k := y = (x, List.replicate (len x) default) ∧ k = len x * width (A := R) + 1 + 1

/-- The packed implementation, using the ordinary natural-word allocation. -/
def packedAllocate (R : Type) [Layout R] (l : X → Nat) : Kernel X (X × (Nat × List Nat)) :=
  (Kernel.allocate (fun x => l x * width (A := R)) (fun _ => 0)).map
    (fun z => (z.1, (l z.1, z.2)))

theorem allocate_expand (R : Type) [Layout R] [Inhabited R] (len : A → Nat) :
    Kernel.Expansion (Kernel.allocateRows R len) (logicalAllocate R len)
      (max 2 (width (A := R))) where
  run := by
    intro x y k h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨len x * width (A := R) + 1 + 1, ⟨rfl, rfl⟩, ?_⟩
    have hfixed : 2 ≤ max 2 (width (A := R)) := Nat.le_max_left _ _
    have hmul := Nat.mul_le_mul_left (len x) (Nat.le_max_right 2 (width (A := R)))
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (max 2 (width (A := R))) (len x)]
    omega

/-- The expanded mathematical run and the packed run agree exactly in
work and in the chosen input and output views. -/
theorem allocate_recode (R : Type) [Formalgo.Code R Nat] [Layout R] [Flat R] [Row R]
    [Inhabited R] (v : A → X) (len : A → Nat) (l : X → Nat)
    (hlen : ∀ x, l (v x) = len x) (hzero : (default : R) = zero) :
    Kernel.Recode v (fun y => (v y.1, rows y.2)) (logicalAllocate R len) (packedAllocate R l) where
  run := by
    intro x y k hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨(v x, List.replicate (l (v x) * width (A := R)) 0),
      l (v x) * width (A := R) + 1, 1, ⟨rfl, rfl⟩, ⟨?_, rfl⟩, ?_⟩
    · change (v x, rows (List.replicate (len x) (default : R))) =
        (v x, (l (v x), List.replicate (l (v x) * width (A := R)) 0))
      rw [hzero, rows_replicate_zero, hlen]
    · rw [hlen]

/-- Output layouts agree by combining the input view and the row-list view. -/
theorem allocate_agrees [Formalgo.Code R Nat] [Layout A] [Layout X] [Layout (List R)]
    {v : A → X} (input : Layout.Agrees v) (payload : Layout.Agrees (rows (A := R))) :
    Layout.Agrees (fun y : A × List R => (v y.1, rows y.2)) :=
  ⟨fun y => congrArg₂ List.append (input.fields y.1) (payload.fields y.2),
   fun y => congrArg₂ List.append (input.arrays y.1) (payload.arrays y.2)⟩

end Row

variable {A X R : Type} [Layout A] [Layout X] [Layout (List R)]
    [Formalgo.Code R Nat] [Layout R] [Flat R] [Row R] [Inhabited R] {limit : Nat} {l : X → Nat}

/-- Reuse a pass for the ordinary packed allocation as a pass for the
mathematical row allocation. -/
def Pass.allocateRows (code : Pass (Row.packedAllocate R l) limit)
    (v : A → X) (len : A → Nat) (hlen : ∀ x, l (v x) = len x)
    (hzero : (default : R) = Row.zero)
    (input : Layout.Agrees v) (output : Layout.Agrees (fun y : A × List R => (v y.1, rows y.2))) :
    Pass (Kernel.allocateRows R len) limit :=
  (code.recode (Row.allocate_recode R v len l hlen hzero) input output).expand
    (Row.allocate_expand R len)

/-- The same replacement for a cap-preserving implementation. -/
def Compiled.allocateRows (code : Compiled (Row.packedAllocate R l) limit)
    (v : A → X) (len : A → Nat) (hlen : ∀ x, l (v x) = len x)
    (hzero : (default : R) = Row.zero)
    (input : Layout.Agrees v) (output : Layout.Agrees (fun y : A × List R => (v y.1, rows y.2))) :
    Compiled (Kernel.allocateRows R len) limit :=
  (code.recode (Row.allocate_recode R v len l hlen hzero) input output).expand
    (Row.allocate_expand R len)

end MachineKit.Control

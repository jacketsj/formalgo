import BlockFlow.MaxFlow.Bridge.WordFunding
import MachineKit.Wide.Seed
import Engine.Wide.Transition

/-! # Binary-block input of the installed natural program

The interpreter receives its fixed program table, public dimensions,
and the canonical binary encoding of the original funded input.
Only the small dimension counters and individual binary cells can
grow with the graph and random tape.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed

open Formalgo Formalgo.Lib.IR Engine.Wide

/-- Start the interpreter at instruction zero with the full public fuel
and a fixed-stride bank containing the original input packets. -/
noncomputable def smallInput (p : Prog) (P : Input) (a L T : ℕ) (xs : List (Fin 2)) : VM.State :=
  ((T, 0, 0, L, T, VM.table (MachineKit.Portable.flat p)),
    MachineKit.Wide.seed L T (Code.encode (Value := ℕ) (funded P a xs)))

-- Sketch: The initial image has zero register and memory contents;
-- its middle range is exactly the seed's logical input tape.
theorem seed_image (T : ℕ) (xs : List ℕ) :
    MachineKit.Wide.seedValue T xs = VM.image T (MachineKit.Wide.initial xs) := by
  funext i
  unfold MachineKit.Wide.seedValue VM.image
  split_ifs <;> rfl

-- Sketch: The input bank is the canonical block representation of
-- the initial natural state, including unused zero slots.
theorem smallInput_rep (p : Prog) (P : Input) (a L T : ℕ) (xs : List (Fin 2)) :
    Bank.Rep L (VM.slots T) (VM.image T (MachineKit.Wide.initial
      (Code.encode (Value := ℕ) (funded P a xs)))) (smallInput p P a L T xs).2 := by
  rw [← seed_image]
  exact MachineKit.Wide.seed_rep _ _ _

-- Sketch: All represented input values satisfy the extracted natural
-- run's cap. The chosen binary width dominates that cap.
theorem smallInput_fits (P : Input) (a L T : ℕ) (xs : List (Fin 2)) {W : ℕ}
    (hW : 0 < W) (hL : W ≤ 2 ^ L)
    (h : ∀ i, (MachineKit.Wide.initial (Code.encode (Value := ℕ) (funded P a xs))).tape i < W) :
    VM.Fits L (VM.image T (MachineKit.Wide.initial (Code.encode (Value := ℕ) (funded P a xs)))) := by
  rw [← seed_image]
  intro i
  exact (MachineKit.Wide.seed_value_lt _ _ hW h i).trans_le hL

end BlockFlow.MaxFlow.WordFlow.Installed

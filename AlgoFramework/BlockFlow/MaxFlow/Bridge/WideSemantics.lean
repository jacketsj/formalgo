import BlockFlow.MaxFlow.Bridge.WideReplay
import MachineKit.WordOutputTime

/-! # A logarithmic-word machine and its observable result

The encoded input contains the fixed program table, counters,
and binary cells. Its only random data are the independent
tape digits. The decoded output reads the physical tape range
of the returned bank at a fixed time.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed
open Engine Engine.Wide Engine.Independent Formalgo Formalgo.Lib.IR

abbrev SmallProgram (pc : Type) [Fintype pc] :=
  TDAlgorithm Check.Instruction pc VM.State (List ℕ)

variable {pc : Type} [Fintype pc]

noncomputable def observe (m : SmallProgram pc) (p : Prog) (P : Input)
    (a L T t : ℕ) (xs : List (Fin 2)) : Option P.MaxFlowResult :=
  let e := Runnable.run m (tdWordRAM MachineKit.Portable.wordArithmetic)
  match e.status (smallInput p P a L T xs) t with
  | .running _ => none
  | .halted s => Return.result P (readBank P a L xs (e.output s))

def Runs (m : SmallProgram pc) (p : Prog) (P : Input) (a L T t w : ℕ) : Prop :=
  tapeLength P a ≤ t ∧
  (∀ xs : List (Fin 2), xs.length = tapeLength P a →
    let x := smallInput p P a L T xs
    (Code.encode (Value := ℕ) x).length ≤ t ∧
    m.wordSize x ≤ w ∧
    HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic) x t ∧
    ∀ o, observe m p P a L T t xs = some o → P.MaxFlowSolved o) ∧
  (Law.uniform (Fin 2)).probability (tapeLength P a)
    (fun xs => observe m p P a L T t xs = none) ≤ 1 / ((P.m : ℚ)+1)^a

/-- The instruction table and machine are chosen once. All
resource coefficients are then fixed before any input instance.
The number of binary cells per simulated word is L. The
physical word bound is linear in v, even when L is larger. -/
def LogWordFlow : Prop :=
  ∃ (p : Prog) (pc : Type) (_ : Fintype pc) (m : SmallProgram pc),
    ∀ a : ℕ, ∃ D j C d B : ℕ, ∀ P : Input,
      let v := Pack.labelBits P+1
      let L := D*v^j
      let T := (P.m+1)*L
      Runs m p P a L T ((P.m+1)*(C*v^d)) (B*v)

-- Sketch: Read the same halted configuration at any later
-- time. This connects the measured compiler guarantee and
-- decoded success law without changing either the program or tape.
theorem observe_eq (m : SmallProgram pc) (p : Prog) (P : Input)
    (a L T t : ℕ) (xs : List (Fin 2))
    (hs : Solves m (tdWordRAM MachineKit.Portable.wordArithmetic)
      ⟨fun x y => y = MachineKit.Wide.simulate x⟩)
    (ht : HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic)
      (smallInput p P a L T xs) t)
    (he : readBank P a L xs (MachineKit.Wide.simulate (smallInput p P a L T xs)) =
      output call (funded P a xs)) :
    observe m p P a L T t xs = Return.result P (output call (funded P a xs)) := by
  obtain ⟨y,hy,hspec⟩ := hs (smallInput p P a L T xs)
  obtain ⟨s,h,ho⟩ := m.output_at_time _ hy ht
  change y = MachineKit.Wide.simulate (smallInput p P a L T xs) at hspec
  unfold observe
  dsimp only
  rw [h]
  exact congrArg (Return.result P) ((congrArg (readBank P a L xs) (ho.trans hspec)).trans he)

end BlockFlow.MaxFlow.WordFlow.Installed

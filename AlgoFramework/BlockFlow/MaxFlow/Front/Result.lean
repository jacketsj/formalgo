import BlockFlow.MaxFlow.Front.Word
import BlockFlow.MaxFlow.Front.Cost

/-!
# The checked word-RAM front end

One program handles arbitrary input sizes. On a public graph it
returns the normalized graph, inverse labels, total and maximum
capacity, and the exact limits required by the threshold driver.
-/

namespace BlockFlow.MaxFlow.Front

open Engine Engine.Library Check

open Formalgo Formalgo.Lib.IR MachineKit.Control

/-- Validity includes the graph, inverse dictionary and all scalar
and loop counts in the driver header. -/
def Valid (g : Graph) (r : Output) : Prop :=
  Pack.Valid g r.1 ∧ r.2 = header r.1.1 ∧
    ∀ P : Input, g = graph P → r.2 = expected P.normalized

-- Sketch: Apply packing correctness and then specialize the header
-- identity to the graph actually written by the machine.
theorem valid (g : Graph) : Valid g (run g) := by
  refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
  · rintro P rfl
    exact ⟨Pack.pack_graph P, Pack.pack_label P⟩
  · rintro P rfl
    change header (Pack.pack (graph P)).1 = _
    rw [Pack.pack_graph, header_eq]

-- Sketch: Read the actual program and its universal time multiplier
-- from the compiler. Specialize the time and word bounds on public inputs.
theorem word_front :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (a : TDAlgorithm Instruction PC Graph Output) (scale : ℕ),
      (∀ g, a.wordBits g ≤ scale * TDMachine.logInputSize g) ∧
      Solves a (tdWordRAM MachineKit.Portable.wordArithmetic) ⟨Valid⟩ ∧
      (∀ g, HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) g (C * total upper g)) ∧
      ∀ P : Input, a.wordSize (graph P) ≤ a.width + scale * (Pack.labelBits P + 1) ∧
        ∃ t ≤ C * ((Pack.labelBits P + 1) * (32 * P.m + 129)),
          HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) (graph P) t := by
  obtain ⟨C, PC, inst, width, prog, scale, hs, ht⟩ := compiled
  let a : TDAlgorithm Instruction PC Graph Output :=
    ⟨width, prog, fun g => scale * TDMachine.logInputSize g⟩
  refine ⟨C, PC, inst, a, scale, fun _ => le_rfl, ?_, ht, ?_⟩
  · intro g
    obtain ⟨r, h, he⟩ := hs g
    change run g = r at he
    exact ⟨r, h, he ▸ valid g⟩
  · intro P
    exact ⟨WordMetric.wordSize_le a (fun _ => le_rfl) _ (Pack.graph_metric P),
      _, Nat.mul_le_mul_left C (total_bound P), ht _⟩

end BlockFlow.MaxFlow.Front

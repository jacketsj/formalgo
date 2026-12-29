import BlockFlow.MaxFlow.Check.Metric

/-!
# End-to-end word-RAM theorem for the verifier

One fixed program checks certificates of every input size. Soundness
and completeness hold for arbitrary candidate words, including bad
lengths. For a bounded candidate on the compact graph, the program
uses logarithmic words and the time parameter is at most 16m+31.
-/

namespace BlockFlow.MaxFlow.Check

open Formalgo MachineKit.Portable

/-- The standard transdichotomous word instruction family. -/
abbrev Instruction (w : ℕ) := RAM.Instruction (BitVec w) (BitVec w)
  (RAM.Arithmetic (BitVec w) {op // op ∈ wordArithmetic})

/-- A single word-RAM verifier with the complete semantic guarantee,
time on all requests, and explicit time and word bounds on compact
graphs. Neither constant depends on the flow instance. -/
-- Sketch: Extract the program and its uniform multiplier from the
-- compiler theorem. Specialize its time and word selector separately.
theorem word_verifier :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (scale : ℕ) (a : TDAlgorithm Instruction PC Request Nat),
      Solves a (tdWordRAM wordArithmetic) ⟨Valid⟩ ∧
      (∀ x : Request, HaltsWithin a (tdWordRAM wordArithmetic) x
        (C * (5 * x.1.2.2.2.length + x.2.2.1.length + 5 * x.2.2.2.length + 21))) ∧
      ∀ (P : Input) (y : Candidate), Bounded P.normalized y →
        a.wordSize (graph P.normalized, y) ≤ a.width + scale * (P.inputBits + 1) ∧
        ∃ t ≤ C * (16 * P.m + 31), HaltsWithin a (tdWordRAM wordArithmetic)
          (graph P.normalized, y) t := by
  obtain ⟨C, PC, inst, width, prog, scale, hs, ht⟩ := compiled
  let a : TDAlgorithm Instruction PC Request Nat :=
    ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  refine ⟨C, PC, inst, scale, a, hs, ?_, ?_⟩
  · intro x
    rw [← total_eq]
    exact ht x
  · intro P y hy
    exact ⟨normalized_wordSize P hy a (fun _ => le_rfl), _,
      Nat.mul_le_mul_left C (total_normalized P hy.1), ht (graph P.normalized, y)⟩

end BlockFlow.MaxFlow.Check

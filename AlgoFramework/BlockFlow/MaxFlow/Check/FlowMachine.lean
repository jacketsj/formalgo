import BlockFlow.MaxFlow.Check.FlowCost
import BlockFlow.MaxFlow.Check.FlowWord
import BlockFlow.MaxFlow.Check.Result

/-!
# One word-RAM program for checking a flow and recovering its cut

On packed graphs the constant multiplier is independent of all graph
and candidate parameters. The bound on the bit width only requires a
numerical range check, with no conservation or optimality hypothesis.
-/

namespace BlockFlow.MaxFlow.Check

open Formalgo MachineKit.Portable

/-- One uniform program verifies arbitrary value and flow words,
including bad lengths, and produces residual marks. -/
-- Sketch: The compiled program supplies a single time multiplier.
-- Use the request code length to specialize time, and the metric of
-- the code with a zero suffix for the physical word bound.
theorem word_flow_verifier :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (scale : ℕ)
        (a : TDAlgorithm Instruction PC Claim (Nat × List Nat)),
      Solves a (tdWordRAM wordArithmetic) ⟨FlowValid⟩ ∧
      (∀ x : Claim, HaltsWithin a (tdWordRAM wordArithmetic) x
        (C * (9 * x.1.1 + 17 * x.1.2.2.2.length + x.2.2.length + 37))) ∧
      ∀ (P : Input) (y : Nat × List Nat), FlowBounded P.normalized y →
        a.wordSize (graph P.normalized, y) ≤ a.width + scale * (P.inputBits + 1) ∧
        ∃ t ≤ C * (36 * P.m + 55), HaltsWithin a (tdWordRAM wordArithmetic)
          (graph P.normalized, y) t := by
  obtain ⟨C, PC, inst, width, prog, scale, hs, ht⟩ := flowCompiled
  let a : TDAlgorithm Instruction PC Claim (Nat × List Nat) :=
    ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  refine ⟨C, PC, inst, scale, a, hs, ?_, ?_⟩
  · intro x
    rw [← claim_total]
    exact ht x
  · intro P y hy
    exact ⟨Engine.WordMetric.wordSize_le a (fun _ => le_rfl) _
        ((claim_metric _ hy).trans (normalized_limit P)),
      _, Nat.mul_le_mul_left C (claim_normalized P hy.1), ht (graph P.normalized, y)⟩

end BlockFlow.MaxFlow.Check

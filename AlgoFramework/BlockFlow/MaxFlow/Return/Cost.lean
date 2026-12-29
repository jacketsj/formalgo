import BlockFlow.MaxFlow.Return.Word
import BlockFlow.MaxFlow.Pack.Cost
import BlockFlow.MaxFlow.Check.FlowCost

/-!
# Time and word size of combined answer recovery

The program reads the original graph and a proposal in its compact
edge indexing. A malformed flow list is charged at its actual length.
The word-size statement covers every numerically bounded proposal,
including infeasible assignments and wrong claimed values.
-/

namespace BlockFlow.MaxFlow.Return

open Engine Formalgo Formalgo.Lib.IR MachineKit.Control
open Check

-- Sketch: Substitute the two input length formulas. The graph occurs
-- only once in the code, so charge the extra fields of the proposal.
theorem total_run (x : Claim) :
    total work x = (x.1.1.log2 + 1) * (10 * Pack.count x.1 + 28) +
      55 * Pack.count x.1 + x.2.2.length + 99 := by
  have hp := Pack.total_eq x.1
  rw [total, Pack.graph_length] at hp
  rw [total, work, claim_length]
  unfold Pack.count at *
  omega

variable (P : Input)

-- Sketch: The graph fits its original label width. Bound the remaining
-- value, length and edge words by the normalized envelope.
theorem input_bound {y : Nat × List Nat} (h : FlowBounded P.normalized y) :
    inputMetric (graph P, y) ≤ 2 ^ Pack.labelBits P := by
  have hl : limit P.normalized ≤ 2 ^ Pack.labelBits P :=
    (normalized_limit P).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hm : y.2.length = P.m := h.1
  have he : 4 * P.m + 6 ≤ limit P.normalized := by
    unfold limit
    change 4 * P.m + 6 ≤ 4 * P.m + _ + _ + _
    omega
  have hc : P.normalized.capMax ≤ limit P.normalized := by
    unfold limit
    rw [Nat.add_mul, one_mul]
    omega
  have hv : P.normalized.m * P.normalized.capMax ≤ limit P.normalized := by
    unfold limit
    rw [Nat.add_mul, Nat.mul_add]
    omega
  apply WordMetric.metric_le
  · refine WordMetric.prod (fun w hw =>
      (WordMetric.fits_metric (graph P) w hw).trans (Pack.graph_metric P))
      (WordMetric.prod (WordMetric.nat (h.2.1.trans (hv.trans hl))) ?_)
    exact WordMetric.list (by omega) fun v hv' =>
      WordMetric.nat ((h.2.2 v hv').trans (hc.trans hl))
  · change (words (graph P, y)).length ≤ _
    rw [claim_length, hm]
    change 3 * Pack.count (graph P) + P.m + 6 ≤ _
    rw [Pack.count_graph]
    omega

/-- A single word program delivers the original-label answer or
rejects. Time includes all inputs, including malformed proposals.
The numerical width estimate applies under the public envelope. -/
-- Sketch: Use the compiled semantics and the runtime input metric.
theorem word_return :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (a : TDAlgorithm Instruction PC Claim Output) (scale : ℕ),
      (∀ x, a.wordBits x ≤ scale * TDMachine.logInputSize x) ∧
      Solves a (tdWordRAM MachineKit.Portable.wordArithmetic) ⟨Valid⟩ ∧
      (∀ x : Claim, HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) x
        (C * ((x.1.1.log2 + 1) * (10 * Pack.count x.1 + 28) +
          55 * Pack.count x.1 + x.2.2.length + 99))) ∧
      ∀ (Q : Input) (y : Nat × List Nat), FlowBounded Q.normalized y →
        a.wordSize (graph Q, y) ≤ a.width + scale * (Pack.labelBits Q + 1) := by
  obtain ⟨C, PC, inst, width, prog, scale, hs, ht⟩ := compiled
  let a : TDAlgorithm Instruction PC Claim Output :=
    ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  refine ⟨C, PC, inst, a, scale, fun _ => le_rfl, hs, ?_,
    fun Q _ hy => WordMetric.wordSize_le a (fun _ => le_rfl) _ (input_bound Q hy)⟩
  intro x
  rw [← total_run]
  exact ht x

end BlockFlow.MaxFlow.Return

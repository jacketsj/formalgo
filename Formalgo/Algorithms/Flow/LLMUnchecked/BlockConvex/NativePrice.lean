import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Circuits
import BlockFlow.Ipm.Nonlinear.Native.PricingMachine
import BlockFlow.Applications.Circuit.AggregateFlow

set_option linter.all false

/-! # A real RAM price checker for the circuit application

The program receives a standard length-prefixed list with an edge
table, prices, tolerances, workspace and a packed circuit. It assumes
the flow is interior and feasible. It evaluates the objective and
checks the price inequality. It returns three consecutive real cells
after the input. The rejection flag is zero exactly on acceptance.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Applications Circuit Ipm.Nonlinear.Native
open Engine.NativeReal Formalgo

noncomputable def priceChecker := Packet.algorithm Pricing.checker

noncomputable def priceInput {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
    (C : ∀ B, BlockCost P.block B) (f : Fin m → ℝ) (y : Fin n → ℝ) (ε δ : ℝ) :=
  Pricing.packet (problem P N C) (aggregate C) f y ε δ

/-- The same machine works for any graph and circuit family.
The time includes reading the packed program, evaluating all costs
and derivatives, the edge scan, writing the output and halting. -/
theorem nativeCircuitPriceCheck {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
    (C : ∀ B, BlockCost P.block B) (f : Fin m → ℝ) (y : Fin n → ℝ)
    (ε δ : ℝ) (hf : N.Interior f) :
    let I := problem P N C
    let s := 1 + K + ∑ B, (C B).circuit.size
    let xs := priceInput P N C f y ε δ
    let cost := I.objective f
    let lb := I.lowerBound f y
    let reject : ℝ := if cost ≤ (1+ε)*lb+δ then 0 else 1
    xs.length ≤ 7*m + n + 30*s + 6*J + 68 ∧
    Outputs priceChecker RealRAM.withDivision.semantics xs (cost,lb,reject) ∧
    HaltsWithin priceChecker RealRAM.withDivision.semantics xs
      (117*m + 30*J + 189*s + 32) := by
  intro I s xs cost lb reject
  have hi : I.StrictlyFeasible f := hf
  have hs : (aggregate C).size = s := aggregate_size C
  rw [← hs]
  constructor
  · have h := Pricing.source_bound I (aggregate C) f y ε δ
    rw [Pricing.source_length_payload,zero_add] at h
    unfold xs priceInput
    rw [Pricing.packet_length]
    exact h
  · have he : Pricing.answer I f y ε δ = (cost,lb,reject) := by
      simp only [Pricing.answer,cost,lb,reject,← not_le,ite_not]
    rw [← he]
    exact Pricing.machine_check I (aggregate C) f y ε δ (aggregate_safe C)
      (aggregate_totalCost P N C) hi.positive

end Formalgo.Algorithms.BlockConvexFlow

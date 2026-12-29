import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.NativePrice
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CircuitProgram

set_option linter.all false

/-! # The real RAM price checker accepts every successful circuit answer -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Applications Circuit Ipm.Nonlinear.Execution.Field Formalgo

theorem checkCircuitAnswer {n m J K : ℕ} {P : Partition m J K} {N : Network n m}
    {ε δ : ℝ} (x : Request N ε δ) (C : ∀ B, BlockCost P.block B) (a : ℕ)
    (bits : List Bool) (hb : bits.length = bitBudget (validCircuits x C) a)
    (o : Ipm.Driver.ExitResult (problem P N C))
    (ho : (run (circuitProgram x C a bits)).1 = some o) :
    let I := problem P N C
    let xs := priceInput P N C o.flow o.price ε δ
    let s := 1 + K + ∑ B, (C B).circuit.size
    N.Interior o.flow ∧ I.lowerBound o.flow o.price ≤ I.OPT ∧
    Outputs priceChecker RealRAM.withDivision.semantics xs
      (I.objective o.flow,I.lowerBound o.flow o.price,0) ∧
    HaltsWithin priceChecker RealRAM.withDivision.semantics xs
      (117*m + 30*J + 189*s + 32) := by
  intro I xs s
  simp only [circuitProgram,fieldProgram_eq,program_eq _ _ _ _ hb] at ho
  obtain ⟨hi,hl,hd,_⟩ := ((blockConvexFlowWithBits (validCircuits x C) a).2 bits hb).2 o ho
  obtain ⟨_,hr,ht⟩ := nativeCircuitPriceCheck P N C o.flow o.price ε δ hi
  rw [if_pos hl] at hr
  exact ⟨hi,hd,hr,ht⟩

end Formalgo.Algorithms.BlockConvexFlow

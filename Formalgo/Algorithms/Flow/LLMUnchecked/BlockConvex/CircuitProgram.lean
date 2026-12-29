import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Statement
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CircuitWork

set_option linter.all false

/-! # Exact arithmetic driver for block costs represented by circuits

The circuit table supplies both the solver and its final certificate
test. Static circuit localization has its own bound. The numerical
model is the one in `Statement.lean`. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow BlockFlow.Applications Engine BlockFlow.Spec
open Circuit Circuit.Local Ipm.Nonlinear Execution.Field

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (C : ∀ B, Circuit.BlockCost P.block B)

noncomputable def circuitProgram (a : ℕ) :=
  let t := (prepareCircuits P.block C).value
  fieldProgram (validCircuits x C) a (solverCosts P N C t) (solverCosts_priced P N C t)

theorem circuitProgram_law (a : ℕ) :
    let h := validCircuits x C
    (fairBits (bitBudget h a)).map (fun bits => (run (circuitProgram x C a bits)).1) =
      solve h a :=
  fieldProgram_law _ _ _ _

/-- Every returned flow is feasible and competes with every feasible
flow. The local price is determined by the largest circuit and block. -/
theorem circuitProgram_guarantee (a : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∃ p : ℕ, ∀ {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
        {ε δ : ℝ} (x : Request N ε δ) (C : ∀ B, Circuit.BlockCost P.block B),
      let I := problem P N C
      let h := validCircuits x C
      let L := 2 * (maxDegree C : ℝ)
      let T := 26 * maxSize C + I.arity + 8
      let run := circuitProgram x C a
      let r := bitBudget h a
      (prepareCircuits P.block C).cost ≤ 18*J + 13*K + 6*(∑ B, (C B).circuit.size) ∧
      (fairBits r).toOuterMeasure {bits | (Execution.Field.run (run bits)).1 = none} ≤
        ENNReal.ofReal (1 / max 2 (I.R x.start L ε δ) ^ a) ∧
      ∀ bits : List Bool, bits.length = r →
        (run bits).Within (fun _ => 1) (allowance A p I x.start L ε δ T) ∧
        ∀ o, (Execution.Field.run (run bits)).1 = some o →
          N.Interior o.flow ∧
          (∑ B, (C B).circuit.cost (P.load N o.flow)) ≤
            (1 + ε) * Ipm.Certificate.dual I o.price + δ ∧
          ∀ f, I.Feasible f → I.objective o.flow ≤ (1 + ε) * I.objective f + δ := by
  obtain ⟨A,hA,p,hp⟩ := blockConvexFlowProgram a
  refine ⟨A,hA,p,?_⟩
  intro n m J K N P ε δ x C I h L T run r
  let t := (prepareCircuits P.block C).value
  obtain ⟨hf,hw⟩ := hp h (solverCosts P N C t) T (solverCosts_priced P N C t)
  refine ⟨prepareCircuits_cost _ _, hf, ?_⟩
  intro bits hn
  have H := hw bits hn
  refine ⟨H.1,?_⟩
  intro o ho
  obtain ⟨hi,hb,_,hu⟩ := H.2.2 o ho
  have hpos : 0 ≤ 1 + ε := by linarith [x.relative.1]
  have hd := BlockInstance.lowerBound_le_dual h.smooth hi o.price
  refine ⟨hi, hb.trans (add_le_add (mul_le_mul_of_nonneg_left hd hpos) le_rfl),
    fun f hfeas => ?_⟩
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left (I.OPT_le (f := f) hfeas)
    (by linarith [x.relative.1])) le_rfl)

end Formalgo.Algorithms.BlockConvexFlow

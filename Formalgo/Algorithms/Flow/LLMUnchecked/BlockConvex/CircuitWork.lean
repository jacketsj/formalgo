import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Circuits
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Refinements
import BlockFlow.Applications.Circuit.Local.Solver

set_option linter.all false

/-! # Numerical refinements using prepared arithmetic circuits -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow BlockFlow.Applications Engine BlockFlow.Spec
open Circuit Circuit.Local

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (C : ∀ B, Circuit.BlockCost P.block B)

/-- Prepare the localized circuits once. Every later value and
gradient call works with the same stored table. -/
noncomputable def circuitMethod (a : ℕ) :=
  withCosts (validCircuits x C) a
    (solverCosts P N C (prepareCircuits P.block C).value)

theorem circuitMethod_eq (a : ℕ) (bits : List Bool) :
    evalExact (circuitMethod x C a bits) = runWithBits (validCircuits x C) a bits :=
  withCosts_eq _ _ _ _

/-- The cost parameter T is derived from the circuits, with no
oracle hypothesis. This prices refinements in exact scalar arithmetic.
It does not assert a word RAM running time. -/
theorem circuitRefinementWork (a : ℕ) :
    ∃ A : ℝ, ∀ {n m J K : ℕ} {N : Network n m} {P : Partition m J K} {ε δ : ℝ}
        (x : Request N ε δ) (C : ∀ B, Circuit.BlockCost P.block B),
      let I := problem P N C
      let h := validCircuits x C
      let L := 2 * (maxDegree C : ℝ)
      let k := max 1 I.arity
      let T := 26 * maxSize C + I.arity + 8
      let b := Gen.scaleBits (max 2 (I.R x.start L ε δ))
      let q := scalarPrice I x.start L ε δ a
      (fairBits (bitBudget h a)).map (fun bits => (evalExact (circuitMethod x C a bits)).1) =
        solve h a ∧
      ∀ bits, ((circuitMethod x C a bits).link exact).Within (opFee q)
        ⌊A * ((m * k^2 * (k^2 + T) + K * (1 + T) : ℕ) : ℝ) *
          (L / Real.sqrt ε) * (b : ℝ)^29⌋₊ := by
  obtain ⟨A,hA⟩ := blockRefinementWork a
  refine ⟨A,?_⟩
  intro n m J K N P ε δ x C I h L k T b q
  let p := (prepareCircuits P.block C).value
  exact hA h (solverCosts P N C p) T (solverCosts_priced P N C p q)

end Formalgo.Algorithms.BlockConvexFlow

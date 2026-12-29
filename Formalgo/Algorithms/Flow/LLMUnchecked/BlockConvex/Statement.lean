import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.FieldProgram
import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Total

set_option linter.all false

/-! # Block-convex flow on fair bits

`Valid` supplies an interior start, the curvature bound L and the
accuracies. A local cost routine computes its value and gradient at
positive inputs within price T, uniformly in the regularizer price.

`fieldProgram` uses only rational constants, field arithmetic,
absolute value and comparison. Each request costs one. The bound
covers startup, sampling, guarded retries and certificate testing.
`Randomness.lean` gives a separate bound on the tape length.

The scalar model leaves general memory and control costs outside
the count. Compilation to a physical real RAM remains separate.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Engine BlockFlow.Spec Ipm.Nonlinear Adaptive Execution.Field

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

/-- When every block contains a group, K ≤ m. The extra term handles
declared blocks containing no groups. -/
def sizeFactor (I : BlockInstance) (T : ℕ) :=
  let k := max 1 I.arity
  I.m * k^2 * (k^2 + T) + I.K * (1 + T)

noncomputable def blockFactor (I : BlockInstance) : ℕ :=
  if I.K ≤ I.m then 1 else Gen.scaleBits I.K

noncomputable def allowance (C : ℝ) (p : ℕ) (I : BlockInstance)
    (f₀ : Fin I.m → ℝ) (L ε δ : ℝ) (T : ℕ) :=
  let b := Gen.scaleBits (max 2 (I.R f₀ L ε δ))
  ⌊C * sizeFactor I T * (L / Real.sqrt ε) * ((blockFactor I : ℝ) + 1) * ((b : ℝ) + 1)^p⌋₊

/-- One program supplies both the probability guarantee and the
work bound. A failure tape may cause rejection. Every returned
flow, on any prescribed tape, comes with a valid price certificate. -/
theorem blockConvexFlowProgram (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
        (h : Valid I f₀ L ε δ) (c : Costs I) (T : ℕ) (hc : ∀ u, c.Priced u T),
      let n := bitBudget h a
      let execute := fieldProgram h a c hc
      (fairBits n).toOuterMeasure {bits | (run (execute bits)).1 = none} ≤
          ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) ∧
      ∀ bits : List Bool, bits.length = n →
        (execute bits).Within (fun _ => 1) (allowance C p I f₀ L ε δ T) ∧
        (run (execute bits)).2 ≤ n ∧
        ∀ o, (run (execute bits)).1 = some o →
          I.StrictlyFeasible o.flow ∧
          I.objective o.flow ≤ (1 + ε) * I.lowerBound o.flow o.price + δ ∧
          I.lowerBound o.flow o.price ≤ I.OPT ∧
          I.objective o.flow ≤ (1 + ε) * I.OPT + δ := by
  obtain ⟨C,hC,p,hp⟩ := Execution.Regularizer.totalFee_le a
  refine ⟨C,hC,p,?_⟩
  intro I f₀ L ε δ h c T hc n execute
  constructor
  · have hf := solve_none h a
    rw [← fieldProgram_law h a c hc, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply] at hf
    exact hf
  intro bits hn
  refine ⟨?_,?_⟩
  · unfold execute fieldProgram
    split
    next hm =>
      have hl : (bits.map Bool.toNat).length = Tape.Installed.installedBudget a (h.problem hm) := by
        rw [List.length_map, hn]
        exact dif_pos hm
      have hu := driver_within (h.problem hm) a (joinedCosts f₀ c) (T := T) hc I.n
        (inputScale h hm c) _ hl
      exact (hu.mono (Nat.le_floor (hp (h.problem hm) T))).bind (m := 0)
        fun _ => Method.within_pure _ _
    next => exact Method.within_pure _ _
  · unfold execute
    rw [fieldProgram_eq, program_eq h a c bits hn]
    exact (blockConvexFlowWithBits h a).2 bits hn

end Formalgo.Algorithms.BlockConvexFlow

import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Arithmetic
import BlockFlow.Ipm.Nonlinear.Adaptive.Total

set_option linter.all false

/-! # Work of all numerical refinements of the tape solver

The price includes the gradient table, sparse system, cached
coordinate updates, rounded local solves, retry tests and final
primal and price updates. The sampler and controller are outside
this bound. The input may declare empty blocks. The last term
accounts for scanning all K declared blocks on each refinement.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Engine BlockFlow.Spec Ipm.Nonlinear Adaptive

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

/-- Price a piecewise-linear regularizer or inverse query at the
common precision allowance. The remaining scalar queries cost one. -/
noncomputable def scalarPrice (I : BlockInstance) (f₀ : Fin I.m → ℝ) (L ε δ : ℝ) (a : ℕ) :=
  Work.precisionFactor a * Gen.scaleBits (max 2 (I.R f₀ L ε δ))

/-- The method has the public output law and the arithmetic bound
holds on every tape, including those on which the solver rejects.
For K ≤ m the extra term is at most the first term. -/
theorem blockRefinementWork (a : ℕ) :
    ∃ C : ℝ, ∀ {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
        (h : Valid I f₀ L ε δ) (c : Costs I) (T : ℕ),
      let k := max 1 I.arity
      let b := Gen.scaleBits (max 2 (I.R f₀ L ε δ))
      let q := scalarPrice I f₀ L ε δ a
      c.Priced q T →
      (fairBits (bitBudget h a)).map (fun bits => (evalExact (withCosts h a c bits)).1) =
        solve h a ∧
      ∀ bits, ((withCosts h a c bits).link exact).Within (opFee q)
        ⌊C * (↑((I.m * k^2 * (k^2 + T) + I.K * (1 + T) : ℕ)) : ℝ) *
          (L / Real.sqrt ε) * (b : ℝ)^29⌋₊ := by
  refine ⟨Sparse.Bounds.totalCoefficient a, ?_⟩
  intro I f₀ L ε δ h c T k b q hp
  refine ⟨withCosts_law h a c, fun bits => ?_⟩
  unfold withCosts
  split
  next hm =>
    dsimp only
    rw [Method.link_bind]
    exact (total_within (h.problem hm) a T (Tape.Installed.source (h.problem hm) a)
      (joinedCosts f₀ c) q le_rfl hp (bits.map Bool.toNat) 0).bind (m := 0)
        fun _ => Method.within_pure _ _
  next => exact (Method.within_pure _ _).mono (Nat.zero_le _)

end Formalgo.Algorithms.BlockConvexFlow

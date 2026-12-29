import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.JointWork

set_option linter.all false

/-! # Near-linear arithmetic work for block-convex flow

This is the case of Theorem 1.1 in which each block has a group.
All tape bits count, including unused bits. Every arithmetic
request costs one. The work measure does not include general
memory access or control. See `Statement.lean` for empty blocks. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Ipm.Nonlinear Adaptive Execution.Field

/-- For any fixed failure exponent, one bound works for all input
networks and all local cost routines of price T. The returned
price vector gives a checkable lower bound on the optimum. -/
theorem blockConvexFlowInNearLinearWork (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
        (h : Valid I f₀ L ε δ) (_ : Function.Surjective I.block)
        (c : Costs I) (T : ℕ) (hc : ∀ u, c.Priced u T),
      let b := bitBudget h a
      let alg := fieldProgram h a c hc
      (fairBits b).toOuterMeasure {bits | (run (alg bits)).1 = none} ≤
        ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a) ∧
      ∀ bits : List Bool, bits.length = b →
        (alg bits).Accounts (fun _ => 1) (fun _ t =>
          (b : ℝ) + t ≤ nearLinearWork C p I f₀ L ε δ T) ∧
        ∀ o, (run (alg bits)).1 = some o →
          I.StrictlyFeasible o.flow ∧
          I.objective o.flow ≤ (1 + ε) * I.lowerBound o.flow o.price + δ ∧
          I.lowerBound o.flow o.price ≤ Ipm.Certificate.dual I o.price ∧
          Ipm.Certificate.dual I o.price ≤ I.OPT ∧
          I.objective o.flow ≤ (1 + ε) * I.OPT + δ := by
  obtain ⟨A,hA,j,hj⟩ := blockConvexFlowProgram a
  obtain ⟨C,hC,p,hp⟩ := jointWork a A hA j
  refine ⟨C,hC,p,?_⟩
  intro I f₀ L ε δ h full c T hc b alg
  obtain ⟨hf,hw⟩ := hj h c T hc
  refine ⟨hf,?_⟩
  intro bits hb
  obtain ⟨ht,_,ho⟩ := hw bits hb
  constructor
  · exact ht.weaken (fun _ _ hu =>
      (add_le_add le_rfl (Nat.cast_le.mpr hu)).trans (hp h (blocks_le_edges full) T))
  · intro o he
    obtain ⟨hi,hl,_,hop⟩ := ho o he
    exact ⟨hi,hl,BlockInstance.lowerBound_le_dual h.smooth hi o.price,
      Ipm.Certificate.dual_le_OPT I o.price ⟨_,h.start.feasible⟩,hop⟩

end Formalgo.Algorithms.BlockConvexFlow

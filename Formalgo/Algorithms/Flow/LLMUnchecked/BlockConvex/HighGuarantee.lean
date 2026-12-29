import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighProgramRandom

set_option linter.all false

/-! # High powers with a fixed failure exponent

For a family of inputs with at most max(2,m)^b search calls,
one set of constants covers all inputs. Each call gets fresh fair
bits, even when the next scale depends on earlier results.
The objective comparison has no additive error.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise Engine HighProgram

theorem highPowersProgram (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∃ D : ℝ, 0 < D ∧ ∃ j : ℕ,
      ∀ {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
        {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
        (x : PowerInput N F p L ε) (c : Services.BaseCosts F) (T : ℕ)
        (hc : ∀ u, c.Priced u T) {lower upper : ℝ} (hl : 0 < lower)
        (hb : (sInf (Search.costSet N.Feasible (F.loads N) p)) ^ (1 / (p : ℝ)) ∈
          Set.Icc lower upper),
      let alg := x.fixedProgram c hc (a + b) hl (hb.1.trans hb.2)
      let calls := Search.calls p lower upper
      calls ≤ (max 2 m)^b →
      Almost (alg.interpret provide)
        (fun f => N.Feasible f ∧ ∀ g, N.Feasible g →
          ∑ B, (F.loads N f B) ^ p ≤ (1 + ε) * ∑ B, (F.loads N g B) ^ p)
        (ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a)) ∧
      alg.Within scalarFee (highFee m J K p T (x.searchAllowance C d T lower) lower upper) ∧
      alg.Within bitFee (calls * x.searchBitAllowance D j lower) ∧
      alg.Within drawFee calls := by
  obtain ⟨C,hC,d,hw⟩ := fixedProgram_work (a+b)
  obtain ⟨D,hD,j,ht⟩ := fixedProgram_randomness (a+b)
  refine ⟨C,hC,d,D,hD,j,?_⟩
  intro n m J K N P F p L ε x c T hc lower upper hl hb alg calls hcalls
  obtain ⟨h₁,h₂⟩ := hw x c T hc hl (hb.1.trans hb.2)
  refine ⟨?_,h₁,ht x c T hc hl (hb.1.trans hb.2),h₂⟩
  unfold alg
  rw [x.fixedProgram_law c hc]
  have hf : N.Feasible x.start :=
    ⟨fun e => ⟨(x.interior.1 e).1.le, (x.interior.1 e).2.le⟩, x.interior.2⟩
  have hn : ∀ f, N.Feasible f → ∀ B, 0 ≤ F.loads N f B := fun _ h => F.loads_nonneg N h
  have hs := Search.ScaleBounds.of_root x.exponent hl (hb.1.trans hb.2) hn
    ⟨_, hf⟩ hb.1 hb.2
  have h := Search.search_almost _ (x.query_almost (a+b)) hs hn
    x.exponent x.relative.1.le x.relative.2
  exact h.trans (callRisk m a b calls (by exact_mod_cast hcalls))

end Formalgo.Algorithms.BlockConvexFlow.PowerInput

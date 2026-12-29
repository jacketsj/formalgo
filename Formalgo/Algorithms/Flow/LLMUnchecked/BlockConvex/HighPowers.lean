import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.ScaledTrial
import BlockFlow.Applications.Scaling.Search.Risk
import BlockFlow.Applications.Scaling.Search.Root

set_option linter.all false

/-! # Scaling high powers to remove additive error

Lemma 7.1. Positive bounds on the p-th root of the optimum initialize
the search. Every query uses the same input flow and a fresh trial.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise Gen Engine

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}

-- Sketch: The extra exponent covers the number of adaptive queries.
theorem callRisk (m a b t : ℕ) (hc : (t:ℝ) ≤ max 2 (m:ℝ)^b) :
    (t : ENNReal) * ENNReal.ofReal (1 / max 2 (m : ℝ) ^ (a + b)) ≤
      ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a) := by
  let M : ℝ := max 2 (m : ℝ)
  have hM : 2 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have ht : (t : ℝ) ≤ M ^ b := hc
  have he : (t : ℝ) * (1 / M ^ (a + b)) ≤ 1 / M ^ a := by
    rw [pow_add, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have h := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at h
  exact h

noncomputable def searchWith (_x : PowerInput N F p L ε) (query : ℕ → ℝ → PMF (Fin m → ℝ))
    (lower upper : ℝ) (a : ℕ) :=
  let t := Search.calls p lower upper
  Search.search (F.loads N) p (query (a + scaleBits t)) lower upper

/-- The comparison holds against every feasible flow, with no
additive error. The bounds concern the original objective. -/
theorem highPowers_of_query (x : PowerInput N F p L ε) (lower upper : ℝ) (a : ℕ)
    (query : ℕ → ℝ → PMF (Fin m → ℝ))
    (hq : ∀ b r, 0 < r → Almost (query b r) (Search.Good N.Feasible (F.loads N) p ε r)
      (ENNReal.ofReal (1 / max 2 (m : ℝ) ^ b)))
    (hl : 0 < lower)
    (hb : (sInf (Search.costSet N.Feasible (F.loads N) p)) ^ (1 / (p : ℝ)) ∈
      Set.Icc lower upper) :
    Almost (searchWith x query lower upper a)
      (fun f => N.Feasible f ∧ ∀ g, N.Feasible g →
        ∑ B, (F.loads N f B) ^ p ≤ (1 + ε) * ∑ B, (F.loads N g B) ^ p)
      (ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a)) := by
  have hf : N.Feasible x.start :=
    ⟨fun e => ⟨(x.interior.1 e).1.le, (x.interior.1 e).2.le⟩, x.interior.2⟩
  have hn : ∀ f, N.Feasible f → ∀ B, 0 ≤ F.loads N f B := fun _ h => F.loads_nonneg N h
  have hs := Search.ScaleBounds.of_root x.exponent hl (hb.1.trans hb.2) hn
    ⟨_, hf⟩ hb.1 hb.2
  let t := Search.calls p lower upper
  have h := Search.search_almost _ (hq (a + scaleBits t)) hs hn
    x.exponent x.relative.1.le x.relative.2
  exact h.trans (callRisk m a (scaleBits t) t ((le_dyadicScale t).trans
    (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _)))


noncomputable def scaledFlow (x : PowerInput N F p L ε) (lower upper : ℝ) (a : ℕ) :=
  let t := Search.calls p lower upper
  Search.search (F.loads N) p (x.query (a + scaleBits t)) lower upper

/-- The comparison holds against every feasible flow, with no
additive error. The bounds concern the original objective. -/
theorem highPowers (x : PowerInput N F p L ε) (lower upper : ℝ) (a : ℕ)
    (hl : 0 < lower)
    (hb : (sInf (Search.costSet N.Feasible (F.loads N) p)) ^ (1 / (p : ℝ)) ∈
      Set.Icc lower upper) :
    Almost (scaledFlow x lower upper a)
      (fun f => N.Feasible f ∧ ∀ g, N.Feasible g →
        ∑ B, (F.loads N f B) ^ p ≤ (1 + ε) * ∑ B, (F.loads N g B) ^ p)
      (ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a)) := by
  exact highPowers_of_query x lower upper a x.query x.query_almost hl hb

end Formalgo.Algorithms.BlockConvexFlow

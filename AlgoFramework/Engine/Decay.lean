import Engine.GreedyPolicy

/-! One local expectation argument, two execution strategies.
The process may be replaced by a concrete representation via a projection. -/
namespace Engine.Stochastic
open Independent

variable {Ω S C I : Type} [Fintype Ω] {p : Process Ω S} {law : Law Ω}
    {q : ℚ} {V : S → ℚ}

structure Decay (p : Process Ω S) (law : Law Ω) (q : ℚ) (V : S → ℚ) : Prop where
  factor : 0 ≤ q ∧ q < 1
  nonneg : ∀ s, 0 ≤ V s
  floor : ∀ s, p.stop s = false → 1 ≤ V s
  contracts : ∀ s, p.stop s = false →
    ∑ w, law.mass w * V (p.step s w) ≤ q * V s

namespace Decay

/-- Linearity reduces a global expectation to a bound per summand. -/
theorem of_sum [Fintype I] (term : S → I → ℚ)
    (factor : 0 ≤ q ∧ q < 1) (nonneg : ∀ s i, 0 ≤ term s i)
    (floor : ∀ s, p.stop s = false → 1 ≤ ∑ i, term s i)
    (local_bound : ∀ s i, p.stop s = false →
      ∑ w, law.mass w * term (p.step s w) i ≤ q * term s i) :
    Decay p law q (fun s => ∑ i, term s i) where
  factor := factor
  nonneg s := Finset.sum_nonneg fun i _ => nonneg s i
  floor := floor
  contracts s h := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => local_bound s i h

/-- Replace the state without repeating any expectation calculation. -/
theorem transfer (h : Decay p law q V) (d : Process Ω C) (view : C → S)
    (stop : ∀ c, d.stop c = p.stop (view c))
    (step : ∀ c w, d.stop c = false → view (d.step c w) = p.step (view c) w) :
    Decay d law q (V ∘ view) where
  factor := h.factor
  nonneg c := h.nonneg _
  floor c hc := h.floor _ ((stop c).symm.trans hc)
  contracts c hc := by
    simpa only [Function.comp_apply,fun w => step c w hc] using
      h.contracts _ ((stop c).symm.trans hc)

def certificate (h : Decay p law q V) : Certificate p law S where
  project := id
  potential := V
  nonneg := h.nonneg
  factor := q
  factor_nonneg := h.factor.1
  factor_lt_one := h.factor.2
  failure_floor := h.floor
  step_bound s hs := by
    refine le_trans (Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left ?_ (law.nonneg w)) (h.contracts s hs)
    unfold masked
    split
    · exact h.nonneg _
    · exact le_rfl

theorem random (h : Decay p law q V) (n : ℕ) (s : S) :
    p.failureProbability law n s ≤ V s * q ^ n :=
  h.certificate.failureProbability_le n s

theorem greedy (h : Decay p law q V) {actions : List Ω}
    (cover : ∀ x, x ∈ actions) {n : ℕ} {s : S} (enough : V s * q ^ n < 1) :
    p.stop (GreedyPolicy.run p id V actions n s) = true :=
  GreedyPolicy.run_correct (n := n) (c := s) h.certificate cover enough

end Decay
end Engine.Stochastic

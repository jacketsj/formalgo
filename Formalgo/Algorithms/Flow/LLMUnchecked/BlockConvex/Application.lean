import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Law
import BlockFlow.Applications.Network

set_option linter.all false

/-! # Shared interface for applications

All applications below return flows in the original edge order. The
failure bound uses only the edge count, so it can be read without
unfolding the data scale of a reduction.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow BlockFlow.Applications

variable {n m : ℕ}

/-- Input shared by all objectives on the same network. -/
structure Request (N : Network n m) (ε δ : ℝ) where
  start : Fin m → ℝ
  interior : N.Interior start
  relative : 0 < ε ∧ ε ≤ 1
  additive : 0 < δ

/-- At most this fraction of trials may return no flow. Every
returned flow is interior and competes with all feasible flows. -/
def Optimizes (N : Network n m) (cost : (Fin m → ℝ) → ℝ)
    (ε δ : ℝ) (a : ℕ) (law : PMF (Option (Fin m → ℝ))) : Prop :=
  law none ≤ ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a) ∧
    ∀ f, some f ∈ law.support →
      N.Interior f ∧ ∀ g, N.Feasible g → cost f ≤ (1 + ε) * cost g + δ

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

/-- Shared consequences of any solver law on the original graph. -/
structure FlowLaw (I : BlockInstance) (ε δ : ℝ) (a : ℕ)
    (μ : PMF (Option (Fin I.m → ℝ))) : Prop where
  failure : μ none ≤ ENNReal.ofReal (1 / max 2 (I.m : ℝ) ^ a)
  certified : ∀ {f}, some f ∈ μ.support → ∃ p, I.Certified ε δ f p

theorem projectLaw (_h : Valid I f₀ L ε δ) (a : ℕ)
    (p : PMF (Option (Ipm.Driver.ExitResult I)))
    (risk : p none ≤ ENNReal.ofReal (1 / max 2 (I.R f₀ L ε δ) ^ a))
    (cert : ∀ {o}, some o ∈ p.support → I.Certified ε δ o.flow o.price) :
    FlowLaw I ε δ a (p.map (Option.map Ipm.Driver.ExitResult.flow)) := by
  constructor
  · have hm : (I.m : ℝ) ≤ I.R f₀ L ε δ := by
      unfold BlockInstance.R
      exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg I.n))
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    rw [map_none]
    exact risk.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl hm) a)))
  · intro f hf
    rw [PMF.support_map] at hf
    obtain ⟨_ | out,ho,he⟩ := hf
    · contradiction
    cases Option.some.inj he
    exact ⟨out.price,cert ho⟩

noncomputable def flows (h : Valid I f₀ L ε δ) (a : ℕ) :=
  (solve h a).map (Option.map Ipm.Driver.ExitResult.flow)

theorem projectedFlowLaw (h : Valid I f₀ L ε δ) (a : ℕ) :
    FlowLaw I ε δ a (flows h a) :=
  projectLaw h a _ (solve_none h a) (solve_certified h a)

theorem failure_le (h : Valid I f₀ L ε δ) (a : ℕ) :
    flows h a none ≤ ENNReal.ofReal (1 / max 2 (I.m : ℝ) ^ a) :=
  (projectedFlowLaw h a).failure

theorem flows_certified (h : Valid I f₀ L ε δ) (a : ℕ)
    {f} (hf : some f ∈ (flows h a).support) : ∃ p, I.Certified ε δ f p :=
  (projectedFlowLaw h a).certified hf

end Formalgo.Algorithms.BlockConvexFlow

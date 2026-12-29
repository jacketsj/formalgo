import SdpBounds.Proofs.CoveringAttainment
import SdpBounds.Proofs.ExactMinimax
import SdpBounds.Proofs.SdpBasic

/-!
# Attainment of the two embedding SDPs

The definitions use `sInf` so that the genus-bound proof does not depend on
attainment.  This file proves that the infima are nevertheless genuine
minima, exactly as displayed in Definitions 1.1 and 1.2 of the paper.
-/

open scoped BigOperators

namespace SdpBounds
namespace SdpAttainment

open Multigraph
open FiniteMinimax
open GramFactor
open SdpFromGram
open ExactMinimax
open CoveringAttainment

variable (G : Multigraph)

/-- An attained compact Gram bound has an exact covering potential of no
larger cost. -/
theorem exists_feasible_of_uniform_gram_exact
    (hn : 1 ≤ Fintype.card G.Vertex)
    (ξ B : ℝ) (X : GramMatrix G)
    (hX : X ∈ GramSet G ξ)
    (huniform :
      ∀ a, G.IsFractionalMatching a → payoff G X a ≤ B) :
    ∃ f y,
      G.Feasible f y ∧
      G.PointwiseNormBound ξ f ∧
      G.potentialCost y ≤ B := by
  classical
  letI : Nonempty G.Vertex :=
    Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hn)
  let f : G.Assignment := assignmentOfGram X hX.1
  have hfcenter : ∑ v, f v = 0 :=
    sum_assignmentOfGram_eq_zero X hX.1 hX.2.1
  have hftrace : ∑ v, normSq (f v) = 1 := by
    rw [gram_trace_sum_normSq X hX.1, hX.2.2.1]
  have hfbal : G.PointwiseNormBound ξ f :=
    gram_cap_assignment X hX.1 ξ hX.2.2.2.1
  have hB : 0 ≤ B :=
    bound_nonneg_of_uniform X B huniform
  cases isEmpty_or_nonempty G.Edge with
  | inl hEmpty =>
      let y : G.Potential := 0
      have hfeas : G.Feasible f y := by
        refine ⟨by simp [y], hfcenter, hftrace, ?_⟩
        intro e
        exact isEmptyElim e
      refine ⟨f, y, hfeas, hfbal, ?_⟩
      simpa [Multigraph.potentialCost, y] using hB
  | inr hEdge =>
      letI : Nonempty G.Edge := hEdge
      let d : G.EdgeWeight := fun e => edgeForm G X e
      have hdual :
          ∀ a, G.IsFractionalMatching a →
            ∑ e, a e * d e ≤ B := by
        intro a ha
        simpa only [d, payoff] using huniform a ha
      obtain ⟨y, hy, hedge, hcost⟩ :=
        exists_coveringPotential G d B hdual
      have hfeas : G.Feasible f y := by
        refine ⟨hy, hfcenter, hftrace, ?_⟩
        intro e
        rw [edgeForm_assignmentOfGram X hX.1 e]
        exact hedge e
      exact ⟨f, y, hfeas, hfbal, hcost⟩

/-- Definition 1.2 is a minimum for every `ξ ≥ 1`. -/
theorem exists_centered_minimizer
    (hn : 2 ≤ Fintype.card G.Vertex)
    {ξ : ℝ} (hξ : 1 ≤ ξ) :
    ∃ f y,
      G.Feasible f y ∧
      G.PointwiseNormBound ξ f ∧
      G.potentialCost y = G.gammaXi ξ := by
  obtain ⟨X, hX, huniform, _a, _ha, _hattain⟩ :=
    exists_gramMinimax_attained G hn hξ
  obtain ⟨f, y, hfeas, hbal, hcost⟩ :=
    exists_feasible_of_uniform_gram_exact G (by omega)
      ξ (gramMinimax G ξ) X hX huniform
  have hvalue :
      G.gammaXi ξ = gramMinimax G ξ :=
    gammaXi_eq_gramMinimax G hn hξ
  have hlower :
      G.gammaXi ξ ≤ G.potentialCost y :=
    G.gammaXi_le_of_feasible hfeas hbal
  refine ⟨f, y, hfeas, hbal, le_antisymm ?_ hlower⟩
  simpa only [hvalue] using hcost

/-- At `ξ = 1`, an attained minimizer has every squared norm exactly
`1 / |V|`. -/
theorem exists_pointwiseNorm_minimizer
    (hn : 2 ≤ Fintype.card G.Vertex) :
    ∃ f y,
      G.Feasible f y ∧
      G.PointwiseNormBound 1 f ∧
      G.potentialCost y = G.gammaXi 1 ∧
      ∀ v, normSq (f v) = 1 / Fintype.card G.Vertex := by
  obtain ⟨f, y, hfeas, hbal, hcost⟩ :=
    exists_centered_minimizer G hn (ξ := 1) le_rfl
  exact ⟨f, y, hfeas, hbal, hcost,
    G.normSq_eq_card_inv_of_PointwiseNormBound_one
      (by omega) hfeas.2.2.1 hbal⟩

/-- Definition 1.1 is a minimum. -/
theorem exists_unrestricted_minimizer
    (hn : 2 ≤ Fintype.card G.Vertex) :
    ∃ f y,
      G.Feasible f y ∧
      G.potentialCost y = G.gamma := by
  have hξ :
      (1 : ℝ) ≤ Fintype.card G.Vertex := by
    exact_mod_cast (show 1 ≤ Fintype.card G.Vertex by omega)
  obtain ⟨f, y, hfeas, _hbal, hcost⟩ :=
    exists_centered_minimizer G hn hξ
  refine ⟨f, y, hfeas, ?_⟩
  rw [G.gammaXi_card_eq_gamma (by omega)] at hcost
  exact hcost

end SdpAttainment
end SdpBounds

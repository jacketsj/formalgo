import SdpBounds.Proofs.FallbackGram
import SdpBounds.Proofs.SdpFromGram

/-!
# Exact Gram minimax formulation of both SDPs

The SDP definitions use infima, so the exact finite-dimensional dual can be
stated without hiding an attainment assumption.  `uniformGramBounds` is the
set of upper bounds in the `min_X max_a` problem, while
`pointwiseGramBounds` is the corresponding `max_a min_X` set.  Sion's theorem
proves these sets equal.  The covering-LP Farkas argument then identifies
their common infimum with the original embedding SDP.
-/

open scoped BigOperators

namespace SdpBounds.ExactMinimax

open Multigraph
open FiniteMinimax
open FallbackGram
open GramFactor
open GramWitness
open SdpFromGram

variable (G : Multigraph)

def uniformGramBounds (ξ : ℝ) : Set ℝ :=
  {B | ∃ X ∈ GramSet G ξ,
    ∀ a, G.IsFractionalMatching a → payoff G X a ≤ B}

def pointwiseGramBounds (ξ : ℝ) : Set ℝ :=
  {B | ∀ a, G.IsFractionalMatching a →
    ∃ X ∈ GramSet G ξ, payoff G X a ≤ B}

noncomputable def gramMinimax (ξ : ℝ) : ℝ :=
  sInf (uniformGramBounds G ξ)

theorem uniformGramBounds_nonneg {ξ B : ℝ}
    (hB : B ∈ uniformGramBounds G ξ) :
    0 ≤ B := by
  obtain ⟨X, _hX, huniform⟩ := hB
  exact bound_nonneg_of_uniform X B huniform

theorem bddBelow_uniformGramBounds (ξ : ℝ) :
    BddBelow (uniformGramBounds G ξ) := by
  exact ⟨0, fun _ hB => uniformGramBounds_nonneg G hB⟩

/-- Sion minimax, expressed as equality of all admissible upper bounds. -/
theorem uniformGramBounds_eq_pointwiseGramBounds (ξ : ℝ) :
    uniformGramBounds G ξ = pointwiseGramBounds G ξ := by
  ext B
  constructor
  · rintro ⟨X, hX, huniform⟩
    exact fun a ha => ⟨X, hX, huniform a ha⟩
  · intro hpointwise
    exact exists_uniform_gram G ξ B hpointwise

theorem uniformGramBounds_nonempty
    (hn : 2 ≤ Fintype.card G.Vertex)
    {ξ : ℝ} (hξ : 1 ≤ ξ) :
    (uniformGramBounds G ξ).Nonempty := by
  have hn1 : 1 ≤ Fintype.card G.Vertex := by omega
  by_cases hn2 : Fintype.card G.Vertex = 2
  · obtain ⟨X, hX, hpay⟩ := exists_two_vertex_gram hn2
    exact ⟨2, X, GramSet_mono G hξ hn1 hX, hpay⟩
  · have hn3 : 3 ≤ Fintype.card G.Vertex := by omega
    obtain ⟨X, hX, hpay⟩ := exists_uniform_gram_le_three hn3
    exact ⟨3, X, GramSet_mono G hξ hn1 hX, hpay⟩

/-- The compact `min_X max_a` problem attains its value.  The same saddle
point also supplies a fractional matching at which the value is attained. -/
theorem exists_gramMinimax_attained
    (hn : 2 ≤ Fintype.card G.Vertex)
    {ξ : ℝ} (hξ : 1 ≤ ξ) :
    ∃ X ∈ GramSet G ξ,
      (∀ a, G.IsFractionalMatching a →
        payoff G X a ≤ gramMinimax G ξ) ∧
      ∃ a, G.IsFractionalMatching a ∧
        payoff G X a = gramMinimax G ξ := by
  have hUne := uniformGramBounds_nonempty G hn hξ
  obtain ⟨B₀, hB₀⟩ := hUne
  obtain ⟨X₀, hX₀, _huniform₀⟩ := hB₀
  obtain ⟨X, hX, a, ha, hsaddle⟩ :=
    exists_gram_saddle G ξ ⟨X₀, hX₀⟩
  let B : ℝ := payoff G X a
  have hXB : B ∈ uniformGramBounds G ξ := by
    refine ⟨X, hX, ?_⟩
    intro b hb
    exact hsaddle X hX b hb
  have hBleast :
      ∀ C ∈ uniformGramBounds G ξ, B ≤ C := by
    intro C hC
    obtain ⟨Y, hY, hYC⟩ := hC
    exact (hsaddle Y hY a ha).trans (hYC a ha)
  have hBeq : B = gramMinimax G ξ := by
    apply le_antisymm
    · exact le_csInf (uniformGramBounds_nonempty G hn hξ) hBleast
    · exact csInf_le (bddBelow_uniformGramBounds G ξ) hXB
  refine ⟨X, hX, ?_, a, ha, ?_⟩
  · intro b hb
    rw [← hBeq]
    exact hsaddle X hX b hb
  · exact hBeq

/-- Every Gram point gives an actual centered feasible point (with a coarse
constant potential).  This supplies nonemptiness for the primal infimum. -/
theorem exists_feasible_of_GramSet
    {ξ : ℝ} (X : GramMatrix G) (hX : X ∈ GramSet G ξ) :
    ∃ f y, G.Feasible f y ∧ G.PointwiseNormBound ξ f := by
  let f : G.Assignment := assignmentOfGram X hX.1
  let y : G.Potential := fun _ => 2
  have hfcenter : ∑ v, f v = 0 :=
    sum_assignmentOfGram_eq_zero X hX.1 hX.2.1
  have hftrace : ∑ v, normSq (f v) = 1 := by
    rw [SdpFromGram.gram_trace_sum_normSq X hX.1, hX.2.2.1]
  have hfbal : G.PointwiseNormBound ξ f :=
    gram_cap_assignment X hX.1 ξ hX.2.2.2.1
  have hedge (e : G.Edge) :
      normSq (f (G.source e) - f (G.target e)) ≤
        y (G.source e) + y (G.target e) := by
    rw [edgeForm_assignmentOfGram X hX.1 e]
    have hss := hX.2.2.2.2 (G.source e) (G.source e)
    have htt := hX.2.2.2.2 (G.target e) (G.target e)
    have hst := hX.2.2.2.2 (G.source e) (G.target e)
    change edgeForm G X e ≤ 2 + 2
    unfold edgeForm
    linarith [le_abs_self (X (G.source e) (G.source e)),
      le_abs_self (X (G.target e) (G.target e)),
      neg_le_of_abs_le hst]
  exact ⟨f, y, ⟨by intro v; norm_num [y],
    hfcenter, hftrace, hedge⟩, hfbal⟩

theorem pointwiseNormValues_nonempty
    (hn : 2 ≤ Fintype.card G.Vertex)
    {ξ : ℝ} (hξ : 1 ≤ ξ) :
    (G.pointwiseNormValues ξ).Nonempty := by
  obtain ⟨B, X, hX, _hpay⟩ :=
    uniformGramBounds_nonempty G hn hξ
  obtain ⟨f, y, hfeas, hbal⟩ :=
    exists_feasible_of_GramSet G X hX
  exact ⟨G.potentialCost y, f, y, hfeas, hbal, rfl⟩

/-- A concrete feasible SDP pair supplies a uniform Gram upper bound of the
same cost; this is covering-LP weak duality. -/
theorem uniformGramBound_of_feasible
    {ξ : ℝ} {f : G.Assignment} {y : G.Potential}
    (hfeas : G.Feasible f y) (hbal : G.PointwiseNormBound ξ f) :
    G.potentialCost y ∈ uniformGramBounds G ξ := by
  let X : GramMatrix G := gramOf f
  have hX : X ∈ GramSet G ξ :=
    gramOf_mem_GramSet ξ f hfeas.2.1 hfeas.2.2.1 hbal
  refine ⟨X, hX, ?_⟩
  intro a ha
  rw [show payoff G X a = G.weightedEnergy a f by
    exact payoff_gramOf f a]
  exact G.weightedEnergy_le_potentialCost
    a ha f y hfeas.1 hfeas.2.2.2

/-- Proposition 2.2, first equality: the centered embedding SDP is exactly
the compact Gram `min max` value. -/
theorem gammaXi_eq_gramMinimax
    (hn : 2 ≤ Fintype.card G.Vertex)
    {ξ : ℝ} (hξ : 1 ≤ ξ) :
    G.gammaXi ξ = gramMinimax G ξ := by
  have hUne := uniformGramBounds_nonempty G hn hξ
  have hUbdd := bddBelow_uniformGramBounds G ξ
  apply le_antisymm
  · apply (le_csInf_iff hUbdd hUne).2
    intro B hB
    obtain ⟨X, hX, huniform⟩ := hB
    exact gammaXi_le_of_uniform_gram
      (by omega) ξ B X hX huniform
  · have hBne := pointwiseNormValues_nonempty G hn hξ
    apply (le_csInf_iff (G.bddBelow_pointwiseNormValues ξ) hBne).2
    intro c hc
    obtain ⟨f, y, hfeas, hbal, rfl⟩ := hc
    exact csInf_le hUbdd
      (uniformGramBound_of_feasible G hfeas hbal)

/-- Proposition 2.2, full minimax equality in upper-bound form. -/
theorem gammaXi_eq_pointwiseMinimax
    (hn : 2 ≤ Fintype.card G.Vertex)
    {ξ : ℝ} (hξ : 1 ≤ ξ) :
    G.gammaXi ξ = sInf (pointwiseGramBounds G ξ) := by
  rw [← uniformGramBounds_eq_pointwiseGramBounds G ξ]
  exact gammaXi_eq_gramMinimax G hn hξ

/-- Proposition 2.1 in Gram form.  At `ξ = |V|` the pointwise cap is
automatic, so this is the unrestricted SDP dual/minimax identity. -/
theorem gamma_eq_gramMinimax
    (hn : 2 ≤ Fintype.card G.Vertex) :
    G.gamma =
      gramMinimax G (Fintype.card G.Vertex) := by
  rw [← G.gammaXi_card_eq_gamma (by omega)]
  exact gammaXi_eq_gramMinimax G hn (by exact_mod_cast (show
    1 ≤ Fintype.card G.Vertex by omega))

theorem gamma_eq_pointwiseMinimax
    (hn : 2 ≤ Fintype.card G.Vertex) :
    G.gamma =
      sInf (pointwiseGramBounds G (Fintype.card G.Vertex)) := by
  rw [← uniformGramBounds_eq_pointwiseGramBounds G _]
  exact gamma_eq_gramMinimax G hn

end SdpBounds.ExactMinimax

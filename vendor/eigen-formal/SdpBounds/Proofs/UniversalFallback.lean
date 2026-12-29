import SdpBounds.Proofs.FallbackGram
import SdpBounds.Proofs.SdpFromGram

/-!
# Unconditional fallback bounds

These bounds require no surface construction.  They close the regime where
the genus factor is already at least the vertex count and isolate the
geometric argument to the genuinely asymptotic regime `g + 1 < |V|`.
-/

namespace SdpBounds
namespace UniversalFallback

open Multigraph
open FiniteMinimax FallbackGram SdpFromGram

variable {G : Multigraph}

private theorem exists_GramSet_one
    (hn : 2 ≤ Fintype.card G.Vertex) :
    ∃ X : GramMatrix G, X ∈ GramSet G 1 := by
  by_cases hn2 : Fintype.card G.Vertex = 2
  · obtain ⟨X, hX, _⟩ := exists_two_vertex_gram (G := G) hn2
    exact ⟨X, hX⟩
  · obtain ⟨X, hX, _⟩ :=
      exists_uniform_gram_le_three (G := G) (by omega)
    exact ⟨X, hX⟩

private theorem gamma_le_of_GramSet_one
    (hn : 1 ≤ Fintype.card G.Vertex)
    (X : GramMatrix G) (hX : X ∈ GramSet G 1)
    (huniform :
      ∀ a, G.IsFractionalMatching a → payoff G X a ≤ 3) :
    G.gamma ≤ 3 :=
  gamma_le_of_uniform_gram hn 3 X hX.1 hX.2.1 hX.2.2.1
    hX.2.2.2.2 huniform

/-- Every graph with at least two vertices satisfies the graph-independent
unrestricted bound `γ ≤ 3`. -/
theorem gamma_le_three
    (hn : 2 ≤ Fintype.card G.Vertex) :
    G.gamma ≤ 3 := by
  by_cases hn2 : Fintype.card G.Vertex = 2
  · obtain ⟨X, hX, hpay⟩ := exists_two_vertex_gram hn2
    apply gamma_le_of_GramSet_one (by omega) X hX
    intro a ha
    exact (hpay a ha).trans (by norm_num)
  · have hn3 : 3 ≤ Fintype.card G.Vertex := by omega
    obtain ⟨X, hX, hpay⟩ := exists_uniform_gram_le_three hn3
    exact gamma_le_of_GramSet_one (by omega) X hX hpay

/-- Every graph with at least two vertices satisfies the graph-independent
centered bound `γξ ≤ 3` for every `ξ ≥ 1`. -/
theorem gammaXi_le_three
    (hn : 2 ≤ Fintype.card G.Vertex)
    {ξ : ℝ} (hξ : 1 ≤ ξ) :
    G.gammaXi ξ ≤ 3 := by
  obtain ⟨X, hX, hpay⟩ :
      ∃ X ∈ GramSet G 1,
        ∀ a, G.IsFractionalMatching a → payoff G X a ≤ 3 := by
    by_cases hn2 : Fintype.card G.Vertex = 2
    · obtain ⟨X, hX, hpay⟩ := exists_two_vertex_gram hn2
      exact ⟨X, hX, fun a ha => (hpay a ha).trans (by norm_num)⟩
    · exact exists_uniform_gram_le_three (by omega)
  have hXξ : X ∈ GramSet G ξ :=
    GramSet_mono G hξ (by omega) hX
  exact gammaXi_le_of_uniform_gram (by omega) ξ 3 X hXξ hpay

/-- An edgeless graph has unrestricted SDP value at most zero.  This is proved
through the same literal Gram/minimax bridge as the general finite
argument; the payoff sum itself is empty. -/
theorem gamma_le_zero_of_isEmpty_edge
    [IsEmpty G.Edge]
    (hn : 2 ≤ Fintype.card G.Vertex) :
    G.gamma ≤ 0 := by
  obtain ⟨X, hX⟩ := exists_GramSet_one (G := G) hn
  apply gamma_le_of_uniform_gram (G := G) (by omega)
    0 X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.2
  intro a ha
  simp [payoff]

/-- An edgeless graph has every `ξ ≥ 1` centered SDP value at most zero. -/
theorem gammaXi_le_zero_of_isEmpty_edge
    [IsEmpty G.Edge]
    (hn : 2 ≤ Fintype.card G.Vertex)
    {ξ : ℝ} (hξ : 1 ≤ ξ) :
    G.gammaXi ξ ≤ 0 := by
  obtain ⟨X, hX⟩ := exists_GramSet_one (G := G) hn
  have hXξ : X ∈ GramSet G ξ :=
    GramSet_mono G hξ (by omega) hX
  apply gammaXi_le_of_uniform_gram (G := G) (by omega)
    ξ 0 X hXξ
  intro a ha
  simp [payoff]

/-- The unrestricted headline estimate is unconditional when the vertex count
is no larger than `g+1`. -/
theorem gamma_le_three_genus_div_card
    {g : ℕ}
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hsmall : Fintype.card G.Vertex ≤ g + 1) :
    G.gamma ≤
      3 * (g + 1) / Fintype.card G.Vertex := by
  refine (gamma_le_three hn).trans ?_
  have hnR : (0 : ℝ) < Fintype.card G.Vertex := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hn)
  apply (le_div_iff₀ hnR).2
  have hsmallR :
      (Fintype.card G.Vertex : ℝ) ≤ (g : ℝ) + 1 := by
    exact_mod_cast hsmall
  nlinarith

/-- The centered headline estimate is unconditional when the vertex count is
no larger than `g+1`. -/
theorem gammaXi_le_three_genus_div_card
    {g : ℕ} {ξ : ℝ}
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hξ : 1 ≤ ξ)
    (hsmall : Fintype.card G.Vertex ≤ g + 1) :
    G.gammaXi ξ ≤
      3 * (g + 1) / Fintype.card G.Vertex := by
  refine (gammaXi_le_three hn hξ).trans ?_
  have hnR : (0 : ℝ) < Fintype.card G.Vertex := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hn)
  apply (le_div_iff₀ hnR).2
  have hsmallR :
      (Fintype.card G.Vertex : ℝ) ≤ (g : ℝ) + 1 := by
    exact_mod_cast hsmall
  nlinarith

end UniversalFallback
end SdpBounds

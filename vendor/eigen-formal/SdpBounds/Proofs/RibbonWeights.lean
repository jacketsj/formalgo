import SdpBounds.Proofs.WeightedGraph

/-!
# Strictly positive ribbon widths

The paper omits zero-weight edges from the ribbon surface.  An equivalent and
formally cleaner construction keeps the entire certified rotation system:
give every edge a small positive padding and use half of its fractional-
matching weight.  The padded widths still occupy at most `3/4` of the
available side at every vertex, and the original weight is at most twice the
padded width.  Consequently the square-and-band estimate loses only a
universal factor two, while no deletion theorem for rotation systems is
needed.
-/

open scoped BigOperators

namespace SdpBounds
namespace Multigraph

variable (G : Multigraph)

/-- A positive width for every edge. -/
noncomputable def paddedWidth [Nonempty G.Edge]
    (a : G.EdgeWeight) : G.EdgeWeight :=
  fun e => a e / 2 + 1 / (4 * Fintype.card G.Edge)

theorem paddedWidth_pos [Nonempty G.Edge]
    {a : G.EdgeWeight} (ha : G.IsFractionalMatching a) (e : G.Edge) :
    0 < G.paddedWidth a e := by
  unfold paddedWidth
  have hm : (0 : ℝ) < Fintype.card G.Edge := by
    exact_mod_cast Fintype.card_pos
  exact add_pos_of_nonneg_of_pos
    (div_nonneg (ha.1 e) (by norm_num))
    (by positivity)

theorem edgeWeight_le_two_mul_paddedWidth [Nonempty G.Edge]
    {a : G.EdgeWeight} (_ha : G.IsFractionalMatching a) (e : G.Edge) :
    a e ≤ 2 * G.paddedWidth a e := by
  unfold paddedWidth
  have hm : (0 : ℝ) < Fintype.card G.Edge := by
    exact_mod_cast Fintype.card_pos
  have hpad : 0 ≤ 1 / (4 * (Fintype.card G.Edge : ℝ)) := by
    positivity
  linarith

theorem weightedDegree_paddedWidth_le [Nonempty G.Edge]
    {a : G.EdgeWeight} (ha : G.IsFractionalMatching a) (v : G.Vertex) :
    G.weightedDegree (G.paddedWidth a) v ≤ 3 / 4 := by
  let I : Finset G.Edge :=
    Finset.univ.filter fun e => G.Incident v e
  have hmN : 0 < Fintype.card G.Edge := Fintype.card_pos
  have hm : (0 : ℝ) < Fintype.card G.Edge := by
    exact_mod_cast hmN
  have hIcardN : I.card ≤ Fintype.card G.Edge :=
    I.card_le_univ
  have hIcard :
      (I.card : ℝ) ≤ Fintype.card G.Edge := by
    exact_mod_cast hIcardN
  have hdegree :
      G.weightedDegree a v ≤ 1 := ha.2 v
  change
    (∑ e ∈ I, (a e / 2 + 1 / (4 * Fintype.card G.Edge))) ≤
      3 / 4
  rw [Finset.sum_add_distrib]
  have ha_sum :
      (∑ e ∈ I, a e / 2) = G.weightedDegree a v / 2 := by
    unfold weightedDegree I
    rw [Finset.sum_div]
  have hpad_sum :
      (∑ _e ∈ I, 1 / (4 * (Fintype.card G.Edge : ℝ))) =
        I.card / (4 * Fintype.card G.Edge) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [ha_sum, hpad_sum]
  have hratio :
      (I.card : ℝ) / (4 * Fintype.card G.Edge) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) <
      4 * Fintype.card G.Edge)).2
    nlinarith
  linarith

theorem weightedDegree_paddedWidth_le_one [Nonempty G.Edge]
    {a : G.EdgeWeight} (ha : G.IsFractionalMatching a) (v : G.Vertex) :
    G.weightedDegree (G.paddedWidth a) v ≤ 1 :=
  (G.weightedDegree_paddedWidth_le ha v).trans (by norm_num)

end Multigraph
end SdpBounds

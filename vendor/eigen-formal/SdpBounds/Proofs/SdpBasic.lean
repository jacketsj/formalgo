import SdpBounds.Proofs.Internal.EmbeddingSDP
import SdpBounds.Proofs.Internal.RotationSystem

/-!
# Elementary facts about the two SDP definitions

This file proves lower boundedness, witness upper bounds, monotonicity in the
center parameter, and the exact-center consequence at `ξ = 1`.
-/

open scoped BigOperators

namespace SdpBounds
namespace Multigraph

variable (G : Multigraph)

theorem potentialCost_nonneg {y : G.Potential} (hy : ∀ v, 0 ≤ y v) :
    0 ≤ G.potentialCost y :=
  Finset.sum_nonneg fun v _ => hy v

theorem bddBelow_unpointwiseNormValues : BddBelow G.unpointwiseNormValues := by
  refine ⟨0, ?_⟩
  rintro c ⟨f, y, hfeas, rfl⟩
  exact G.potentialCost_nonneg hfeas.1

theorem bddBelow_pointwiseNormValues (ξ : ℝ) :
    BddBelow (G.pointwiseNormValues ξ) := by
  refine ⟨0, ?_⟩
  rintro c ⟨f, y, hfeas, _hbal, rfl⟩
  exact G.potentialCost_nonneg hfeas.1

/-- Any feasible unrestricted pair gives an upper bound on `γ`. -/
theorem gamma_le_of_feasible {f : G.Assignment} {y : G.Potential}
    (h : G.Feasible f y) :
    G.gamma ≤ G.potentialCost y := by
  apply csInf_le G.bddBelow_unpointwiseNormValues
  exact ⟨f, y, h, rfl⟩

/-- Any feasible centered pair gives an upper bound on `γξ`. -/
theorem gammaXi_le_of_feasible {ξ : ℝ} {f : G.Assignment}
    {y : G.Potential} (h : G.Feasible f y) (hbal : G.PointwiseNormBound ξ f) :
    G.gammaXi ξ ≤ G.potentialCost y := by
  apply csInf_le (G.bddBelow_pointwiseNormValues ξ)
  exact ⟨f, y, h, hbal, rfl⟩

theorem pointwiseNormValues_mono {ξ η : ℝ} (hξη : ξ ≤ η)
    (hn : 0 < Fintype.card G.Vertex) :
    G.pointwiseNormValues ξ ⊆ G.pointwiseNormValues η := by
  rintro c ⟨f, y, hfeas, hbal, rfl⟩
  refine ⟨f, y, hfeas, ?_, rfl⟩
  intro v
  exact (hbal v).trans (div_le_div_of_nonneg_right hξη (by positivity))

/-- Relaxing the pointwise cap can only decrease the SDP value, provided the
tighter feasible set is nonempty. -/
theorem gammaXi_antitone {ξ η : ℝ} (hξη : ξ ≤ η)
    (hn : 0 < Fintype.card G.Vertex)
    (hne : (G.pointwiseNormValues ξ).Nonempty) :
    G.gammaXi η ≤ G.gammaXi ξ := by
  apply csInf_le_csInf (G.bddBelow_pointwiseNormValues η) hne
  exact G.pointwiseNormValues_mono hξη hn

/-- At `ξ = |V|` the pointwise constraint is automatic, so the centered and
unrestricted feasible-value sets coincide exactly. -/
theorem pointwiseNormValues_card_eq_unpointwiseNormValues
    (hn : 0 < Fintype.card G.Vertex) :
    G.pointwiseNormValues (Fintype.card G.Vertex) =
      G.unpointwiseNormValues := by
  ext c
  constructor
  · rintro ⟨f, y, hfeas, _hbal, hcost⟩
    exact ⟨f, y, hfeas, hcost⟩
  · rintro ⟨f, y, hfeas, hcost⟩
    refine ⟨f, y, hfeas, ?_, hcost⟩
    intro v
    have hv :
        normSq (f v) ≤ ∑ w, normSq (f w) := by
      calc
        normSq (f v) ≤
            normSq (f v) +
              ∑ w ∈ (Finset.univ.erase v), normSq (f w) := by
          exact le_add_of_nonneg_right
            (Finset.sum_nonneg fun w _ => sq_nonneg ‖f w‖)
        _ = ∑ w, normSq (f w) := by
          rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    rw [hfeas.2.2.1] at hv
    have hnR : (Fintype.card G.Vertex : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_zero_of_lt hn)
    simpa only [div_self hnR] using hv

theorem gammaXi_card_eq_gamma
    (hn : 0 < Fintype.card G.Vertex) :
    G.gammaXi (Fintype.card G.Vertex) = G.gamma := by
  unfold gammaXi gamma
  rw [G.pointwiseNormValues_card_eq_unpointwiseNormValues hn]

/-- At `ξ = 1`, the trace constraint and pointwise caps force every diagonal
entry to equal `1 / |V|`. -/
theorem normSq_eq_card_inv_of_PointwiseNormBound_one
    {f : G.Assignment}
    (hn : 0 < Fintype.card G.Vertex)
    (htrace : (∑ v, normSq (f v)) = 1)
    (hbal : G.PointwiseNormBound 1 f) :
    ∀ v, normSq (f v) = 1 / Fintype.card G.Vertex := by
  classical
  let n : ℝ := Fintype.card G.Vertex
  have hnR : 0 < n := by
    change (0 : ℝ) < Fintype.card G.Vertex
    exact_mod_cast hn
  have hnonneg (v : G.Vertex) :
      0 ≤ 1 / n - normSq (f v) := by
    have hv := hbal v
    change normSq (f v) ≤ 1 / n at hv
    linarith
  have hsum : (∑ v, (1 / n - normSq (f v))) = 0 := by
    rw [Finset.sum_sub_distrib, htrace]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn0 : n ≠ 0 := ne_of_gt hnR
    change n * (1 / n) - 1 = 0
    field_simp
    ring
  have hzero :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun v (_hv : v ∈ (Finset.univ : Finset G.Vertex)) =>
        hnonneg v)).mp hsum
  intro v
  have hv := hzero v (Finset.mem_univ v)
  change 1 / n - normSq (f v) = 0 at hv
  change normSq (f v) = 1 / n
  linarith

end Multigraph
end SdpBounds

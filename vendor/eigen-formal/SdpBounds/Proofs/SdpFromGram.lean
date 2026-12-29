import SdpBounds.Proofs.CoveringDual

/-!
# From a uniform Gram bound to the two SDP values

This file unpacks the closure conclusion of the Farkas argument.  An
`ε`-approximate covering-cone point gives a genuinely feasible potential after
adding `ε` at every vertex.  Since the SDP values are infima, letting `ε ↓ 0`
gives the exact upper bound.
-/

open scoped BigOperators

namespace SdpBounds
namespace SdpFromGram

open Multigraph
open FiniteMinimax
open GramFactor
open CoveringDual

variable {G : Multigraph}

theorem zero_fractionalMatching :
    G.IsFractionalMatching (0 : G.EdgeWeight) := by
  constructor
  · simp
  · simp [Multigraph.weightedDegree]

theorem bound_nonneg_of_uniform
    (X : GramMatrix G) (B : ℝ)
    (huniform : ∀ a, G.IsFractionalMatching a → payoff G X a ≤ B) :
    0 ≤ B := by
  have h := huniform 0 zero_fractionalMatching
  simpa [payoff] using h

theorem gram_trace_sum_normSq
    (X : GramMatrix G) (hX : X.PosSemidef) :
    (∑ v, normSq (assignmentOfGram X hX v)) = gramTrace G X := by
  simp only [normSq_assignmentOfGram, gramTrace]

theorem gram_cap_assignment
    (X : GramMatrix G) (hX : X.PosSemidef) (ξ : ℝ)
    (hcap : ∀ v, X v v ≤ ξ / Fintype.card G.Vertex) :
    G.PointwiseNormBound ξ (assignmentOfGram X hX) := by
  intro v
  rw [normSq_assignmentOfGram]
  exact hcap v

/-- A uniform payoff bound on a compact centered Gram set bounds the centered
embedding SDP.  This is the precise primal-dual/minimax bridge. -/
theorem gammaXi_le_of_uniform_gram
    (hn : 1 ≤ Fintype.card G.Vertex)
    (ξ B : ℝ) (X : GramMatrix G)
    (hX : X ∈ GramSet G ξ)
    (huniform : ∀ a, G.IsFractionalMatching a → payoff G X a ≤ B) :
    G.gammaXi ξ ≤ B := by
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
  have hB : 0 ≤ B := bound_nonneg_of_uniform X B huniform
  cases isEmpty_or_nonempty G.Edge with
  | inl hEmpty =>
      let y : G.Potential := 0
      have hfeas : G.Feasible f y := by
        refine ⟨by simp [y], hfcenter, hftrace, ?_⟩
        intro e
        exact isEmptyElim e
      have hγ := G.gammaXi_le_of_feasible hfeas hfbal
      calc
        G.gammaXi ξ ≤ G.potentialCost y := hγ
        _ = 0 := by simp [Multigraph.potentialCost, y]
        _ ≤ B := hB
  | inr hEdge =>
      letI : Nonempty G.Edge := hEdge
      let d : G.EdgeWeight := fun e => edgeForm G X e
      have hcone :
          packTarget G d B ∈ coveringCone G := by
        apply mem_coveringCone_of_forall_fractional G
        intro a ha
        simpa only [d, payoff] using huniform a ha
      apply le_of_forall_pos_le_add
      intro δ hδ
      let n : ℝ := Fintype.card G.Vertex
      have hnR : 0 < n := by
        change (0 : ℝ) < Fintype.card G.Vertex
        exact_mod_cast Nat.zero_lt_of_lt hn
      let ε : ℝ := δ / (n + 1)
      have hε : 0 < ε := by
        dsimp only [ε]
        positivity
      change packTarget G d B ∈
        closure
          ((ProperCone.positive ℝ (ConeDomain G)).toPointedCone.map
            (coveringMap G : ConeDomain G →ₗ[ℝ] ConeTarget G)) at hcone
      obtain ⟨b, hb, hdist⟩ :=
        (Metric.mem_closure_iff.mp hcone) ε hε
      change b ∈
        (ProperCone.positive ℝ (ConeDomain G)).toPointedCone.map
          (coveringMap G : ConeDomain G →ₗ[ℝ] ConeTarget G) at hb
      rw [PointedCone.mem_map] at hb
      obtain ⟨w, hw, hwb⟩ := hb
      change coveringMap G w = b at hwb
      have hw0 : 0 ≤ w := by simpa using hw
      have hdist' :
          ‖packTarget G d B - coveringMap G w‖ < ε := by
        calc
          ‖packTarget G d B - coveringMap G w‖ =
              ‖packTarget G d B - b‖ := by rw [hwb]
          _ = dist (packTarget G d B) b := by
              rw [dist_eq_norm]
          _ < ε := hdist
      have hcoord (i : G.Edge ⊕ Unit) :
          |packTarget G d B i - coveringMap G w i| < ε := by
        have hi :=
          (pi_norm_lt_iff hε).mp hdist' i
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hi
      let y : G.Potential := fun v => domainY G w v + ε
      have hy (v : G.Vertex) : 0 ≤ y v := by
        have hwv := hw0 (.inl v)
        change (0 : ℝ) ≤ w (.inl v) at hwv
        dsimp only [y, domainY]
        linarith
      have hedge (e : G.Edge) :
          d e ≤ y (G.source e) + y (G.target e) := by
        have he := (abs_lt.mp (hcoord (.inl e))).2
        have hz := hw0 (.inr (.inl e))
        change (0 : ℝ) ≤ w (.inr (.inl e)) at hz
        change
          d e -
              (incidencePotential G (domainY G w) e -
                domainZ G w e) < ε at he
        dsimp only [incidencePotential, domainY, domainZ] at he
        dsimp only [y, incidencePotential, domainY, domainZ]
        linarith
      have hcost : G.potentialCost y < B + δ := by
        have hc := (abs_lt.mp (hcoord (.inr ()))).1
        have ht := hw0 (.inr (.inr ()))
        change
          -ε <
            B -
              ((∑ v, domainY G w v) + domainT G w) at hc
        unfold Multigraph.potentialCost
        simp only [y, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have hεδ : (n + 1) * ε = δ := by
          dsimp only [ε]
          field_simp
        dsimp only [n] at hεδ
        dsimp only [domainT] at hc ht
        change (0 : ℝ) ≤ w (.inr (.inr ())) at ht
        linarith
      have hfeas : G.Feasible f y := by
        refine ⟨hy, hfcenter, hftrace, ?_⟩
        intro e
        rw [edgeForm_assignmentOfGram X hX.1 e]
        exact hedge e
      exact (G.gammaXi_le_of_feasible hfeas hfbal).trans hcost.le

/-- The same bridge without a pointwise cap.  It is obtained from the centered
bridge at `ξ = |V|`, where every trace-one Gram matrix satisfies the cap. -/
theorem gamma_le_of_uniform_gram
    (hn : 1 ≤ Fintype.card G.Vertex)
    (B : ℝ) (X : GramMatrix G)
    (hpsd : X.PosSemidef)
    (hcenter : IsCentered G X)
    (htrace : gramTrace G X = 1)
    (hbound : ∀ i j, |X i j| ≤ 1)
    (huniform : ∀ a, G.IsFractionalMatching a → payoff G X a ≤ B) :
    G.gamma ≤ B := by
  classical
  let ξ : ℝ := Fintype.card G.Vertex
  have hdiag (v : G.Vertex) :
      X v v ≤ ξ / Fintype.card G.Vertex := by
    have hv := hbound v v
    have hnonneg : 0 ≤ X v v := hpsd.diag_nonneg
    have hnR : (Fintype.card G.Vertex : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_zero_of_lt hn)
    change X v v ≤ (Fintype.card G.Vertex : ℝ) /
      Fintype.card G.Vertex
    rw [div_self hnR]
    exact (le_abs_self _).trans hv
  have hGram : X ∈ GramSet G ξ :=
    ⟨hpsd, hcenter, htrace, hdiag, hbound⟩
  have hbalBound :=
    gammaXi_le_of_uniform_gram hn ξ B X hGram huniform
  -- Every `ξ = |V|` feasible centered witness is unrestricted feasible.
  let f : G.Assignment := assignmentOfGram X hpsd
  let y : G.Potential := fun _ => 2
  have hfcenter : ∑ v, f v = 0 :=
    sum_assignmentOfGram_eq_zero X hpsd hcenter
  have hftrace : ∑ v, normSq (f v) = 1 := by
    rw [gram_trace_sum_normSq X hpsd, htrace]
  have hfbal : G.PointwiseNormBound ξ f :=
    gram_cap_assignment X hpsd ξ hdiag
  have hfeas : G.Feasible f y := by
    refine ⟨by intro v; norm_num [y], hfcenter, hftrace, ?_⟩
    intro e
    rw [edgeForm_assignmentOfGram X hpsd e]
    have hss := hbound (G.source e) (G.source e)
    have htt := hbound (G.target e) (G.target e)
    have hst := hbound (G.source e) (G.target e)
    change edgeForm G X e ≤ 2 + 2
    unfold edgeForm
    linarith [le_abs_self (X (G.source e) (G.source e)),
      le_abs_self (X (G.target e) (G.target e)),
      neg_le_of_abs_le hst]
  have hne : (G.pointwiseNormValues ξ).Nonempty := by
    exact ⟨G.potentialCost y, f, y, hfeas, hfbal, rfl⟩
  have hsubset : G.pointwiseNormValues ξ ⊆ G.unpointwiseNormValues := by
    intro c hc
    rcases hc with ⟨f, y, hfeas, _hbal, rfl⟩
    exact ⟨f, y, hfeas, rfl⟩
  have hcomparison : G.gamma ≤ G.gammaXi ξ := by
    apply csInf_le_csInf G.bddBelow_unpointwiseNormValues hne
    exact hsubset
  exact hcomparison.trans hbalBound

end SdpFromGram
end SdpBounds

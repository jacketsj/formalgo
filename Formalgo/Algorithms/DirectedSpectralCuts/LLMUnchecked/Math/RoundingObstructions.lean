import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.LineEmbeddingTransfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Rounding

set_option linter.all false

/-!
# Weighted Tree Line Embeddings and Star-Graph Rounding Obstructions

Pure-mathematics formalization (zero external axioms, zero `sorry`) of three structural
results on 1-Lipschitz line embeddings, infimal-convolution rounding, and unit-capacity LP
dual certificates:

1. **Weighted Tree Line-Embedding Distortion (`tree_lineAvgDistortion_le_three`,
   `tree_lineAvgDistortion_le_six`)**:
   Every weighted tree `(Γ, π, ℓ)` embeds 1-Lipschitz into `ℝ` (`IsEdgeVertexLip Γ ℓ g`)
   with average distortion at most `3` (`avgVertexDist Γ π ℓ / 3 ≤ lineSpread π g`, hence
   also `≤ 6`), proved from scratch via the weighted tree centroid
   (`forest_exists_centroid_separator`) and greedy `[1/3, 2/3]` branch grouping.
2. **Star-Graph Exact Infimal-Convolution Collapse (`starGraph_isTree`,
   `star_lineAvgDistortion_le_three`, `star_infConv_const_on_leaves`,
   `star_infConv_collapse`, `star_unclipped_infConv_obstruction`)**:
   On the star `K_{1, m}` with `ℓ(0) = 2` and `ℓ(i) = 0` (`i ≥ 1`), the vertex-weighted
   metric has `d_ℓ(0, i) = 1` and `d_ℓ(i, j) = 2` for distinct leaves `i ≠ j`. Any
   unclipped infimal convolution `infConv (starGraph m) (starVertexLen m) h lam` collapses
   to a single constant on all non-outlier leaves, so no balanced threshold cut exists
   unless `lam` exceeds half the bulk-to-minimum gap of `h`.
3. **Star-Graph Unit-Capacity LP Dual Lower Bound (`star_dualPair_sum_ge_leaf`,
   `star_rademacher_dualCost_lowerBound`)**:
   On the bidirected star `K_{1, m}` with unit vertex capacities (`c_V = 1, c_E = ∞`),
   every dual certificate `(yV, yE, φ)` covering `|g(u) - g(v)|` (and hence the optimal
   LP dual cost `dualCost`) satisfies `2 * |g i - g 0| ≤ dualCost` for every leaf `i ≠ 0`
   (and `|g i - g 0| ≤ ∑ v, y v` for every undirected dual pair `y`). Thus any outlier leaf
   with `|g i - g 0| ≥ M` forces the optimal unit-capacity LP dual cost to pay at least
   `2 M = M * ∑ v, ℓ(v)`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Section 1: Weighted Trees Embed 1-Lipschitz into `ℝ` with Average Distortion `≤ 3` -/

/-- Greedy `[1/3, 2/3]` subset selection: if nonnegative weights on a finite set `S` sum to
at least `2/3` and each element has weight at most `1/2`, then some subset `P ⊆ S` has
total weight in `[1/3, 2/3]`. -/
private theorem exists_third_two_thirds_subset {α : Type*}
    (w : α → ℝ) (S : Finset α)
    (hsum : 2 / 3 ≤ ∑ x ∈ S, w x) (hmax : ∀ x ∈ S, w x ≤ 1 / 2) :
    ∃ P : Finset α, P ⊆ S ∧
      1 / 3 ≤ ∑ x ∈ P, w x ∧ ∑ x ∈ P, w x ≤ 2 / 3 := by
  classical
  by_cases hbig : ∃ x ∈ S, 1 / 3 ≤ w x
  · obtain ⟨x, hxS, hwx⟩ := hbig
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hxS, by simpa using hwx, ?_⟩
    simp only [Finset.sum_singleton]
    linarith [hmax x hxS]
  · push Not at hbig
    let Cand : Finset (Finset α) := S.powerset.filter (fun P => 1 / 3 ≤ ∑ x ∈ P, w x)
    have hCand_ne : Cand.Nonempty :=
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, by linarith⟩⟩
    obtain ⟨P, hPCand, hPmin⟩ := Finset.exists_min_image Cand Finset.card hCand_ne
    have hPsub : P ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hPCand).1
    have hPge : 1 / 3 ≤ ∑ x ∈ P, w x := (Finset.mem_filter.mp hPCand).2
    have hPne : P.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.sum_empty] at hPge
      linarith
    obtain ⟨x, hxP⟩ := hPne
    have hlt_erase : ∑ y ∈ P.erase x, w y < 1 / 3 := by
      by_contra hge
      push Not at hge
      have herase_mem : P.erase x ∈ Cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x P).trans hPsub), hge⟩
      have hcard_le := hPmin (P.erase x) herase_mem
      have hcard_lt : (P.erase x).card < P.card := Finset.card_erase_lt_of_mem hxP
      omega
    have hPsum : ∑ y ∈ P, w y = ∑ y ∈ P.erase x, w y + w x := by
      rw [add_comm, Finset.add_sum_erase _ _ hxP]
    exact ⟨P, hPsub, hPge, by linarith [hbig x (hPsub hxP)]⟩

/-- Triangle inequality from a single pivot vertex `z`:
`avgVertexDist Γ π ℓ ≤ 2 * ∑ v, π v * vertexDist Γ ℓ z v`. -/
private theorem avgVertexDist_le_two_sum_from_pivot {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) (π : ProbMeasure n) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (z : Fin n) :
    avgVertexDist Γ π ℓ ≤ 2 * ∑ v : Fin n, π v * vertexDist Γ ℓ z v := by
  have h1 : avgVertexDist Γ π ℓ ≤
      ∑ u : Fin n, ∑ v : Fin n, π u * π v * (vertexDist Γ ℓ z u + vertexDist Γ ℓ z v) := by
    unfold avgVertexDist
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt (π.pos u)) (le_of_lt (π.pos v)))
    have htri := vertexDist_triangle Γ hℓ (hconn u z) (hconn z v)
    rwa [vertexDist_symm Γ ℓ u z] at htri
  have h2 : ∑ u : Fin n, ∑ v : Fin n, π u * π v * (vertexDist Γ ℓ z u + vertexDist Γ ℓ z v) =
      2 * ∑ v : Fin n, π v * vertexDist Γ ℓ z v := by
    have hsplit : ∀ u v : Fin n,
        π u * π v * (vertexDist Γ ℓ z u + vertexDist Γ ℓ z v) =
          (π u * vertexDist Γ ℓ z u) * π v + π u * (π v * vertexDist Γ ℓ z v) :=
      fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA : ∑ u : Fin n, ∑ v : Fin n, (π u * vertexDist Γ ℓ z u) * π v =
        ∑ u : Fin n, π u * vertexDist Γ ℓ z u := by
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.mul_sum, π.sum_eq_one, mul_one]
    have hB : ∑ u : Fin n, ∑ v : Fin n, π u * (π v * vertexDist Γ ℓ z v) =
        ∑ v : Fin n, π v * vertexDist Γ ℓ z v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
    rw [hA, hB]; ring
  linarith

/-- Distance from a single vertex `z` is edge-Lipschitz on a connected graph. -/
private theorem vertexDist_from_pivot_isEdgeVertexLip {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (z : Fin n) :
    IsEdgeVertexLip Γ ℓ (fun v => vertexDist Γ ℓ z v) := by
  intro u v huv
  have h1 : vertexDist Γ ℓ z u ≤ vertexDist Γ ℓ z v + (ℓ u + ℓ v) / 2 := by
    have htri := vertexDist_triangle Γ hℓ (hconn z v) (hconn v u)
    have hadj := vertexDist_le_adj Γ hℓ huv.symm
    linarith
  have h2 : vertexDist Γ ℓ z v ≤ vertexDist Γ ℓ z u + (ℓ u + ℓ v) / 2 := by
    have htri := vertexDist_triangle Γ hℓ (hconn z u) (hconn u v)
    have hadj := vertexDist_le_adj Γ hℓ huv
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Weighted Tree 1-Lipschitz Line Embedding (Average Distortion `≤ 3`)**:
for any finite tree `Γ`, probability measure `π`, and nonnegative vertex lengths `ℓ`,
there exists an edge-Lipschitz map `g : Fin n → ℝ` (`IsEdgeVertexLip Γ ℓ g`) with
`avgVertexDist Γ π ℓ / 3 ≤ lineSpread π g`. -/
theorem tree_lineAvgDistortion_le_three {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hT : Γ.IsTree) (π : ProbMeasure n) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∃ g : Fin n → ℝ,
      IsEdgeVertexLip Γ ℓ g ∧
      avgVertexDist Γ π ℓ / 3 ≤ lineSpread π g := by
  classical
  obtain ⟨z, hz⟩ := forest_exists_centroid_separator hT.isAcyclic π
  have havg_le := avgVertexDist_le_two_sum_from_pivot hT.connected π hℓ z
  have hd_nn : ∀ v : Fin n, 0 ≤ vertexDist Γ ℓ z v := fun v => vertexDist_nonneg Γ hℓ z v
  have hd_self : vertexDist Γ ℓ z z = 0 := vertexDist_self Γ hℓ z
  have hS_nn : 0 ≤ ∑ v : Fin n, π v * vertexDist Γ ℓ z v :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (hd_nn v))
  by_cases hz_big : (1 / 3 : ℝ) ≤ π z
  · -- Heavy centroid: `g v = vertexDist Γ ℓ z v` already achieves distortion `≤ 3`.
    let g : Fin n → ℝ := fun v => vertexDist Γ ℓ z v
    refine ⟨g, vertexDist_from_pivot_isEdgeVertexLip hT.connected hℓ z, ?_⟩
    have hsplit : lineSpread π g =
        (∑ v : Fin n, π z * π v * |g z - g v|) +
        (∑ u ∈ Finset.univ.erase z, ∑ v : Fin n, π u * π v * |g u - g v|) := by
      unfold lineSpread
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ z)).symm
    have hrow : ∑ v : Fin n, π z * π v * |g z - g v| =
        π z * ∑ v : Fin n, π v * vertexDist Γ ℓ z v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      dsimp only [g]
      rw [hd_self, zero_sub, abs_neg, abs_of_nonneg (hd_nn v)]
      ring
    have hcol : π z * ∑ v : Fin n, π v * vertexDist Γ ℓ z v ≤
        ∑ u ∈ Finset.univ.erase z, ∑ v : Fin n, π u * π v * |g u - g v| := by
      have h1 : ∑ u ∈ Finset.univ.erase z, π u * π z * |g u - g z| ≤
          ∑ u ∈ Finset.univ.erase z, ∑ v : Fin n, π u * π v * |g u - g v| :=
        Finset.sum_le_sum (fun u _ =>
          Finset.single_le_sum (fun v _ =>
            mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) (le_of_lt (π.pos v)))
              (abs_nonneg (g u - g v)))
            (Finset.mem_univ z))
      have h2 : ∑ u ∈ Finset.univ.erase z, π u * π z * |g u - g z| =
          π z * ∑ u : Fin n, π u * vertexDist Γ ℓ z u := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), hd_self, mul_zero, zero_add,
          Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        dsimp only [g]
        rw [hd_self, sub_zero, abs_of_nonneg (hd_nn u)]
        ring
      linarith
    have hspr : 2 * π z * ∑ v : Fin n, π v * vertexDist Γ ℓ z v ≤ lineSpread π g := by linarith
    have h3 : (2 / 3 : ℝ) * ∑ v : Fin n, π v * vertexDist Γ ℓ z v ≤
        2 * π z * ∑ v : Fin n, π v * vertexDist Γ ℓ z v :=
      mul_le_mul_of_nonneg_right (by linarith) hS_nn
    linarith
  · -- Light centroid (`π z < 1 / 3`): group components of `Γ - {z}` into `A`
    -- with `π(A) ∈ [1/3, 2/3]`.
    push Not at hz_big
    let Z : Finset (Fin n) := {z}
    let H := Γ.induce {v : Fin n | v ∉ Z}
    let fComp : {v : Fin n // v ∉ Z} → H.ConnectedComponent := H.connectedComponentMk
    let comps : Finset H.ConnectedComponent := Finset.univ.image fComp
    have hdisj_comps : ∀ c₁ c₂ : H.ConnectedComponent, c₁ ≠ c₂ →
        Disjoint (compVerts Γ Z c₁) (compVerts Γ Z c₂) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨_, hc₁⟩ := (Finset.mem_filter.mp hv₁).2
      obtain ⟨_, hc₂⟩ := (Finset.mem_filter.mp hv₂).2
      exact hne (hc₁.symm.trans hc₂)
    have hbiUnion_all : comps.biUnion (compVerts Γ Z) = Zᶜ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_compl, compVerts, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hvZ, _⟩; exact hvZ
      · intro hvZ
        exact ⟨fComp ⟨v, hvZ⟩, Finset.mem_image_of_mem fComp (Finset.mem_univ _), hvZ, rfl⟩
    have hsum_comps : ∑ c ∈ comps, π.measure (compVerts Γ Z c) = 1 - π z := by
      have h1 : ∑ c ∈ comps, π.measure (compVerts Γ Z c) = π.measure Zᶜ := by
        unfold ProbMeasure.measure
        rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hne => hdisj_comps c₁ c₂ hne), hbiUnion_all]
      rw [h1, π.measure_compl Z]
      simp [Z, ProbMeasure.measure]
    obtain ⟨P, hPsub, hP_lo, hP_hi⟩ := exists_third_two_thirds_subset
      (fun c => π.measure (compVerts Γ Z c)) comps (by linarith) (fun c _ => hz c)
    let A : Finset (Fin n) := P.biUnion (compVerts Γ Z)
    have hA_meas : π.measure A = ∑ c ∈ P, π.measure (compVerts Γ Z c) := by
      unfold ProbMeasure.measure A
      exact Finset.sum_biUnion (fun c₁ _ c₂ _ hne => hdisj_comps c₁ c₂ hne)
    have hA_lo : (1 / 3 : ℝ) ≤ π.measure A := hA_meas ▸ hP_lo
    have hAc_lo : (1 / 3 : ℝ) ≤ π.measure Aᶜ := by
      rw [π.measure_compl A]
      linarith [hA_meas ▸ hP_hi]
    have hz_notA : z ∉ A := by
      intro hzA
      obtain ⟨c, _, hzc⟩ := Finset.mem_biUnion.mp hzA
      exact (Finset.mem_filter.mp hzc).2.1 (Finset.mem_singleton_self z)
    -- Every edge leaving `A` must hit `z`.
    have hedge_cross : ∀ u v : Fin n, u ∈ A → v ∉ A → Γ.Adj u v → v = z := by
      intro u v huA hvA huv
      by_contra hvz
      have hvZ : v ∉ Z := by simpa [Z] using hvz
      obtain ⟨c₁, hc₁P, huc₁⟩ := Finset.mem_biUnion.mp huA
      obtain ⟨huZ, hcu⟩ := (Finset.mem_filter.mp huc₁).2
      have hadjH : H.Adj ⟨u, huZ⟩ ⟨v, hvZ⟩ := huv
      have hcv : fComp ⟨v, hvZ⟩ = c₁ := by
        rw [← hcu]
        exact SimpleGraph.ConnectedComponent.sound hadjH.symm.reachable
      have hv_in_c₁ : v ∈ compVerts Γ Z c₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvZ, hcv⟩
      exact hvA (Finset.mem_biUnion.mpr ⟨c₁, hc₁P, hv_in_c₁⟩)
    -- Signed distance embedding: `+d(z, v)` on `A` and `-d(z, v)` on `Aᶜ`.
    let g : Fin n → ℝ := fun v => if v ∈ A then vertexDist Γ ℓ z v else -vertexDist Γ ℓ z v
    have hLip_pivot := vertexDist_from_pivot_isEdgeVertexLip hT.connected hℓ z
    have hLip : IsEdgeVertexLip Γ ℓ g := by
      intro u v huv
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
      · simp only [g, huA, hvA, ↓reduceIte]
        exact hLip_pivot u v huv
      · have hvz : v = z := hedge_cross u v huA hvA huv
        subst hvz
        simp only [g, huA, hvA, ↓reduceIte, hd_self, neg_zero, sub_zero, abs_of_nonneg (hd_nn u)]
        rw [vertexDist_symm]
        exact vertexDist_le_adj Γ hℓ huv
      · have huz : u = z := hedge_cross v u hvA huA huv.symm
        subst huz
        simp only [g, huA, hvA, ↓reduceIte, hd_self, neg_zero, zero_sub, abs_neg,
          abs_of_nonneg (hd_nn v)]
        exact vertexDist_le_adj Γ hℓ huv
      · simp only [g, huA, hvA, ↓reduceIte]
        have hrew : |-vertexDist Γ ℓ z u - -vertexDist Γ ℓ z v| =
            |vertexDist Γ ℓ z u - vertexDist Γ ℓ z v| := by
          rw [show -vertexDist Γ ℓ z u - -vertexDist Γ ℓ z v =
            -(vertexDist Γ ℓ z u - vertexDist Γ ℓ z v) by ring, abs_neg]
        rw [hrew]
        exact hLip_pivot u v huv
    -- Lower bound `lineSpread π g` via the two cross-blocks `A × Aᶜ` and `Aᶜ × A`.
    have hcross_abs : ∀ u ∈ A, ∀ v ∈ Aᶜ,
        |g u - g v| = vertexDist Γ ℓ z u + vertexDist Γ ℓ z v := by
      intro u hu v hv
      have hv_notA : v ∉ A := Finset.mem_compl.mp hv
      simp only [g, hu, hv_notA, ↓reduceIte, sub_neg_eq_add]
      exact abs_of_nonneg (add_nonneg (hd_nn u) (hd_nn v))
    have hblock1 : (1 / 3 : ℝ) * ∑ w : Fin n, π w * vertexDist Γ ℓ z w ≤
        ∑ u ∈ A, ∑ v ∈ Aᶜ, π u * π v * |g u - g v| := by
      have heq : ∑ u ∈ A, ∑ v ∈ Aᶜ, π u * π v * |g u - g v| =
          π.measure Aᶜ * (∑ u ∈ A, π u * vertexDist Γ ℓ z u) +
          π.measure A * (∑ v ∈ Aᶜ, π v * vertexDist Γ ℓ z v) := by
        have hcongr : ∑ u ∈ A, ∑ v ∈ Aᶜ, π u * π v * |g u - g v| =
            ∑ u ∈ A, ∑ v ∈ Aᶜ,
              ((π u * vertexDist Γ ℓ z u) * π v + π u * (π v * vertexDist Γ ℓ z v)) := by
          apply Finset.sum_congr rfl; intro u hu
          apply Finset.sum_congr rfl; intro v hv
          rw [hcross_abs u hu v hv]
          ring
        rw [hcongr]
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          rw [← Finset.mul_sum]; unfold ProbMeasure.measure; ring
        · rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _
          rw [← Finset.sum_mul]; unfold ProbMeasure.measure; ring
      have hSA_nn : 0 ≤ ∑ u ∈ A, π u * vertexDist Γ ℓ z u :=
        Finset.sum_nonneg (fun u _ => mul_nonneg (le_of_lt (π.pos u)) (hd_nn u))
      have hSAc_nn : 0 ≤ ∑ v ∈ Aᶜ, π v * vertexDist Γ ℓ z v :=
        Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (hd_nn v))
      have hsum_split : (∑ u ∈ A, π u * vertexDist Γ ℓ z u) +
          (∑ v ∈ Aᶜ, π v * vertexDist Γ ℓ z v) = ∑ w : Fin n, π w * vertexDist Γ ℓ z w := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have h1 := mul_le_mul_of_nonneg_right hAc_lo hSA_nn
      have h2 := mul_le_mul_of_nonneg_right hA_lo hSAc_nn
      linarith
    have hblock2 : ∑ u ∈ Aᶜ, ∑ v ∈ A, π u * π v * |g u - g v| =
        ∑ u ∈ A, ∑ v ∈ Aᶜ, π u * π v * |g u - g v| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      rw [abs_sub_comm]
      ring
    have hsplit_spread : lineSpread π g =
        (∑ u ∈ A, ∑ v : Fin n, π u * π v * |g u - g v|) +
        (∑ u ∈ Aᶜ, ∑ v : Fin n, π u * π v * |g u - g v|) := by
      unfold lineSpread
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hsub1 : ∑ u ∈ A, ∑ v ∈ Aᶜ, π u * π v * |g u - g v| ≤
        ∑ u ∈ A, ∑ v : Fin n, π u * π v * |g u - g v| :=
      Finset.sum_le_sum (fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
          mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) (le_of_lt (π.pos v))) (abs_nonneg _)))
    have hsub2 : ∑ u ∈ Aᶜ, ∑ v ∈ A, π u * π v * |g u - g v| ≤
        ∑ u ∈ Aᶜ, ∑ v : Fin n, π u * π v * |g u - g v| :=
      Finset.sum_le_sum (fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
          mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) (le_of_lt (π.pos v))) (abs_nonneg _)))
    exact ⟨g, hLip, by linarith⟩

/-- **Weighted Tree 1-Lipschitz Line Embedding (Average Distortion `≤ 6`)**:
direct weakening of `tree_lineAvgDistortion_le_three`. -/
theorem tree_lineAvgDistortion_le_six {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hT : Γ.IsTree) (π : ProbMeasure n) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∃ g : Fin n → ℝ,
      IsEdgeVertexLip Γ ℓ g ∧
      avgVertexDist Γ π ℓ / 6 ≤ lineSpread π g := by
  obtain ⟨g, hLip, h3⟩ := tree_lineAvgDistortion_le_three hT π hℓ
  have hnn := avgVertexDist_nonneg Γ π hℓ
  exact ⟨g, hLip, by linarith⟩

/-! ## Section 2: Star Graph `K_{1, m}` and Exact Infimal-Convolution Collapse -/

/-- The star graph `K_{1, m}` on `Fin (m + 1)` with center `0` and leaves `1, ..., m`. -/
def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)
  symm := ⟨by
    rintro u v (⟨rfl, h⟩ | ⟨h, rfl⟩)
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl ⟨rfl, h⟩⟩
  loopless := ⟨by
    rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h2 h1
    · exact h1 h2⟩

/-- Every star graph `K_{1, m}` is a tree. -/
theorem starGraph_isTree (m : ℕ) : (starGraph m).IsTree := by
  refine ⟨?_, ?_⟩
  · -- Connected: every vertex reaches `0` in at most one step.
    refine ⟨fun u v => ?_⟩
    have h0 : ∀ w : Fin (m + 1), (starGraph m).Reachable w 0 := fun w => by
      by_cases hw : w = 0
      · subst hw; exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨hw, rfl⟩)
    exact (h0 u).trans (h0 v).symm
  · -- Acyclic: no cycle exists because every walk alternates between `0` and leaves.
    intro u p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnodup : p.support.tail.Nodup := hp.support_nodup
    cases p with
    | nil => simp at hlen
    | @cons _ v₁ _ h₁ p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | @cons _ v₂ _ h₂ p₂ =>
        cases p₂ with
        | nil => simp at hlen
        | @cons _ v₃ _ h₃ p₃ =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
            List.mem_cons] at hnodup
          rcases h₁ with ⟨rfl, hv₁⟩ | ⟨hu, rfl⟩
          · -- `u = 0`, `v₁ ≠ 0`, hence `v₂ = 0`, `v₃ ≠ 0`, and `p₃ : Walk v₃ 0` ends at `0`.
            have hv₂ : v₂ = 0 := by
              rcases h₂ with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h hv₁
              · exact h
            subst hv₂
            have hv₃ : v₃ ≠ 0 := by
              rcases h₃ with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd rfl h
            have h0_in_p3 : (0 : Fin (m + 1)) ∈ p₃.support := p₃.end_mem_support
            have h0_in_tail : (0 : Fin (m + 1)) ∈ p₃.support.tail := by
              rw [← SimpleGraph.Walk.cons_tail_support p₃] at h0_in_p3
              exact (List.mem_cons.mp h0_in_p3).resolve_left hv₃.symm
            have h0_mem : (0 : Fin (m + 1)) ∈ v₃ :: p₃.support.tail :=
              List.mem_cons.mpr (Or.inr h0_in_tail)
            rw [← SimpleGraph.Walk.cons_tail_support p₃] at h0_mem
            exact hnodup.2.1 (by simp [h0_in_p3])
          · -- `u ≠ 0`, `v₁ = 0`, hence `v₂ ≠ 0` and `v₃ = 0`, so `0` repeats in `p.support.tail`.
            have hv₂ : v₂ ≠ 0 := by
              rcases h₂ with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd rfl h
            have hv₃ : v₃ = 0 := by
              rcases h₃ with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h hv₂
              · exact h
            subst hv₃
            exact hnodup.1 (by simp [p₃.start_mem_support])

/-- Every star graph `K_{1, m}` embeds 1-Lipschitz into `ℝ` with average distortion `≤ 3`. -/
theorem star_lineAvgDistortion_le_three (m : ℕ) (π : ProbMeasure (m + 1))
    {ℓ : Fin (m + 1) → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∃ g : Fin (m + 1) → ℝ,
      IsEdgeVertexLip (starGraph m) ℓ g ∧
      avgVertexDist (starGraph m) π ℓ / 3 ≤ lineSpread π g :=
  tree_lineAvgDistortion_le_three (starGraph_isTree m) π hℓ

/-- Canonical star vertex lengths: `ℓ(0) = 2` at the center and `ℓ(i) = 0` at every leaf
(total vertex length `L = ∑_v ℓ(v) = 2`). -/
def starVertexLen (m : ℕ) : Fin (m + 1) → ℝ :=
  fun v => if v = 0 then 2 else 0

theorem starVertexLen_nonneg (m : ℕ) (v : Fin (m + 1)) : 0 ≤ starVertexLen m v := by
  unfold starVertexLen
  split_ifs <;> norm_num

theorem starVertexLen_sum (m : ℕ) : ∑ v : Fin (m + 1), starVertexLen m v = 2 := by
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp [starVertexLen]
  · intro v _ hv
    simp [starVertexLen, hv]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every walk in `starGraph m` has `starVertexLen m`-length equal to its hop length. -/
private theorem star_vertexPathLen_eq_length (m : ℕ) :
    ∀ {u v : Fin (m + 1)} (p : (starGraph m).Walk u v),
      vertexPathLen (starVertexLen m) p = (p.length : ℝ)
  | _, _, .nil => by simp [vertexPathLen]
  | _, _, .cons (u := a) (v := b) hab p => by
    simp only [vertexPathLen, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rw [star_vertexPathLen_eq_length m p]
    have hedge : (starVertexLen m a + starVertexLen m b) / 2 = 1 := by
      rcases hab with ⟨rfl, hb⟩ | ⟨ha, rfl⟩
      · simp [starVertexLen, hb]
      · simp [starVertexLen, ha]
    linarith

/-- Exact shortest-path distance from the center `0` to any leaf `v ≠ 0` is `1`. -/
theorem star_vertexDist_center_leaf (m : ℕ) {v : Fin (m + 1)} (hv : v ≠ 0) :
    vertexDist (starGraph m) (starVertexLen m) 0 v = 1 := by
  apply le_antisymm
  · have hadj : (starGraph m).Adj 0 v := Or.inl ⟨rfl, hv⟩
    have h := vertexDist_le_adj (starGraph m) (starVertexLen_nonneg m) hadj
    simpa [starVertexLen, hv] using h
  · have hne : { r : ℝ | ∃ p : (starGraph m).Walk 0 v,
        r = vertexPathLen (starVertexLen m) p }.Nonempty := by
      have hadj : (starGraph m).Adj 0 v := Or.inl ⟨rfl, hv⟩
      exact ⟨1, SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil,
        by simp [star_vertexPathLen_eq_length]⟩
    apply le_csInf hne
    rintro r ⟨p, rfl⟩
    rw [star_vertexPathLen_eq_length]
    cases p with
    | nil => exact absurd rfl hv
    | cons _ q =>
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) q.length]

/-- Exact shortest-path distance between any two distinct leaves `u ≠ v` is `2`. -/
theorem star_vertexDist_leaf_leaf (m : ℕ) {u v : Fin (m + 1)}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    vertexDist (starGraph m) (starVertexLen m) u v = 2 := by
  apply le_antisymm
  · have h1 : (starGraph m).Adj u 0 := Or.inr ⟨hu, rfl⟩
    have h2 : (starGraph m).Adj 0 v := Or.inl ⟨rfl, hv⟩
    let p : (starGraph m).Walk u v :=
      SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
    have hle := vertexDist_le_walkLen (starGraph m) (starVertexLen_nonneg m) p
    rw [star_vertexPathLen_eq_length] at hle
    simpa [p] using hle
  · have hne : { r : ℝ | ∃ p : (starGraph m).Walk u v,
        r = vertexPathLen (starVertexLen m) p }.Nonempty := by
      obtain ⟨p⟩ := (starGraph_isTree m).connected u v
      exact ⟨vertexPathLen (starVertexLen m) p, p, rfl⟩
    apply le_csInf hne
    rintro r ⟨p, rfl⟩
    rw [star_vertexPathLen_eq_length]
    cases p with
    | nil => exact absurd rfl huv
    | cons h1 q =>
      cases q with
      | nil =>
        rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd rfl hu
        · exact absurd rfl hv
      | cons _ q' =>
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [Nat.cast_nonneg (α := ℝ) q'.length]

/-- Infimal convolution (Pasch–Hausdorff Lipschitz envelope) of `h : Fin n → ℝ` at slope
`lam` with respect to the vertex-weighted shortest-path metric `vertexDist Γ ℓ`. -/
noncomputable def infConv {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ h : Fin n → ℝ) (lam : ℝ)
    (v : Fin n) : ℝ :=
  if hn : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.inf' hn (fun u => h u + lam * vertexDist Γ ℓ u v)
  else 0

theorem infConv_le {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ h : Fin n → ℝ)
    (lam : ℝ) (u v : Fin n) :
    infConv Γ ℓ h lam v ≤ h u + lam * vertexDist Γ ℓ u v := by
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨u, Finset.mem_univ u⟩
  unfold infConv
  rw [dif_pos hn]
  exact Finset.inf'_le (fun w => h w + lam * vertexDist Γ ℓ w v) (Finset.mem_univ u)

theorem infConv_le_self {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (h : Fin n → ℝ) (lam : ℝ) (v : Fin n) :
    infConv Γ ℓ h lam v ≤ h v := by
  have h1 := infConv_le Γ ℓ h lam v v
  rwa [vertexDist_self Γ hℓ v, mul_zero, add_zero] at h1

theorem le_infConv_iff {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ h : Fin n → ℝ) (lam : ℝ)
    (v : Fin n) (c : ℝ) :
    c ≤ infConv Γ ℓ h lam v ↔ ∀ u : Fin n, c ≤ h u + lam * vertexDist Γ ℓ u v := by
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨v, Finset.mem_univ v⟩
  unfold infConv
  rw [dif_pos hn, Finset.le_inf'_iff]
  simp

/-- On any connected graph `Γ` with `lam ≥ 0`, `infConv Γ ℓ h lam` is `lam`-edge-Lipschitz:
`|infConv Γ ℓ h lam u - infConv Γ ℓ h lam v| ≤ lam * ((ℓ u + ℓ v) / 2)`. -/
theorem infConv_isEdgeVertexLip {n : ℕ} {Γ : SimpleGraph (Fin n)} (hconn : Γ.Connected)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (h : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ u v : Fin n, Γ.Adj u v →
      |infConv Γ ℓ h lam u - infConv Γ ℓ h lam v| ≤ lam * ((ℓ u + ℓ v) / 2) := by
  intro u v huv
  have hone : ∀ a b : Fin n, Γ.Adj a b →
      infConv Γ ℓ h lam a - infConv Γ ℓ h lam b ≤ lam * ((ℓ a + ℓ b) / 2) := by
    intro a b hab
    suffices hle : infConv Γ ℓ h lam a - lam * ((ℓ a + ℓ b) / 2) ≤ infConv Γ ℓ h lam b by linarith
    rw [le_infConv_iff]
    intro w
    have h1 := infConv_le Γ ℓ h lam w a
    have htri := vertexDist_triangle Γ hℓ (hconn w b) (hconn b a)
    have hadj := vertexDist_le_adj Γ hℓ hab.symm
    have hmul : lam * vertexDist Γ ℓ w a ≤
        lam * (vertexDist Γ ℓ w b + (ℓ a + ℓ b) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam
    linarith
  have h1 := hone u v huv
  have h2 := hone v u huv.symm
  rw [abs_le]
  constructor <;> linarith

/-- **Exact Constant Value of Star Infimal Convolution on Non-Outlier Leaves**:
for any `h : Fin (m + 1) → ℝ`, `0 ≤ lam`, and global minimizer `u_min` of `h`, setting
`C := min (h 0 + lam) (h u_min + 2 * lam)`, every leaf `v ≠ 0` with `C ≤ h v` satisfies
`infConv (starGraph m) (starVertexLen m) h lam v = C`. -/
theorem star_infConv_const_on_leaves (m : ℕ) (h : Fin (m + 1) → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {u_min : Fin (m + 1)} (hmin : ∀ u : Fin (m + 1), h u_min ≤ h u)
    {v : Fin (m + 1)} (hv : v ≠ 0)
    (hv_ge : min (h 0 + lam) (h u_min + 2 * lam) ≤ h v) :
    infConv (starGraph m) (starVertexLen m) h lam v =
      min (h 0 + lam) (h u_min + 2 * lam) := by
  set C : ℝ := min (h 0 + lam) (h u_min + 2 * lam)
  apply le_antisymm
  · -- Upper bound `infConv ≤ C`: evaluate at `u = 0` and at `u = u_min`.
    have h0_ub : infConv (starGraph m) (starVertexLen m) h lam v ≤ h 0 + lam := by
      have hle := infConv_le (starGraph m) (starVertexLen m) h lam 0 v
      rw [star_vertexDist_center_leaf m hv, mul_one] at hle
      exact hle
    have hmin_ub : infConv (starGraph m) (starVertexLen m) h lam v ≤ h u_min + 2 * lam := by
      by_cases hu0 : u_min = 0
      · subst hu0
        linarith
      · by_cases huv : u_min = v
        · subst huv
          have hself := infConv_le_self (starGraph m) (starVertexLen_nonneg m) h lam u_min
          linarith
        · have hle := infConv_le (starGraph m) (starVertexLen m) h lam u_min v
          rw [star_vertexDist_leaf_leaf m hu0 hv huv] at hle
          linarith
    exact le_min h0_ub hmin_ub
  · -- Lower bound `C ≤ infConv`: check all `u : Fin (m + 1)`.
    rw [le_infConv_iff]
    intro u
    by_cases hu0 : u = 0
    · subst hu0
      rw [star_vertexDist_center_leaf m hv, mul_one]
      exact min_le_left _ _
    · by_cases huv : u = v
      · subst huv
        rw [vertexDist_self (starGraph m) (starVertexLen_nonneg m) u, mul_zero, add_zero]
        exact hv_ge
      · rw [star_vertexDist_leaf_leaf m hu0 hv huv]
        have h1 : C ≤ h u_min + 2 * lam := min_le_right _ _
        linarith [hmin u]

/-- **Star Infimal-Convolution Collapse**: if `h u ≥ h u_min + 2 * lam` for every vertex `u`
outside an outlier set `E : Finset (Fin (m + 1))` (`0 ≤ lam`), then:
1. `infConv (starGraph m) (starVertexLen m) h lam` is identically constant (`= min (h 0 + lam)
   (h u_min + 2 * lam)`, and `= h u_min + 2 * lam` whenever `0 ∉ E`) on all leaves `v ∉ E`.
2. Every threshold cut `S = {v | infConv ... v ≤ t}` satisfies `min S.card Sᶜ.card ≤ E.card + 1`. -/
theorem star_infConv_collapse (m : ℕ) (h : Fin (m + 1) → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {u_min : Fin (m + 1)} (hmin : ∀ u : Fin (m + 1), h u_min ≤ h u)
    (E : Finset (Fin (m + 1)))
    (hE : ∀ u : Fin (m + 1), u ∉ E → h u_min + 2 * lam ≤ h u) :
    (∀ v : Fin (m + 1), v ≠ 0 → v ∉ E →
      infConv (starGraph m) (starVertexLen m) h lam v =
        min (h 0 + lam) (h u_min + 2 * lam)) ∧
    (0 ∉ E → ∀ v : Fin (m + 1), v ≠ 0 → v ∉ E →
      infConv (starGraph m) (starVertexLen m) h lam v = h u_min + 2 * lam) ∧
    (∀ t : ℝ,
      let S : Finset (Fin (m + 1)) :=
        Finset.univ.filter (fun v => infConv (starGraph m) (starVertexLen m) h lam v ≤ t)
      min S.card Sᶜ.card ≤ E.card + 1) := by
  classical
  set C : ℝ := min (h 0 + lam) (h u_min + 2 * lam)
  have hconst : ∀ v : Fin (m + 1), v ≠ 0 → v ∉ E →
      infConv (starGraph m) (starVertexLen m) h lam v = C := by
    intro v hv0 hvE
    have hge : C ≤ h v := (min_le_right _ _).trans (hE v hvE)
    exact star_infConv_const_on_leaves m h hlam hmin hv0 hge
  refine ⟨hconst, ?_, ?_⟩
  · intro h0E v hv0 hvE
    rw [hconst v hv0 hvE]
    have h0_ge := hE 0 h0E
    exact min_eq_right (by linarith)
  · intro t
    dsimp only
    set S : Finset (Fin (m + 1)) :=
      Finset.univ.filter (fun v => infConv (starGraph m) (starVertexLen m) h lam v ≤ t)
    by_cases hCt : C ≤ t
    · -- Every leaf outside `E` falls in `S`, so `Sᶜ ⊆ insert 0 E`.
      have hsub : Sᶜ ⊆ insert 0 E := by
        intro v hv
        rw [Finset.mem_compl, Finset.mem_filter] at hv
        by_contra hnot
        have hv0 : v ≠ 0 := fun heq => hnot (Finset.mem_insert.mpr (Or.inl heq))
        have hvE : v ∉ E := fun hmem => hnot (Finset.mem_insert.mpr (Or.inr hmem))
        apply hv
        refine ⟨Finset.mem_univ v, ?_⟩
        rw [hconst v hv0 hvE]
        exact hCt
      have hcard : Sᶜ.card ≤ E.card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 E)
      exact (min_le_right _ _).trans hcard
    · -- Every leaf outside `E` falls in `Sᶜ`, so `S ⊆ insert 0 E`.
      push Not at hCt
      have hsub : S ⊆ insert 0 E := by
        intro v hv
        have hle : infConv (starGraph m) (starVertexLen m) h lam v ≤ t :=
          (Finset.mem_filter.mp hv).2
        by_contra hnot
        have hv0 : v ≠ 0 := fun heq => hnot (Finset.mem_insert.mpr (Or.inl heq))
        have hvE : v ∉ E := fun hmem => hnot (Finset.mem_insert.mpr (Or.inr hmem))
        rw [hconst v hv0 hvE] at hle
        linarith
      have hcard : S.card ≤ E.card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 E)
      exact (min_le_left _ _).trans hcard

/-- **Star Unclipped Infimal-Convolution Obstruction**:
if `h : Fin (m + 1) → ℝ` has bulk gap `h u - h u_min ≥ Δ` outside a small set `E`, and
some threshold cut `S = {v | infConv (starGraph m) (starVertexLen m) h lam v ≤ t}` (`lam ≥ 0`)
is balanced with `E.card + 1 < min S.card Sᶜ.card`, then necessarily `Δ / 2 < lam`. -/
theorem star_unclipped_infConv_obstruction (m : ℕ) (h : Fin (m + 1) → ℝ)
    {lam Δ : ℝ} (hlam : 0 ≤ lam)
    {u_min : Fin (m + 1)} (hmin : ∀ u : Fin (m + 1), h u_min ≤ h u)
    (E : Finset (Fin (m + 1)))
    (hbulk : ∀ u : Fin (m + 1), u ∉ E → h u_min + Δ ≤ h u)
    {t : ℝ}
    (hbal : E.card + 1 <
      min (Finset.univ.filter (fun v => infConv (starGraph m) (starVertexLen m) h lam v ≤ t)).card
        (Finset.univ.filter (fun v => infConv (starGraph m) (starVertexLen m) h lam v ≤ t))ᶜ.card) :
    Δ / 2 < lam := by
  by_contra hle
  push Not at hle
  have hE : ∀ u : Fin (m + 1), u ∉ E → h u_min + 2 * lam ≤ h u := fun u hu => by
    linarith [hbulk u hu]
  have hcol := (star_infConv_collapse m h hlam hmin E hE).2.2 t
  omega

/-! ## Section 3: Star-Graph Unit-Capacity LP Dual Cost Lower Bound -/

/-- Undirected dual-pair lower bound on the star `K_{1, m}`: any nonnegative vertex cover
`y : Fin (m + 1) → ℝ` of `|g u - g v|` along edges of `starGraph m` satisfies
`|g i - g 0| ≤ ∑ v, y v` for every leaf `i ≠ 0`. -/
theorem star_dualPair_sum_ge_leaf (m : ℕ) (g y : Fin (m + 1) → ℝ)
    (hy_nn : ∀ v : Fin (m + 1), 0 ≤ y v)
    (hy_cov : ∀ u v : Fin (m + 1), (starGraph m).Adj u v → |g u - g v| ≤ y u + y v)
    {i : Fin (m + 1)} (hi : i ≠ 0) :
    |g i - g 0| ≤ ∑ v : Fin (m + 1), y v := by
  have hadj : (starGraph m).Adj i 0 := Or.inr ⟨hi, rfl⟩
  have hcov : |g i - g 0| ≤ y i + y 0 := hy_cov i 0 hadj
  have hpair : y i + y 0 ≤ ∑ v : Fin (m + 1), y v := by
    have hsub : ({i, 0} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hy_nn v)
    rwa [Finset.sum_pair hi] at hsum
  exact hcov.trans hpair

/-- **Star-Graph Unit-Capacity LP Dual Lower Bound**:
on the bidirected star `G = bidirectedDigraph (starGraph m)` with unit vertex capacities
`c = vertexCostCapacities G (fun _ => 1) _` and edge lengths `ℓ e = |g (G.tail e) - g (G.head e)|`:
1. Every feasible LP dual certificate `(yV, yE, φ)` satisfies
   `2 * |g i - g 0| ≤ dualObj G c yV yE` for every leaf `i ≠ 0`.
2. The optimal LP dual cost satisfies `2 * |g i - g 0| ≤ dualCost G c ℓ` for every leaf `i ≠ 0`
   (and for `L²` lengths `ℓ₂ e = (g (G.tail e) - g (G.head e)) ^ 2`,
   `2 * (g i - g 0) ^ 2 ≤ dualCost G c ℓ₂`).
3. Consequently, whenever a projection `g` has an outlier leaf `i ≠ 0` with
   `M ≤ |g i - g 0|`, the optimal unit-capacity LP dual cost is at least
   `2 * M = M * ∑ v, starVertexLen m v`. -/
theorem star_rademacher_dualCost_lowerBound (m : ℕ) (g : Fin (m + 1) → ℝ) :
    let G := bidirectedDigraph (starGraph m)
    let c := vertexCostCapacities G (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
    let ℓ : Fin _ → ℝ := fun e => |g (G.tail e) - g (G.head e)|
    let ℓ₂ : Fin _ → ℝ := fun e => (g (G.tail e) - g (G.head e)) ^ 2
    (∀ yV yE φ, IsDualCert G c ℓ yV yE φ →
      ∀ i : Fin (m + 1), i ≠ 0 → 2 * |g i - g 0| ≤ dualObj G c yV yE) ∧
    (∀ i : Fin (m + 1), i ≠ 0 → 2 * |g i - g 0| ≤ dualCost G c ℓ) ∧
    (∀ i : Fin (m + 1), i ≠ 0 → 2 * (g i - g 0) ^ 2 ≤ dualCost G c ℓ₂) ∧
    (∀ M : ℝ, (∃ i : Fin (m + 1), i ≠ 0 ∧ M ≤ |g i - g 0|) →
      M * (∑ v : Fin (m + 1), starVertexLen m v) ≤ dualCost G c ℓ) := by
  intro G c ℓ ℓ₂
  have hbi := isBidirectedOf_bidirectedDigraph (starGraph m)
  have hcert_bound : ∀ yV yE φ, IsDualCert G c ℓ yV yE φ →
      ∀ i : Fin (m + 1), i ≠ 0 → 2 * |g i - g 0| ≤ dualObj G c yV yE := by
    intro yV yE φ hcert i hi
    obtain ⟨e₁, ht₁, hh₁⟩ := hbi.exists_arc 0 i (Or.inl ⟨rfl, hi⟩)
    obtain ⟨e₂, ht₂, hh₂⟩ := hbi.exists_arc i 0 (Or.inr ⟨hi, rfl⟩)
    have hc₁ := hcert.cover e₁
    have hc₂ := hcert.cover e₂
    have hyE₁ : yE e₁ = 0 := hcert.yE_zero_of_inf e₁ rfl
    have hyE₂ : yE e₂ = 0 := hcert.yE_zero_of_inf e₂ rfl
    dsimp only [ℓ] at hc₁ hc₂
    rw [ht₁, hh₁, hyE₁, abs_sub_comm] at hc₁
    rw [ht₂, hh₂, hyE₂] at hc₂
    have hsum2 : 2 * |g i - g 0| ≤ yV i + yV 0 := by linarith
    have hobj_eq : dualObj G c yV yE = ∑ v : Fin (m + 1), yV v := by
      unfold dualObj c vertexCostCapacities
      simp only [Cap.toReal_some, Cap.toReal_none, one_mul, zero_mul,
        Finset.sum_const_zero, add_zero]
    rw [hobj_eq]
    have hpair : yV i + yV 0 ≤ ∑ v : Fin (m + 1), yV v := by
      have hsub : ({i, 0} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hcert.yV_nonneg v)
      rwa [Finset.sum_pair hi] at hsum
    exact hsum2.trans hpair
  have hdual_l1 : ∀ i : Fin (m + 1), i ≠ 0 → 2 * |g i - g 0| ≤ dualCost G c ℓ := by
    intro i hi
    unfold dualCost
    apply le_csInf (dualCert_set_nonempty G c ℓ)
    rintro r ⟨yV, yE, φ, hcert, rfl⟩
    exact hcert_bound yV yE φ hcert i hi
  have hdual_l2 : ∀ i : Fin (m + 1), i ≠ 0 → 2 * (g i - g 0) ^ 2 ≤ dualCost G c ℓ₂ := by
    intro i hi
    unfold dualCost
    apply le_csInf (dualCert_set_nonempty G c ℓ₂)
    rintro r ⟨yV, yE, φ, hcert, rfl⟩
    obtain ⟨e₁, ht₁, hh₁⟩ := hbi.exists_arc 0 i (Or.inl ⟨rfl, hi⟩)
    obtain ⟨e₂, ht₂, hh₂⟩ := hbi.exists_arc i 0 (Or.inr ⟨hi, rfl⟩)
    have hc₁ := hcert.cover e₁
    have hc₂ := hcert.cover e₂
    have hyE₁ : yE e₁ = 0 := hcert.yE_zero_of_inf e₁ rfl
    have hyE₂ : yE e₂ = 0 := hcert.yE_zero_of_inf e₂ rfl
    dsimp only [ℓ₂] at hc₁ hc₂
    rw [ht₁, hh₁, hyE₁] at hc₁
    rw [ht₂, hh₂, hyE₂] at hc₂
    have hsq_symm : (g 0 - g i) ^ 2 = (g i - g 0) ^ 2 := by ring
    have hsum2 : 2 * (g i - g 0) ^ 2 ≤ yV i + yV 0 := by linarith
    have hobj_eq : dualObj G c yV yE = ∑ v : Fin (m + 1), yV v := by
      unfold dualObj c vertexCostCapacities
      simp only [Cap.toReal_some, Cap.toReal_none, one_mul, zero_mul,
        Finset.sum_const_zero, add_zero]
    rw [hobj_eq]
    have hpair : yV i + yV 0 ≤ ∑ v : Fin (m + 1), yV v := by
      have hsub : ({i, 0} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hcert.yV_nonneg v)
      rwa [Finset.sum_pair hi] at hsum
    exact hsum2.trans hpair
  refine ⟨hcert_bound, hdual_l1, hdual_l2, ?_⟩
  rintro M ⟨i, hi, hM⟩
  rw [starVertexLen_sum m]
  linarith [hdual_l1 i hi]

end Formalgo.Algorithms.DirectedSpectralCuts.Math

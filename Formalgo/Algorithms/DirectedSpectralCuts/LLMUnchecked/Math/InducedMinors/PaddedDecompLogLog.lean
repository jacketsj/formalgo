import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.FracCoverToSepDecomp
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.SphereMinorGamma

set_option linter.all false

/-!
# Unconditional `O(log h + log log n)` Separating Decompositions for `H`-Induced-Minor-Free Graphs

Completes the self-contained, zero-axiom proof of the unconditional `O(log h + log log n)`
weak-diameter separating decomposition theorem for every finite `H`-induced-minor-free graph:

1. **Theorem 4.1(2) (`unweighted_fracSparseCover_of_kSubdivFree`)**:
   Every unweighted `K_h^{(1)}`-induced-minor-free graph `G` on `Fin n` admits a fractional
   weak `(20 * r + 4, 2 * τ)`-point-sparse cover of all closed `1`-balls whenever
   `τ^(r - 1) ≥ 8 * (3 * 10^10 * r^2 * h^2) * (2 * log(4 n) + 2)`.
   Proved via `farkas_unweighted_fracSparseCover` + `two_to_one_measure_reduction` +
   iterative ball-carving and heavy-ball deletion on `F = (G[W])^5` using
   `oddPower5_isKSubdivInducedMinorFree` and `gamma_sphere_minor_bound`.
2. **Lemma 2.1(3) (`weighted_fracSparseCover_of_kSubdivFree`)**:
   Zero-thickening cluster lift from `ballIntGraph Γ ℓ ρ₀` on `lightVerts ℓ ρ₀` (plus weight-`1`
   singletons on heavy vertices) yields a weighted fractional weak `(4 * (20 * r + 4), 2 * τ)`-
   point-sparse cover of `(Fin n, vertexDist Γ ℓ)` at any scale `Δ > 0`.
3. **Unconditional `O(log h + log log n)` Separating Decomposition
   (`kSubdivInducedMinorFree_separatingDecomp_logLog`,
    `inducedMinorFree_separatingDecomp_logLog`)**:
   Setting `τ = 4` and `r = ⌈42 + 2 log(max h 2) + log(log(max n 2) + 2)⌉` and applying
   `fracSparseCover_to_separatingDecomp` yields
   `HasWeakDiamSeparatingDecomp Γ ℓ Δ (250000 * (log(max h 2) + log(log(max n 2) + 2) + 1))`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

section Helpers

/-- Induced subgraphs (`comap` by an embedding) preserve `K_h^{(1)}`-induced-minor-freeness. -/
lemma isKSubdivInducedMinorFree_comap {h m n : ℕ} {G : SimpleGraph (Fin n)}
    (hfree : IsKSubdivInducedMinorFree h G) (ι : Fin m ↪ Fin n) :
    IsKSubdivInducedMinorFree h (G.comap ι) := by
  classical
  intro hm
  apply hfree
  obtain ⟨branch, hne, hdisj, hconn, hadj⟩ := hm
  refine ⟨fun u => (branch u).image ι, ?_, ?_, ?_, ?_⟩
  · intro u; exact (hne u).image ι
  · intro u v huv
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mp (hdisj u v huv) ha (ι.injective hab ▸ hb)
  · intro u
    have hc := hconn u
    obtain ⟨w0, hw0⟩ := (hne u).image ι
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨w0, hw0⟩⟩
    obtain ⟨a0, ha0, ha_eq⟩ := Finset.mem_image.mp a.2
    obtain ⟨b0, hb0, hb_eq⟩ := Finset.mem_image.mp b.2
    have hr := hc ⟨a0, ha0⟩ ⟨b0, hb0⟩
    have hmap : ∀ {x y : {z : Fin m // z ∈ branch u}},
        ((G.comap ι).induce {z : Fin m | z ∈ branch u}).Reachable x y →
        (G.induce {z : Fin n | z ∈ (branch u).image ι}).Reachable
          ⟨ι x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
          ⟨ι y.1, Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩⟩ := by
      intro x y hxy
      obtain ⟨p⟩ := hxy
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons s t _ hst q ih =>
        exact (show (G.induce {z : Fin n | z ∈ (branch u).image ι}).Adj
          ⟨ι s.1, Finset.mem_image.mpr ⟨s.1, s.2, rfl⟩⟩
          ⟨ι t.1, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩ from hst).reachable.trans ih
    have hr' := hmap hr
    dsimp only at hr'
    have ha_sub : (⟨ι a0, Finset.mem_image.mpr ⟨a0, ha0, rfl⟩⟩ :
        {v : Fin n | v ∈ (branch u).image ι}) = a := Subtype.ext ha_eq
    have hb_sub : (⟨ι b0, Finset.mem_image.mpr ⟨b0, hb0, rfl⟩⟩ :
        {v : Fin n | v ∈ (branch u).image ι}) = b := Subtype.ext hb_eq
    exact ha_sub ▸ hb_sub ▸ hr'
  · intro u v huv
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := (hadj u v huv).mp h
      exact ⟨ι a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ι b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hab⟩
    · rintro ⟨_, ha', _, hb', hab⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      exact (hadj u v huv).mpr ⟨a, ha, b, hb, hab⟩

/-- Monotonicity of `HasWeakDiamSeparatingDecomp` in the padding parameter `β`. -/
lemma HasWeakDiamSeparatingDecomp.mono {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {Δ β₁ β₂ : ℝ} (hΔ : 0 < Δ) (hβ : β₁ ≤ β₂)
    (h : HasWeakDiamSeparatingDecomp Γ ℓ Δ β₁) :
    HasWeakDiamSeparatingDecomp Γ ℓ Δ β₂ := by
  obtain ⟨K, C, w, cl, hw_nn, hw_sum, hdiam, hsep⟩ := h
  refine ⟨K, C, w, cl, hw_nn, hw_sum, hdiam, fun u v huv => ?_⟩
  have h1 := hsep u v huv
  exact h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hβ (le_of_lt hΔ))
    (vertexDist_nonneg Γ hℓ u v))

/-- Mapping a walk through a `comap` embedding preserves reachability and does not increase
graph distance. -/
lemma comap_dist_le {m n : ℕ} {G : SimpleGraph (Fin n)} (ι : Fin m ↪ Fin n)
    {a b : Fin m} (h : (G.comap ι).Reachable a b) :
    G.Reachable (ι a) (ι b) ∧ G.dist (ι a) (ι b) ≤ (G.comap ι).dist a b := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hwalk : ∀ {x y : Fin m} (q : (G.comap ι).Walk x y),
      ∃ q' : G.Walk (ι x) (ι y), q'.length = q.length := by
    intro x y q
    induction q with
    | nil => exact ⟨.nil, rfl⟩
    | @cons s t _ hst r ih =>
      obtain ⟨r', hr'⟩ := ih
      exact ⟨SimpleGraph.Walk.cons hst r', by simp [hr']⟩
  obtain ⟨p', hp'⟩ := hwalk p
  exact ⟨⟨p'⟩, (SimpleGraph.dist_le p').trans (by rw [hp', hp])⟩

/-- Every walk of length `L` in `graphPow H 5` translates to `H.dist ≤ 5 * L`. -/
lemma graphPow5_dist_le {m : ℕ} {H : SimpleGraph (Fin m)}
    {a b : Fin m} (h : (graphPow H 5).Reachable a b) :
    H.Reachable a b ∧ H.dist a b ≤ 5 * (graphPow H 5).dist a b := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hwalk : ∀ {x y : Fin m} (q : (graphPow H 5).Walk x y),
      H.Reachable x y ∧ H.dist x y ≤ 5 * q.length := by
    intro x y q
    induction q with
    | nil => exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
    | @cons s t z hst r ih =>
      have hst' : H.Reachable s t ∧ H.dist s t ≤ 5 := hst.2
      refine ⟨hst'.1.trans ih.1, ?_⟩
      have htri := graph_dist_triangle hst'.1 ih.1
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hres := hwalk p
  exact ⟨hres.1, hres.2.trans (by rw [hp])⟩

/-- Canonical embedding `Fin U.card ↪ Fin m` enumerating a `Finset (Fin m)`. -/
noncomputable def finsetEmb {m : ℕ} (U : Finset (Fin m)) : Fin U.card ↪ Fin m :=
  ⟨fun i => (finsetCardEquiv U i).1, fun _ _ hij =>
    (finsetCardEquiv U).injective (Subtype.ext hij)⟩

/-- Induced closed `d`-ball around `w ∈ U` inside `F[U]`, viewed as a subset of `Fin m`. -/
noncomputable def inducedBall {m : ℕ} (F : SimpleGraph (Fin m)) (U : Finset (Fin m))
    (w : Fin m) (hw : w ∈ U) (d : ℕ) : Finset (Fin m) := by
  classical
  let eU := finsetCardEquiv U
  exact (graphBall (F.comap (finsetEmb U)) (eU.symm ⟨w, hw⟩) d).image (finsetEmb U)

lemma inducedBall_subset {m : ℕ} (F : SimpleGraph (Fin m)) (U : Finset (Fin m))
    (w : Fin m) (hw : w ∈ U) (d : ℕ) :
    inducedBall F U w hw d ⊆ U := by
  classical
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact (finsetCardEquiv U i).2

lemma self_mem_inducedBall {m : ℕ} (F : SimpleGraph (Fin m)) (U : Finset (Fin m))
    (w : Fin m) (hw : w ∈ U) (d : ℕ) :
    w ∈ inducedBall F U w hw d := by
  classical
  let eU := finsetCardEquiv U
  refine Finset.mem_image.mpr ⟨eU.symm ⟨w, hw⟩, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _,
      by rw [SimpleGraph.dist_self]; exact Nat.zero_le d⟩
  · change (eU (eU.symm ⟨w, hw⟩)).1 = w
    rw [Equiv.apply_symm_apply]

lemma inducedBall_mono_rad {m : ℕ} (F : SimpleGraph (Fin m)) (U : Finset (Fin m))
    (w : Fin m) (hw : w ∈ U) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    inducedBall F U w hw d₁ ⊆ inducedBall F U w hw d₂ := by
  classical
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' := (Finset.mem_filter.mp hi).2
  exact Finset.mem_image.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1, hi'.2.trans hd⟩, rfl⟩

lemma inducedBall_mono_set {m : ℕ} (F : SimpleGraph (Fin m)) {U' U : Finset (Fin m)}
    (hsub : U' ⊆ U) (w : Fin m) (hw' : w ∈ U') (d : ℕ) :
    inducedBall F U' w hw' d ⊆ inducedBall F U w (hsub hw') d := by
  classical
  let eU' := finsetCardEquiv U'
  let eU := finsetCardEquiv U
  let ι_inc : Fin U'.card ↪ Fin U.card :=
    ⟨fun i => eU.symm ⟨(eU' i).1, hsub (eU' i).2⟩, fun i j hij => by
      have h1 := congrArg Subtype.val (eU.symm.injective hij)
      exact eU'.injective (Subtype.ext h1)⟩
  have hcomp : ∀ i : Fin U'.card, finsetEmb U (ι_inc i) = finsetEmb U' i := fun i => by
    change (eU (eU.symm ⟨(eU' i).1, hsub (eU' i).2⟩)).1 = (eU' i).1
    rw [Equiv.apply_symm_apply]
  have hcomap_eq : F.comap (finsetEmb U') = (F.comap (finsetEmb U)).comap ι_inc := by
    ext i j; simp [SimpleGraph.comap_adj, hcomp]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' := (Finset.mem_filter.mp hi).2
  rw [hcomap_eq] at hi'
  have hcd := comap_dist_le ι_inc hi'.1
  have hsrc : ι_inc (eU'.symm ⟨w, hw'⟩) = eU.symm ⟨w, hsub hw'⟩ := by
    apply eU.injective
    apply Subtype.ext
    change (eU (eU.symm ⟨(eU' (eU'.symm ⟨w, hw'⟩)).1, _⟩)).1 = (eU (eU.symm ⟨w, hsub hw'⟩)).1
    simp [Equiv.apply_symm_apply]
  rw [hsrc] at hcd
  exact Finset.mem_image.mpr ⟨ι_inc i,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd.1, hcd.2.trans hi'.2⟩, hcomp i⟩

lemma inducedBall_weakDiam {m : ℕ} (F : SimpleGraph (Fin m)) (U : Finset (Fin m))
    (w : Fin m) (hw : w ∈ U) (d : ℕ) :
    HasWeakGraphDiam F (inducedBall F U w hw d) (2 * d) := by
  classical
  intro a ha b hb
  obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ib, hib, rfl⟩ := Finset.mem_image.mp hb
  have ha' := (Finset.mem_filter.mp hia).2
  have hb' := (Finset.mem_filter.mp hib).2
  have hab_r : (F.comap (finsetEmb U)).Reachable ia ib := ha'.1.symm.trans hb'.1
  have hab_d : (F.comap (finsetEmb U)).dist ia ib ≤ 2 * d := by
    have htri := graph_dist_triangle ha'.1.symm hb'.1
    have hsym : (F.comap (finsetEmb U)).dist ia ((finsetCardEquiv U).symm ⟨w, hw⟩) =
        (F.comap (finsetEmb U)).dist ((finsetCardEquiv U).symm ⟨w, hw⟩) ia := SimpleGraph.dist_comm
    omega
  have hcd := comap_dist_le (finsetEmb U) hab_r
  exact ⟨hcd.1, hcd.2.trans hab_d⟩

lemma inducedBall_nonadj_sdiff {m : ℕ} (F : SimpleGraph (Fin m)) (U : Finset (Fin m))
    (w : Fin m) (hw : w ∈ U) (d : ℕ) :
    ∀ a ∈ inducedBall F U w hw d, ∀ b ∈ U \ inducedBall F U w hw (d + 1), ¬ F.Adj a b := by
  classical
  intro a ha b hb hadj
  obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp ha
  have ha' := (Finset.mem_filter.mp hia).2
  have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
  have hb_not : b ∉ inducedBall F U w hw (d + 1) := (Finset.mem_sdiff.mp hb).2
  let eU := finsetCardEquiv U
  let ib : Fin U.card := eU.symm ⟨b, hbU⟩
  have hib_eq : finsetEmb U ib = b := by
    change (eU (eU.symm ⟨b, hbU⟩)).1 = b; rw [Equiv.apply_symm_apply]
  have hadj_U : (F.comap (finsetEmb U)).Adj ia ib := by
    change F.Adj (finsetEmb U ia) (finsetEmb U ib)
    rwa [hib_eq]
  have hreach_b : (F.comap (finsetEmb U)).Reachable (eU.symm ⟨w, hw⟩) ib :=
    ha'.1.trans hadj_U.reachable
  have hdist_b : (F.comap (finsetEmb U)).dist (eU.symm ⟨w, hw⟩) ib ≤ d + 1 := by
    have htri := graph_dist_triangle ha'.1 hadj_U.reachable
    have h1 : (F.comap (finsetEmb U)).dist ia ib ≤ 1 :=
      (SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj_U .nil)).trans (by simp)
    dsimp only [eU] at htri ⊢
    omega
  exact hb_not (Finset.mem_image.mpr
    ⟨ib, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_b, hdist_b⟩, hib_eq⟩)

lemma sum_inducedBall_eq {m : ℕ} (F : SimpleGraph (Fin m)) (U : Finset (Fin m))
    (w : Fin m) (hw : w ∈ U) (d : ℕ) (f : Fin m → ℝ) :
    ∑ v ∈ inducedBall F U w hw d, f v =
      ∑ i ∈ graphBall (F.comap (finsetEmb U)) ((finsetCardEquiv U).symm ⟨w, hw⟩) d,
        f (finsetEmb U i) := by
  classical
  exact Finset.sum_image fun _ _ _ _ h => (finsetEmb U).injective h

end Helpers

/-! ## Section 1: Unweighted Fractional Sparse Cover (Theorem 4.1(2)) -/

section UnweightedCover

set_option maxHeartbeats 600000 in
-- Iterative ball-carving and heavy-ball deletion induction on `F = (G[W])^5`.
/-- **Theorem 4.1(2) (Unweighted Fractional Point-Sparse Cover for `K_h^{(1)}`-IM-Free Graphs)**:
for every `K_h^{(1)}`-induced-minor-free graph `G` on `Fin n` (`1 ≤ n`, `2 ≤ h`), `r ≥ 2`, and
`τ ≥ 2` satisfying `8 * (3 * 10^10 * r^2 * h^2) * (2 * log(4 n) + 2) ≤ τ^(r - 1)`,
`G` admits an unweighted fractional weak `(20 * r + 4, 2 * τ)`-point-sparse cover of all
closed `1`-balls. -/
theorem unweighted_fracSparseCover_of_kSubdivFree {n h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : IsKSubdivInducedMinorFree h G)
    {r : ℕ} (hr : 2 ≤ r) {τ : ℝ} (hτ : 2 ≤ τ)
    (hcond : 8 * ((3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2) *
        (2 * Real.log (4 * (n : ℝ)) + 2) ≤ τ ^ (r - 1)) :
    HasUnweightedFracSparseCover G (20 * r + 4) (2 * τ) := by
  classical
  rcases farkas_unweighted_fracSparseCover hn G (by omega : 2 ≤ 20 * r + 4)
      (by linarith : 0 < 2 * τ) with
    hcov | ⟨μ, ν, hμ_nn, hμ_sum, hν_nn, hν_sum, hdual⟩
  · exact hcov
  exfalso
  obtain ⟨W, π, hW_ne, hπ_nn, hπ_out, hπ_sum, hexp⟩ :=
    two_to_one_measure_reduction hn G (by omega : 4 ≤ 20 * r + 4) (by linarith : 0 < 2 * τ)
      hμ_nn hμ_sum hν_nn hν_sum hdual
  -- Work in `GW := G[W]` and its 5th power `F := GW^5`.
  let eW := finsetCardEquiv W
  let ιW : Fin W.card ↪ Fin n := finsetEmb W
  let GW : SimpleGraph (Fin W.card) := G.comap ιW
  let F : SimpleGraph (Fin W.card) := graphPow GW 5
  have hGW_free : IsKSubdivInducedMinorFree h GW := isKSubdivInducedMinorFree_comap hfree ιW
  have hF_free : IsKSubdivInducedMinorFree h F := oddPower5_isKSubdivInducedMinorFree hGW_free
  let πW : Fin W.card → ℝ := fun i => π (ιW i)
  have hπW_nn : ∀ i, 0 ≤ πW i := fun i => hπ_nn (ιW i)
  have hπW_sum : ∑ i : Fin W.card, πW i = 1 := by
    rw [← hπ_sum, ← Finset.sum_coe_sort W]
    exact Fintype.sum_equiv eW (fun i => π (eW i).1) (fun x => π x.1) (fun _ => rfl)
  -- Trim light vertices: `W₀ := {i | 1 / (4 * n) ≤ πW i}` retains mass `≥ 3 / 4`.
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let W₀ : Finset (Fin W.card) := Finset.univ.filter fun i => 1 / (4 * (n : ℝ)) ≤ πW i
  have hW₀_mass : (3 : ℝ) / 4 ≤ ∑ i ∈ W₀, πW i := by
    have hcard_le : (W.card : ℝ) ≤ (n : ℝ) := by
      have h1 : W.card ≤ Fintype.card (Fin n) := Finset.card_le_univ W
      simpa using (Nat.cast_le (α := ℝ)).mpr h1
    have hrest : ∑ i ∈ Finset.univ \ W₀, πW i ≤ 1 / 4 := by
      calc ∑ i ∈ Finset.univ \ W₀, πW i
          ≤ ∑ _i ∈ Finset.univ \ W₀, (1 / (4 * (n : ℝ))) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hnot : ¬ (1 / (4 * (n : ℝ)) ≤ πW i) := by
              have h2 := (Finset.mem_sdiff.mp hi).2
              simpa [W₀] using h2
            linarith
        _ = ((Finset.univ \ W₀).card : ℝ) * (1 / (4 * (n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (W.card : ℝ) * (1 / (4 * (n : ℝ))) := by
            have hcle : ((Finset.univ \ W₀).card : ℝ) ≤ (W.card : ℝ) := by
              have h1 : (Finset.univ \ W₀).card ≤ Fintype.card (Fin W.card) := Finset.card_le_univ _
              simpa using (Nat.cast_le (α := ℝ)).mpr h1
            exact mul_le_mul_of_nonneg_right hcle (by positivity)
        _ ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 / 4 := by field_simp
    have hsplit := Finset.sum_sdiff (Finset.subset_univ W₀) (f := πW)
    linarith [hπW_sum]
  -- Parameters `M`, `K`, `ε`.
  let M : ℝ := (3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2
  have hM_pos : 0 < M := by
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    dsimp only [M]; positivity
  have hτ_pos : 0 < τ := by linarith
  have hτpow_pos : 0 < τ ^ (r - 1) := pow_pos hτ_pos (r - 1)
  let ε : ℝ := 2 * M / τ ^ (r - 1)
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  let K : ℕ := Nat.clog 2 (4 * n) + 1
  have hK_le : (K : ℝ) ≤ 2 * Real.log (4 * (n : ℝ)) + 2 := by
    have h4n : 4 ≤ 4 * n := by omega
    have hclog_pos : 1 ≤ Nat.clog 2 (4 * n) := by
      have : 1 < 4 * n := by omega
      have h0 : Nat.clog 2 (4 * n) ≠ 0 := by
        intro h0
        have := Nat.le_pow_clog (by omega : 1 < 2) (4 * n)
        rw [h0] at this; omega
      omega
    have hpow_lt : (2 : ℕ) ^ (Nat.clog 2 (4 * n) - 1) < 4 * n :=
      Nat.pow_pred_clog_lt_self (by omega : 1 < 2) (by omega : 1 < 4 * n)
    have hpow_ltR : ((2 : ℝ) ^ (Nat.clog 2 (4 * n) - 1)) < 4 * (n : ℝ) := by
      exact_mod_cast hpow_lt
    have hlog_lt := Real.log_lt_log
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 (4 * n) - 1)) hpow_ltR
    rw [Real.log_pow] at hlog_lt
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcast : ((Nat.clog 2 (4 * n) - 1 : ℕ) : ℝ) = (Nat.clog 2 (4 * n) : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    have hKcast : (K : ℝ) = (Nat.clog 2 (4 * n) : ℝ) + 1 := by
      dsimp only [K]; push_cast; ring
    have hnn : (0 : ℝ) ≤ (Nat.clog 2 (4 * n) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Nat.clog 2 (4 * n) : ℝ) := by exact_mod_cast hclog_pos
      linarith
    nlinarith
  have hKε_le : (K : ℝ) * ε ≤ 1 / 4 := by
    have h1 : 8 * M * (K : ℝ) ≤ τ ^ (r - 1) := by
      calc 8 * M * (K : ℝ)
          ≤ 8 * M * (2 * Real.log (4 * (n : ℝ)) + 2) :=
            mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ ≤ τ ^ (r - 1) := hcond
    dsimp only [ε]
    rw [mul_div_assoc', div_le_iff₀ hτpow_pos]
    linarith
  have hhalf_K_lt : ((1 : ℝ) / 2) ^ K < 1 / (4 * (n : ℝ)) := by
    have hle_pow : (4 * n : ℕ) ≤ 2 ^ Nat.clog 2 (4 * n) :=
      Nat.le_pow_clog (by omega : 1 < 2) (4 * n)
    have hle_powR : 4 * (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (4 * n) := by exact_mod_cast hle_pow
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 (4 * n) := by positivity
    dsimp only [K]
    rw [pow_succ, one_div_pow]
    have hdiv : 1 / ((2 : ℝ) ^ Nat.clog 2 (4 * n)) ≤ 1 / (4 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hle_powR
    have hpos_rhs : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
    linarith
  -- Main iterative ball-carving + heavy-ball-deletion induction on `U.card + (K - j)`.
  have hloop : ∀ m_meas : ℕ, ∀ (U : Finset (Fin W.card)) (j : ℕ),
      U ⊆ W₀ → j ≤ K → U.card + (K - j) ≤ m_meas →
      (∀ (w : Fin W.card) (hw : w ∈ U),
        ∑ v ∈ inducedBall F U w hw (r + 1), πW v ≤ ((1 : ℝ) / 2) ^ j) →
      ∃ 𝒮 : Finset (Finset (Fin W.card)),
        (∀ S ∈ 𝒮, S ⊆ U ∧ S.Nonempty ∧ HasWeakGraphDiam F S (4 * r)) ∧
        (∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ≠ S₂ →
          Disjoint S₁ S₂ ∧ ∀ a ∈ S₁, ∀ b ∈ S₂, ¬ F.Adj a b) ∧
        ∑ v ∈ U, πW v ≤ τ * (∑ S ∈ 𝒮, ∑ v ∈ S, πW v) +
          ((K - j : ℕ) : ℝ) * ε * (∑ v ∈ U, πW v) := by
    intro m_meas
    induction m_meas with
    | zero =>
      intro U j _ _ hm _
      have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hU0
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ m_meas ih =>
      intro U j hUW₀ hjK hm hball_cap
      by_cases hUemp : U = ∅
      · subst hUemp
        exact ⟨∅, by simp, by simp, by simp⟩
      have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUemp
      have hj_lt : j < K := by
        by_contra hge
        have hj_eq : j = K := by omega
        subst hj_eq
        obtain ⟨w, hw⟩ := hUne
        have hw0 : 1 / (4 * (n : ℝ)) ≤ πW w := (Finset.mem_filter.mp (hUW₀ hw)).2
        have hw_le : πW w ≤ ∑ v ∈ inducedBall F U w hw (r + 1), πW v :=
          Finset.single_le_sum (fun v _ => hπW_nn v) (self_mem_inducedBall F U w hw (r + 1))
        linarith [hball_cap w hw]
      -- Subcase A: some `w ∈ U` and `t ∈ [r + 1, 2 * r - 1]` have bounded expansion `≤ τ`.
      by_cases hcarve : ∃ (w : Fin W.card) (hw : w ∈ U) (t : ℕ),
          r + 1 ≤ t ∧ t ≤ 2 * r - 1 ∧
          ∑ v ∈ inducedBall F U w hw (t + 1), πW v ≤
            τ * ∑ v ∈ inducedBall F U w hw t, πW v
      · obtain ⟨w, hw, t, ht_lo, ht_hi, hstep_le⟩ := hcarve
        let S : Finset (Fin W.card) := inducedBall F U w hw t
        let B : Finset (Fin W.card) := inducedBall F U w hw (t + 1)
        let U' : Finset (Fin W.card) := U \ B
        have hSU : S ⊆ U := inducedBall_subset F U w hw t
        have hBU : B ⊆ U := inducedBall_subset F U w hw (t + 1)
        have hSB : S ⊆ B := inducedBall_mono_rad F U w hw (Nat.le_succ t)
        have hSne : S.Nonempty := ⟨w, self_mem_inducedBall F U w hw t⟩
        have hU'sub : U' ⊆ U := Finset.sdiff_subset
        have hU'card : U'.card < U.card := by
          have hlt : U' ⊂ U := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨hU'sub, fun heq => ?_⟩
            have hwB : w ∈ B := self_mem_inducedBall F U w hw (t + 1)
            have hwU' : w ∈ U' := heq.symm ▸ hw
            exact (Finset.mem_sdiff.mp hwU').2 hwB
          exact Finset.card_lt_card hlt
        have hball_cap' : ∀ (w' : Fin W.card) (hw' : w' ∈ U'),
            ∑ v ∈ inducedBall F U' w' hw' (r + 1), πW v ≤ ((1 : ℝ) / 2) ^ j := fun w' hw' => by
          calc ∑ v ∈ inducedBall F U' w' hw' (r + 1), πW v
              ≤ ∑ v ∈ inducedBall F U w' (hU'sub hw') (r + 1), πW v :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (inducedBall_mono_set F hU'sub w' hw' (r + 1)) (fun v _ _ => hπW_nn v)
            _ ≤ ((1 : ℝ) / 2) ^ j := hball_cap w' (hU'sub hw')
        obtain ⟨𝒮', h𝒮'_prop, h𝒮'_sep, h𝒮'_mass⟩ :=
          ih U' j (hU'sub.trans hUW₀) hjK (by omega) hball_cap'
        have hS_disj_U' : Disjoint S U' := by
          rw [Finset.disjoint_left]
          intro x hxS hxU'
          exact (Finset.mem_sdiff.mp hxU').2 (hSB hxS)
        have hS_nonadj_U' : ∀ a ∈ S, ∀ b ∈ U', ¬ F.Adj a b :=
          inducedBall_nonadj_sdiff F U w hw t
        have hS_not_mem : S ∉ 𝒮' := by
          intro hmem
          obtain ⟨hsub', _, _⟩ := h𝒮'_prop S hmem
          obtain ⟨x, hxS⟩ := hSne
          exact Finset.disjoint_left.mp hS_disj_U' hxS (hsub' hxS)
        refine ⟨insert S 𝒮', ?_, ?_, ?_⟩
        · intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX'
          · refine ⟨hSU, hSne, fun a ha b hb => ?_⟩
            have h := inducedBall_weakDiam F U w hw t a ha b hb
            exact ⟨h.1, h.2.trans (by omega)⟩
          · obtain ⟨h1, h2, h3⟩ := h𝒮'_prop X hX'
            exact ⟨h1.trans hU'sub, h2, h3⟩
        · intro X₁ hX₁ X₂ hX₂ hne
          rcases Finset.mem_insert.mp hX₁ with rfl | hX₁' <;>
          rcases Finset.mem_insert.mp hX₂ with rfl | hX₂'
          · exact absurd rfl hne
          · have hsub2 := (h𝒮'_prop X₂ hX₂').1
            exact ⟨hS_disj_U'.mono_right hsub2, fun a ha b hb => hS_nonadj_U' a ha b (hsub2 hb)⟩
          · have hsub1 := (h𝒮'_prop X₁ hX₁').1
            exact ⟨(hS_disj_U'.mono_right hsub1).symm,
              fun a ha b hb hadj => hS_nonadj_U' b hb a (hsub1 ha) hadj.symm⟩
          · exact h𝒮'_sep X₁ hX₁' X₂ hX₂' hne
        · have hU_split : ∑ v ∈ U, πW v = (∑ v ∈ B, πW v) + (∑ v ∈ U', πW v) := by
            have hs := Finset.sum_sdiff hBU (f := πW)
            linarith
          have hU'_le_U : ∑ v ∈ U', πW v ≤ ∑ v ∈ U, πW v :=
            Finset.sum_le_sum_of_subset_of_nonneg hU'sub (fun v _ _ => hπW_nn v)
          have hcoef_nn : 0 ≤ ((K - j : ℕ) : ℝ) * ε := by positivity
          rw [Finset.sum_insert hS_not_mem, mul_add]
          nlinarith
      · -- Subcase B: every `w ∈ U` expands by `> τ` at every step `t ∈ [r + 1, 2 * r - 1]`.
        push Not at hcarve
        have hexp_all : ∀ (w : Fin W.card) (hw : w ∈ U),
            τ ^ (r - 1) * (∑ v ∈ inducedBall F U w hw (r + 1), πW v) ≤
              ∑ v ∈ inducedBall F U w hw (2 * r), πW v := by
          intro w hw
          have hstep_ind : ∀ k : ℕ, k ≤ r - 1 →
              τ ^ k * (∑ v ∈ inducedBall F U w hw (r + 1), πW v) ≤
                ∑ v ∈ inducedBall F U w hw (r + 1 + k), πW v := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ihk =>
              intro hk
              have h1 := ihk (by omega)
              have h2 := le_of_lt (hcarve w hw (r + 1 + k) (by omega) (by omega))
              have h3 : r + 1 + (k + 1) = r + 1 + k + 1 := by omega
              rw [h3, pow_succ', mul_assoc]
              exact (mul_le_mul_of_nonneg_left h1 (le_of_lt hτ_pos)).trans h2
          have hfinal := hstep_ind (r - 1) le_rfl
          have heq : r + 1 + (r - 1) = 2 * r := by omega
          rwa [heq] at hfinal
        -- Delete heavy vertices `H_big := {w ∈ U | (1/2)^(j+1) < ballMass(U, w, r + 1)}`.
        let H_big : Finset (Fin W.card) :=
          U.filter fun w => ∃ hw : w ∈ U, ((1 : ℝ) / 2) ^ (j + 1) <
            ∑ v ∈ inducedBall F U w hw (r + 1), πW v
        let U' : Finset (Fin W.card) := U \ H_big
        have hHsub : H_big ⊆ U := Finset.filter_subset _ U
        have hU'sub : U' ⊆ U := Finset.sdiff_subset
        have hU'_cap : ∀ (w : Fin W.card) (hw' : w ∈ U'),
            ∑ v ∈ inducedBall F U' w hw' (r + 1), πW v ≤ ((1 : ℝ) / 2) ^ (j + 1) := by
          intro w hw'
          have hwU : w ∈ U := hU'sub hw'
          have hw_notH : w ∉ H_big := (Finset.mem_sdiff.mp hw').2
          have hle_U : ∑ v ∈ inducedBall F U w hwU (r + 1), πW v ≤ ((1 : ℝ) / 2) ^ (j + 1) := by
            by_contra hgt; push Not at hgt
            exact hw_notH (Finset.mem_filter.mpr ⟨hwU, hwU, hgt⟩)
          calc ∑ v ∈ inducedBall F U' w hw' (r + 1), πW v
              ≤ ∑ v ∈ inducedBall F U w hwU (r + 1), πW v :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (inducedBall_mono_set F hU'sub w hw' (r + 1)) (fun v _ _ => hπW_nn v)
            _ ≤ ((1 : ℝ) / 2) ^ (j + 1) := hle_U
        -- Bound `πW(H_big) ≤ ε * πW(U)` via `gamma_sphere_minor_bound` on `F[U]`.
        have hH_mass_le : ∑ v ∈ H_big, πW v ≤ ε * ∑ v ∈ U, πW v := by
          let ZU : ℝ := ∑ v ∈ U, πW v
          have hZU_pos : 0 < ZU := by
            obtain ⟨w, hw⟩ := hUne
            have hw0 : 1 / (4 * (n : ℝ)) ≤ πW w := (Finset.mem_filter.mp (hUW₀ hw)).2
            have hw_le : πW w ≤ ZU := Finset.single_le_sum (fun v _ => hπW_nn v) hw
            have hpos : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
            linarith
          let eU := finsetCardEquiv U
          let FU : SimpleGraph (Fin U.card) := F.comap (finsetEmb U)
          have hFU_free : IsKSubdivInducedMinorFree h FU :=
            isKSubdivInducedMinorFree_comap hF_free (finsetEmb U)
          let πU : Fin U.card → ℝ := fun i => πW (finsetEmb U i) / ZU
          have hπU_nn : ∀ i, 0 ≤ πU i := fun i => div_nonneg (hπW_nn _) (le_of_lt hZU_pos)
          have hπU_sum : ∑ i : Fin U.card, πU i = 1 := by
            dsimp only [πU]
            rw [← Finset.sum_div]
            have hsum_eq : ∑ i : Fin U.card, πW (finsetEmb U i) = ZU := by
              dsimp only [ZU]
              rw [← Finset.sum_coe_sort U]
              exact Fintype.sum_equiv eU (fun i => πW (eU i).1) (fun x => πW x.1) (fun _ => rfl)
            rw [hsum_eq, div_self (ne_of_gt hZU_pos)]
          have hUcard_pos : 1 ≤ U.card := Finset.card_pos.mpr hUne
          have hgam := gamma_sphere_minor_bound hUcard_pos hh hFU_free hr hπU_nn hπU_sum
          dsimp only at hgam
          -- Upper-bound `M1 ≤ (1 / 2)^j / ZU`.
          let hneU : (Finset.univ : Finset (Fin U.card)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          have hM1_le : Finset.univ.sup' hneU (fun i => ∑ v ∈ graphBall FU i (r + 1), πU v) ≤
              ((1 : ℝ) / 2) ^ j / ZU := by
            rw [Finset.sup'_le_iff]
            intro i _
            dsimp only [πU]
            rw [← Finset.sum_div]
            have heq_ball : ∑ v ∈ graphBall FU i (r + 1), πW (finsetEmb U v) =
                ∑ v ∈ inducedBall F U (eU i).1 (eU i).2 (r + 1), πW v := by
              rw [sum_inducedBall_eq]
              have hsym : eU.symm ⟨(eU i).1, (eU i).2⟩ = i := by
                apply eU.injective; apply Subtype.ext
                rw [Equiv.apply_symm_apply]
              rw [hsym]
            rw [heq_ball]
            exact div_le_div_of_nonneg_right (hball_cap (eU i).1 (eU i).2) (le_of_lt hZU_pos)
          have hquad_le : (∑ i : Fin U.card, πW (finsetEmb U i) *
              ∑ v ∈ graphBall FU i (2 * r), πW (finsetEmb U v)) ≤
              M * ((1 : ℝ) / 2) ^ j * ZU := by
            have h1 : (∑ i : Fin U.card, πU i * ∑ v ∈ graphBall FU i (2 * r), πU v) ≤
                M * (((1 : ℝ) / 2) ^ j / ZU) :=
              hgam.trans (mul_le_mul_of_nonneg_left hM1_le (le_of_lt hM_pos))
            have h2 : ∑ i : Fin U.card, πU i * ∑ v ∈ graphBall FU i (2 * r), πU v =
                (∑ i : Fin U.card, πW (finsetEmb U i) *
                  ∑ v ∈ graphBall FU i (2 * r), πW (finsetEmb U v)) / (ZU * ZU) := by
              dsimp only [πU]
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_div, div_mul_div_comm]
            rw [h2] at h1
            have hZU2_pos : 0 < ZU * ZU := mul_pos hZU_pos hZU_pos
            have h3 := (div_le_iff₀ hZU2_pos).mp h1
            have hrhs : M * (((1 : ℝ) / 2) ^ j / ZU) * (ZU * ZU) = M * ((1 : ℝ) / 2) ^ j * ZU := by
              field_simp
            linarith
          -- Lower-bound LHS on `H_big`.
          have hquad_ge : (∑ w ∈ H_big, πW w) * (τ ^ (r - 1) * ((1 : ℝ) / 2) ^ (j + 1)) ≤
              ∑ i : Fin U.card, πW (finsetEmb U i) *
                ∑ v ∈ graphBall FU i (2 * r), πW (finsetEmb U v) := by
            have hrewrite : ∑ i : Fin U.card, πW (finsetEmb U i) *
                  ∑ v ∈ graphBall FU i (2 * r), πW (finsetEmb U v) =
                ∑ x : {v : Fin W.card // v ∈ U}, πW x.1 *
                  ∑ v ∈ inducedBall F U x.1 x.2 (2 * r), πW v := by
              refine Fintype.sum_equiv eU _ _ fun i => ?_
              congr 1
              rw [sum_inducedBall_eq]
              have hsym : eU.symm ⟨(eU i).1, (eU i).2⟩ = i := by
                apply eU.injective; apply Subtype.ext
                rw [Equiv.apply_symm_apply]
              rw [hsym]
            rw [hrewrite, Finset.sum_mul]
            let fU : Fin W.card → ℝ := fun w =>
              if hw : w ∈ U then πW w * ∑ v ∈ inducedBall F U w hw (2 * r), πW v else 0
            have hsum_fU : ∑ x : {v : Fin W.card // v ∈ U}, πW x.1 *
                  ∑ v ∈ inducedBall F U x.1 x.2 (2 * r), πW v = ∑ w ∈ U, fU w := by
              rw [← Finset.sum_coe_sort U]
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [fU]; rw [dif_pos x.2]
            rw [hsum_fU]
            calc ∑ w ∈ H_big, πW w * (τ ^ (r - 1) * ((1 : ℝ) / 2) ^ (j + 1))
                ≤ ∑ w ∈ H_big, fU w := by
                  refine Finset.sum_le_sum fun w hwH => ?_
                  obtain ⟨hwU, _, hgt⟩ := Finset.mem_filter.mp hwH
                  dsimp only [fU]; rw [dif_pos hwU]
                  refine mul_le_mul_of_nonneg_left ?_ (hπW_nn w)
                  exact (mul_le_mul_of_nonneg_left (le_of_lt hgt) (le_of_lt hτpow_pos)).trans
                    (hexp_all w hwU)
              _ ≤ ∑ w ∈ U, fU w :=
                  Finset.sum_le_sum_of_subset_of_nonneg hHsub fun w hwU _ => by
                    dsimp only [fU]; rw [dif_pos hwU]
                    exact mul_nonneg (hπW_nn w) (Finset.sum_nonneg fun v _ => hπW_nn v)
          have hchain := hquad_ge.trans hquad_le
          have hhalf_pos : (0 : ℝ) < ((1 : ℝ) / 2) ^ j := by positivity
          have hpow_split : ((1 : ℝ) / 2) ^ (j + 1) = ((1 : ℝ) / 2) ^ j * (1 / 2) := by
            rw [pow_succ]
          rw [hpow_split] at hchain
          have hcancel : (∑ w ∈ H_big, πW w) * (τ ^ (r - 1) * (1 / 2)) ≤ M * ZU := by
            nlinarith
          dsimp only [ε]
          rw [div_mul_eq_mul_div, le_div_iff₀ hτpow_pos]
          linarith
        -- Recurse on `(U', j + 1)` with strictly smaller measure `U'.card + (K - (j + 1))`.
        have hU'card_le : U'.card ≤ U.card := Finset.card_le_card hU'sub
        have hmeas_lt : U'.card + (K - (j + 1)) ≤ m_meas := by omega
        obtain ⟨𝒮, h𝒮_prop, h𝒮_sep, h𝒮_mass⟩ :=
          ih U' (j + 1) (hU'sub.trans hUW₀) (by omega) hmeas_lt hU'_cap
        refine ⟨𝒮, fun S hS => let h := h𝒮_prop S hS; ⟨h.1.trans hU'sub, h.2.1, h.2.2⟩,
          h𝒮_sep, ?_⟩
        have hU_split : ∑ v ∈ U, πW v = (∑ v ∈ H_big, πW v) + (∑ v ∈ U', πW v) := by
          have hs := Finset.sum_sdiff hHsub (f := πW)
          linarith
        have hU'_le_U : ∑ v ∈ U', πW v ≤ ∑ v ∈ U, πW v :=
          Finset.sum_le_sum_of_subset_of_nonneg hU'sub (fun v _ _ => hπW_nn v)
        have hKj_eq : ((K - j : ℕ) : ℝ) = ((K - (j + 1) : ℕ) : ℝ) + 1 := by
          have hnat : K - j = K - (j + 1) + 1 := by omega
          rw [hnat]; push_cast; ring
        have hcoef_nn : 0 ≤ ((K - (j + 1) : ℕ) : ℝ) * ε := by positivity
        rw [hKj_eq]
        nlinarith
  -- Run `hloop` on `(W₀, 0)`!
  have hW₀_cap : ∀ (w : Fin W.card) (hw : w ∈ W₀),
      ∑ v ∈ inducedBall F W₀ w hw (r + 1), πW v ≤ ((1 : ℝ) / 2) ^ 0 := fun w hw => by
    rw [pow_zero]
    calc ∑ v ∈ inducedBall F W₀ w hw (r + 1), πW v
        ≤ ∑ v : Fin W.card, πW v := Finset.sum_le_univ_sum_of_nonneg hπW_nn
      _ = 1 := hπW_sum
  obtain ⟨𝒮, h𝒮_prop, h𝒮_sep, h𝒮_mass⟩ :=
    hloop (W₀.card + K) W₀ 0 (Finset.Subset.refl _) (Nat.zero_le K) (by simp) hW₀_cap
  simp only [Nat.sub_zero] at h𝒮_mass
  have hW₀_le1 : ∑ v ∈ W₀, πW v ≤ 1 := by
    calc ∑ v ∈ W₀, πW v ≤ ∑ v : Fin W.card, πW v := Finset.sum_le_univ_sum_of_nonneg hπW_nn
      _ = 1 := hπW_sum
  have hW₀_nn : 0 ≤ ∑ v ∈ W₀, πW v := Finset.sum_nonneg fun v _ => hπW_nn v
  have h𝒮_mass_ge : 1 ≤ (2 * τ) * ∑ S ∈ 𝒮, ∑ v ∈ S, πW v := by
    have h1 : (K : ℝ) * ε * (∑ v ∈ W₀, πW v) ≤ 1 / 4 := by
      calc (K : ℝ) * ε * (∑ v ∈ W₀, πW v)
          ≤ (1 / 4) * 1 := mul_le_mul hKε_le hW₀_le1 hW₀_nn (by norm_num)
        _ = 1 / 4 := by ring
    linarith
  have h𝒮_ne : 𝒮.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty, mul_zero] at h𝒮_mass_ge
    linarith
  -- Map each `S ∈ 𝒮` back to `S_G := S.image ιW ⊆ W`:
  -- (a) `diam_G(S_G) ≤ 20 * r`, (b) `π(S_G) > 0`, (c) `closedNhd2In G W S_G` are pairwise disjoint!
  have hSG_exp : ∀ S ∈ 𝒮,
      (2 * τ) * (∑ v ∈ S, πW v) < ∑ v ∈ closedNhd2In G W (S.image ιW), π v := by
    intro S hS
    obtain ⟨hSU, hSne, hSdiam⟩ := h𝒮_prop S hS
    have hSG_sub : S.image ιW ⊆ W := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (eW i).2
    have hSG_sum : ∑ v ∈ S.image ιW, π v = ∑ i ∈ S, πW i :=
      Finset.sum_image fun _ _ _ _ h => ιW.injective h
    have hSG_pos : 0 < ∑ v ∈ S.image ιW, π v := by
      rw [hSG_sum]
      obtain ⟨i, hiS⟩ := hSne
      have hi0 : 1 / (4 * (n : ℝ)) ≤ πW i := (Finset.mem_filter.mp (hSU hiS)).2
      have hpos : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
      exact lt_of_lt_of_le hpos (hi0.trans (Finset.single_le_sum (fun j _ => hπW_nn j) hiS))
    have hSG_diam : HasWeakGraphDiam G (S.image ιW) (20 * r) := by
      intro x hx y hy
      obtain ⟨ix, hix, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨iy, hiy, rfl⟩ := Finset.mem_image.mp hy
      have hFxy := hSdiam ix hix iy hiy
      have hGWxy := graphPow5_dist_le hFxy.1
      have hGxy := comap_dist_le ιW hGWxy.1
      refine ⟨hGxy.1, ?_⟩
      dsimp only [F, GW] at hFxy hGWxy hGxy
      omega
    rw [← hSG_sum]
    have hres := hexp (S.image ιW) hSG_sub hSG_pos hSG_diam
    simpa [Nat.add_sub_cancel] using hres
  have hSG_disj : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, S₁ ≠ S₂ →
      Disjoint (closedNhd2In G W (S₁.image ιW)) (closedNhd2In G W (S₂.image ιW)) := by
    intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨hdisj, hnonadj⟩ := h𝒮_sep S₁ hS₁ S₂ hS₂ hne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨huW, x₁, hx1W, hux1, s₁, hs1, hx1s1⟩ := (Finset.mem_filter.mp hu1).2
    obtain ⟨_, x₂, hx2W, hux2, s₂, hs2, hx2s2⟩ := (Finset.mem_filter.mp hu2).2
    obtain ⟨i₁, hi1, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨i₂, hi2, rfl⟩ := Finset.mem_image.mp hs2
    -- Build a `GW`-walk of length `≤ 4` from `i₁` to `i₂`.
    let iu := eW.symm ⟨u, huW⟩
    let ix1 := eW.symm ⟨x₁, hx1W⟩
    let ix2 := eW.symm ⟨x₂, hx2W⟩
    have hiu : ιW iu = u := by change (eW (eW.symm ⟨u, huW⟩)).1 = u; rw [Equiv.apply_symm_apply]
    have hix1 : ιW ix1 = x₁ := by
      change (eW (eW.symm ⟨x₁, hx1W⟩)).1 = x₁; rw [Equiv.apply_symm_apply]
    have hix2 : ιW ix2 = x₂ := by
      change (eW (eW.symm ⟨x₂, hx2W⟩)).1 = x₂; rw [Equiv.apply_symm_apply]
    have hstep : ∀ {a b : Fin W.card}, (ιW a = ιW b ∨ G.Adj (ιW a) (ιW b)) →
        GW.Reachable a b ∧ GW.dist a b ≤ 1 := fun {a b} hor => by
      rcases hor with heq | hadj
      · rw [ιW.injective heq]; exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
      · exact dist_le_one_of_eq_or_adj (G := GW) (Or.inr hadj)
    have h1 := hstep (a := i₁) (b := ix1) (by rw [hix1]; exact Or.imp Eq.symm id hx1s1)
    have h2 := hstep (a := ix1) (b := iu) (by rw [hix1, hiu]; exact Or.imp Eq.symm id hux1)
    have h3 := hstep (a := iu) (b := ix2)
      (by rw [hiu, hix2]; exact Or.imp id SimpleGraph.Adj.symm hux2)
    have h4 := hstep (a := ix2) (b := i₂) (by rw [hix2]; exact Or.imp id SimpleGraph.Adj.symm hx2s2)
    have hr12 : GW.Reachable i₁ iu := h1.1.trans h2.1
    have hr34 : GW.Reachable iu i₂ := h3.1.trans h4.1
    have hr14 : GW.Reachable i₁ i₂ := hr12.trans hr34
    have hd14 : GW.dist i₁ i₂ ≤ 5 := by
      have t1 := graph_dist_triangle h1.1 h2.1
      have t2 := graph_dist_triangle h3.1 h4.1
      have t3 := graph_dist_triangle hr12 hr34
      omega
    by_cases heq : i₁ = i₂
    · subst heq; exact Finset.disjoint_left.mp hdisj hi1 hi2
    · exact hnonadj i₁ hi1 i₂ hi2 ⟨heq, hr14, hd14⟩
  -- Sum strict expansion over `𝒮`: `1 ≤ (2 * τ) * ∑ πW(S) < ∑ π(closedNhd2In) ≤ 1`!
  have hstrict : (2 * τ) * (∑ S ∈ 𝒮, ∑ v ∈ S, πW v) <
      ∑ S ∈ 𝒮, ∑ v ∈ closedNhd2In G W (S.image ιW), π v := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty h𝒮_ne hSG_exp
  have hbiUnion_le1 : (∑ S ∈ 𝒮, ∑ v ∈ closedNhd2In G W (S.image ιW), π v) ≤ 1 := by
    rw [← Finset.sum_biUnion hSG_disj]
    have hsubW : 𝒮.biUnion (fun S => closedNhd2In G W (S.image ιW)) ⊆ W := by
      intro u hu
      obtain ⟨S, _, huS⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_filter.mp huS).2.1
    calc ∑ v ∈ 𝒮.biUnion (fun S => closedNhd2In G W (S.image ιW)), π v
        ≤ ∑ v ∈ W, π v := Finset.sum_le_sum_of_subset_of_nonneg hsubW (fun v _ _ => hπ_nn v)
      _ = 1 := hπ_sum
  linarith

end UnweightedCover

/-! ## Section 2: Weighted Zero-Thickening Lift & Unconditional `O(log h + log log n)` Theorem -/

section WeightedAndFinal

/-- **Lemma 2.1(3) (Weighted Fractional Point-Sparse Cover for `K_h^{(1)}`-IM-Free Graphs)**:
lifts the unweighted cover on `ballIntGraph Γ ℓ ρ₀` (`ρ₀ = Δ / (2 * (20 * r + 4))`) with zero
thickening, adding weight-`1` singletons for heavy vertices (`ℓ v > ρ₀`). -/
theorem weighted_fracSparseCover_of_kSubdivFree {n h : ℕ} (hh : 2 ≤ h)
    {Γ : SimpleGraph (Fin n)} (hfree : IsKSubdivInducedMinorFree h Γ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {Δ : ℝ} (hΔ : 0 < Δ)
    {r : ℕ} (hr : 2 ≤ r) {τ : ℝ} (hτ : 2 ≤ τ)
    (hcond : 8 * ((3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2) *
        (2 * Real.log (4 * max (n : ℝ) 1) + 2) ≤ τ ^ (r - 1)) :
    HasFracSparseCover Γ ℓ Δ (4 * (20 * (r : ℝ) + 4)) (2 * τ) := by
  classical
  let R₀ : ℕ := 20 * r + 4
  have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := by dsimp only [R₀]; positivity
  let ρ₀ : ℝ := Δ / (2 * (R₀ : ℝ))
  have hρ₀_pos : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  have hdiv_eq : Δ / (4 * (20 * (r : ℝ) + 4)) = ρ₀ / 2 := by
    dsimp only [ρ₀, R₀]; push_cast; field_simp; ring
  let Lset : Finset (Fin n) := lightVerts ℓ ρ₀
  -- Heavy vertices `v ∉ Lset` have `B(v, ρ₀ / 2) = {v}`.
  have hheavy_ball : ∀ v : Fin n, v ∉ Lset →
      ∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ ρ₀ / 2 → u = v := by
    intro v hv u hru hdu
    by_contra hne
    have h1 := half_endpts_le_vertexDist_of_reachable hℓ hru (Ne.symm hne)
    have hℓv : ρ₀ < ℓ v := by
      have : ¬ (ℓ v ≤ ρ₀) := fun hle => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      linarith
    linarith [hℓ u]
  by_cases hk0 : Lset.card = 0
  · -- All vertices are heavy: singletons `{v}` with weight `1` form a `(1, 1)`-cover!
    have hLemp : Lset = ∅ := Finset.card_eq_zero.mp hk0
    refine ⟨n, fun v => {v}, fun _ => 1, fun _ => zero_le_one, ?_, ?_, ?_⟩
    · intro i u hu v hv
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
      exact ⟨SimpleGraph.Reachable.refl i, by rw [vertexDist_self Γ hℓ i]; exact le_of_lt hΔ⟩
    · intro v
      have hv_mem : v ∈ Finset.univ.filter (fun i : Fin n =>
          ∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / (4 * (20 * (r : ℝ) + 4)) →
            u ∈ ({i} : Finset (Fin n))) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hru hdu => ?_⟩
        rw [hdiv_eq] at hdu
        exact Finset.mem_singleton.mpr (hheavy_ball v (by simp [hLemp]) u hru hdu)
      exact Finset.single_le_sum (fun _ _ => zero_le_one) hv_mem
    · intro v
      have hfilt : Finset.univ.filter (fun i : Fin n => v ∈ ({i} : Finset (Fin n))) = {v} := by
        ext i; simp [eq_comm]
      rw [hfilt, Finset.sum_singleton]
      linarith
  · -- Nonempty `Lset`: apply `unweighted_fracSparseCover_of_kSubdivFree` on `ballIntGraph Γ ℓ ρ₀`.
    have hk_pos : 1 ≤ Lset.card := Nat.pos_of_ne_zero hk0
    let Gint : SimpleGraph (Fin Lset.card) := ballIntGraph Γ ℓ ρ₀
    have hGint_free : IsKSubdivInducedMinorFree h Gint :=
      ballIntGraph_isKSubdivInducedMinorFree hfree hℓ hρ₀_pos
    have hcond_k : 8 * ((3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2) *
        (2 * Real.log (4 * (Lset.card : ℝ)) + 2) ≤ τ ^ (r - 1) := by
      have hkle : (Lset.card : ℝ) ≤ max (n : ℝ) 1 := by
        have h1 : Lset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ Lset
        have h2 : (Lset.card : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr h1
        exact h2.trans (le_max_left _ _)
      have hlog_le : Real.log (4 * (Lset.card : ℝ)) ≤ Real.log (4 * max (n : ℝ) 1) :=
        Real.log_le_log (by positivity) (by linarith)
      have hM_nn : 0 ≤ 8 * ((3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2) := by positivity
      exact (mul_le_mul_of_nonneg_left (by linarith) hM_nn).trans hcond
    obtain ⟨m, C0, lam0, hlam0_nn, hC0_diam, hC0_cov, hC0_ov⟩ :=
      unweighted_fracSparseCover_of_kSubdivFree hk_pos hh Gint hGint_free hr hτ hcond_k
    let e := finsetCardEquiv Lset
    -- Combine `m` lifted clusters and `n` heavy-vertex singletons indexed by `Fin (m + n)`.
    let C_all : Fin (m + n) → Finset (Fin n) := fun idx =>
      if hlt : idx.1 < m then (C0 ⟨idx.1, hlt⟩).image (fun x => (e x).1)
      else {⟨idx.1 - m, by omega⟩}
    let lam_all : Fin (m + n) → ℝ := fun idx =>
      if hlt : idx.1 < m then lam0 ⟨idx.1, hlt⟩
      else if (⟨idx.1 - m, by omega⟩ : Fin n) ∈ Lset then 0 else 1
    -- Helper: walk of length `L` in `Gint` yields `vertexDist Γ ℓ ≤ L * (2 * ρ₀)`.
    have hGint_dist : ∀ {x y : Fin Lset.card}, Gint.Reachable x y →
        Γ.Reachable (e x).1 (e y).1 ∧
          vertexDist Γ ℓ (e x).1 (e y).1 ≤ (Gint.dist x y : ℝ) * (2 * ρ₀) := by
      intro x y hxy
      obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
      have hwalk : ∀ {a b : Fin Lset.card} (q : Gint.Walk a b),
          Γ.Reachable (e a).1 (e b).1 ∧
            vertexDist Γ ℓ (e a).1 (e b).1 ≤ (q.length : ℝ) * (2 * ρ₀) := by
        intro a b q
        induction q with
        | nil =>
          exact ⟨SimpleGraph.Reachable.refl _,
            by rw [vertexDist_self Γ hℓ _]; simp⟩
        | @cons s t _ hst r' ih =>
          have h1 := ballIntGraph_dist_le_of_adj hℓ hst
          refine ⟨h1.1.trans ih.1, ?_⟩
          have htri := vertexDist_triangle Γ hℓ h1.1 ih.1
          simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [h1.2, ih.2]
      have hres := hwalk p
      exact ⟨hres.1, hres.2.trans (by rw [hp])⟩
    -- Helper: split a sum over `Fin (m + n)` into `Fin m` and `Fin n`.
    have hsplit_sum : ∀ f : Fin (m + n) → ℝ,
        ∑ idx : Fin (m + n), f idx =
          (∑ i : Fin m, f ⟨i.1, by omega⟩) + (∑ v : Fin n, f ⟨m + v.1, by omega⟩) := by
      intro f
      have h1 := Fintype.sum_equiv finSumFinEquiv (fun x => f (finSumFinEquiv x)) f (fun _ => rfl)
      rw [← h1, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        congr 1
    refine ⟨m + n, C_all, lam_all, ?_, ?_, ?_, ?_⟩
    · -- Nonnegativity of weights.
      intro idx
      dsimp only [lam_all]
      split_ifs
      · exact hlam0_nn _
      · exact le_rfl
      · exact zero_le_one
    · -- Weak `vertexDist Γ ℓ`-diameter `≤ Δ`.
      intro idx u hu v hv
      dsimp only [C_all] at hu hv
      split_ifs at hu hv with hlt
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        have hd0 := hC0_diam ⟨idx.1, hlt⟩ x hx y hy
        have hgd := hGint_dist hd0.1
        refine ⟨hgd.1, hgd.2.trans ?_⟩
        have hd_le : (Gint.dist x y : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hd0.2
        calc (Gint.dist x y : ℝ) * (2 * ρ₀)
            ≤ (R₀ : ℝ) * (2 * ρ₀) := mul_le_mul_of_nonneg_right hd_le (by positivity)
          _ = Δ := by dsimp only [ρ₀]; field_simp
      · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
        exact ⟨SimpleGraph.Reachable.refl _, by rw [vertexDist_self Γ hℓ _]; exact le_of_lt hΔ⟩
    · -- Covering of every `(Δ / (4 * R₀)) = (ρ₀ / 2)`-ball with weight `≥ 1`.
      intro v
      rw [Finset.sum_filter, hsplit_sum]
      by_cases hvL : v ∈ Lset
      · -- Light vertex `v = (e x).1`: covered by lifted clusters of `closedNhd Gint x`.
        let x : Fin Lset.card := e.symm ⟨v, hvL⟩
        have hv_eq : (e x).1 = v := by
          change (e (e.symm ⟨v, hvL⟩)).1 = v; rw [Equiv.apply_symm_apply]
        have hpart2_nn : 0 ≤ ∑ w : Fin n,
            if (∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / (4 * (20 * (r : ℝ) + 4)) →
                u ∈ C_all ⟨m + w.1, by omega⟩)
            then lam_all ⟨m + w.1, by omega⟩ else 0 :=
          Finset.sum_nonneg fun w _ => by
            split_ifs
            · dsimp only [lam_all]; split_ifs <;> linarith
            · exact le_rfl
        have hpart1_ge : (∑ i ∈ Finset.univ.filter (fun i : Fin m => closedNhd Gint x ⊆ C0 i),
              lam0 i) ≤
            ∑ i : Fin m,
              if (∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / (4 * (20 * (r : ℝ) + 4)) →
                  u ∈ C_all ⟨i.1, by omega⟩)
              then lam_all ⟨i.1, by omega⟩ else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun i _ => ?_
          have hlam_eq : lam_all ⟨i.1, by omega⟩ = lam0 i := by simp [lam_all, i.isLt]
          rw [hlam_eq]
          by_cases hsub : closedNhd Gint x ⊆ C0 i
          · rw [if_pos hsub, if_pos]
            intro u hru hdu
            rw [hdiv_eq] at hdu
            obtain ⟨huL, hor⟩ := ballIntGraph_mem_and_adj_of_dist_le hℓ hvL hru hdu
            have hy_mem : e.symm ⟨u, huL⟩ ∈ closedNhd Gint x := mem_closedNhd_iff.mpr hor
            have hC_eq : C_all ⟨i.1, by omega⟩ = (C0 i).image (fun z => (e z).1) := by
              simp [C_all, i.isLt]
            rw [hC_eq]
            exact Finset.mem_image.mpr ⟨e.symm ⟨u, huL⟩, hsub hy_mem, by
              rw [Equiv.apply_symm_apply]⟩
          · rw [if_neg hsub]
            split_ifs
            · exact hlam0_nn i
            · exact le_rfl
        linarith [hC0_cov x]
      · -- Heavy vertex `v ∉ Lset`: covered by its own singleton `{v}` with weight `1`.
        have hpart1_nn : 0 ≤ ∑ i : Fin m,
            if (∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / (4 * (20 * (r : ℝ) + 4)) →
                u ∈ C_all ⟨i.1, by omega⟩)
            then lam_all ⟨i.1, by omega⟩ else 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs
            · simp only [lam_all, i.isLt, ↓reduceDIte]; exact hlam0_nn i
            · exact le_rfl
        have hpart2_ge : 1 ≤ ∑ w : Fin n,
            if (∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / (4 * (20 * (r : ℝ) + 4)) →
                u ∈ C_all ⟨m + w.1, by omega⟩)
            then lam_all ⟨m + w.1, by omega⟩ else 0 := by
          have hv_term : (1 : ℝ) =
              if (∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / (4 * (20 * (r : ℝ) + 4)) →
                  u ∈ C_all ⟨m + v.1, by omega⟩)
              then lam_all ⟨m + v.1, by omega⟩ else 0 := by
            have hnotlt : ¬ (m + v.1 < m) := by omega
            have hCv : C_all ⟨m + v.1, by omega⟩ = {v} := by
              dsimp only [C_all]; rw [dif_neg hnotlt]; congr 1; exact Fin.ext (by simp)
            have hlamv : lam_all ⟨m + v.1, by omega⟩ = 1 := by
              dsimp only [lam_all]; rw [dif_neg hnotlt]
              have hv_fin : (⟨m + v.1 - m, by omega⟩ : Fin n) = v := Fin.ext (by simp)
              rw [hv_fin, if_neg hvL]
            rw [if_pos, hlamv]
            intro u hru hdu
            rw [hdiv_eq] at hdu
            rw [hCv]
            exact Finset.mem_singleton.mpr (hheavy_ball v hvL u hru hdu)
          rw [hv_term]
          exact Finset.single_le_sum
            (f := fun w : Fin n =>
              if (∀ u : Fin n, Γ.Reachable v u →
                  vertexDist Γ ℓ v u ≤ Δ / (4 * (20 * (r : ℝ) + 4)) →
                  u ∈ C_all ⟨m + w.1, by omega⟩)
              then lam_all ⟨m + w.1, by omega⟩ else 0)
            (fun w _ => by
              split_ifs
              · dsimp only [lam_all]; split_ifs <;> linarith
              · exact le_rfl)
            (Finset.mem_univ v)
        linarith
    · -- Fractional overlap `≤ 2 * τ` at every vertex `v : Fin n`.
      intro v
      rw [Finset.sum_filter, hsplit_sum]
      by_cases hvL : v ∈ Lset
      · let x : Fin Lset.card := e.symm ⟨v, hvL⟩
        have hpart2_zero : (∑ w : Fin n,
            if v ∈ C_all ⟨m + w.1, by omega⟩ then lam_all ⟨m + w.1, by omega⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_
          have hnotlt : ¬ (m + w.1 < m) := by omega
          have hCw : C_all ⟨m + w.1, by omega⟩ = {w} := by
            dsimp only [C_all]; rw [dif_neg hnotlt]; congr 1; exact Fin.ext (by simp)
          rw [hCw]
          split_ifs with hvw
          · have hweq : w = v := (Finset.mem_singleton.mp hvw).symm
            subst hweq
            dsimp only [lam_all]; rw [dif_neg hnotlt]
            have hv_fin : (⟨m + w.1 - m, by omega⟩ : Fin n) = w := Fin.ext (by simp)
            rw [hv_fin, if_pos hvL]
          · rfl
        have hpart1_eq : (∑ i : Fin m,
            if v ∈ C_all ⟨i.1, by omega⟩ then lam_all ⟨i.1, by omega⟩ else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => x ∈ C0 i), lam0 i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hCi : C_all ⟨i.1, by omega⟩ = (C0 i).image (fun z => (e z).1) := by
            simp [C_all, i.isLt]
          have hlami : lam_all ⟨i.1, by omega⟩ = lam0 i := by simp [lam_all, i.isLt]
          have hiff : v ∈ (C0 i).image (fun z => (e z).1) ↔ x ∈ C0 i := by
            constructor
            · intro h
              obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp h
              have hzx : z = x := by
                apply e.injective; apply Subtype.ext
                change (e z).1 = (e (e.symm ⟨v, hvL⟩)).1
                rw [Equiv.apply_symm_apply, hzv]
              rwa [← hzx]
            · intro hx
              exact Finset.mem_image.mpr ⟨x, hx, by
                change (e (e.symm ⟨v, hvL⟩)).1 = v; rw [Equiv.apply_symm_apply]⟩
          rw [hCi, hlami, if_congr hiff rfl rfl]
        rw [hpart1_eq, hpart2_zero, add_zero]
        exact hC0_ov x
      · have hpart1_zero : (∑ i : Fin m,
            if v ∈ C_all ⟨i.1, by omega⟩ then lam_all ⟨i.1, by omega⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hCi : C_all ⟨i.1, by omega⟩ = (C0 i).image (fun z => (e z).1) := by
            simp [C_all, i.isLt]
          rw [hCi, if_neg]
          intro hv_in
          obtain ⟨z, _, hzv⟩ := Finset.mem_image.mp hv_in
          exact hvL (hzv ▸ (e z).2)
        have hpart2_eq : (∑ w : Fin n,
            if v ∈ C_all ⟨m + w.1, by omega⟩ then lam_all ⟨m + w.1, by omega⟩ else 0) = 1 := by
          rw [Finset.sum_eq_single v]
          · have hnotlt : ¬ (m + v.1 < m) := by omega
            have hCv : C_all ⟨m + v.1, by omega⟩ = {v} := by
              dsimp only [C_all]; rw [dif_neg hnotlt]; congr 1; exact Fin.ext (by simp)
            have hlamv : lam_all ⟨m + v.1, by omega⟩ = 1 := by
              dsimp only [lam_all]; rw [dif_neg hnotlt]
              have hv_fin : (⟨m + v.1 - m, by omega⟩ : Fin n) = v := Fin.ext (by simp)
              rw [hv_fin, if_neg hvL]
            rw [hCv, if_pos (Finset.mem_singleton_self v), hlamv]
          · intro w _ hwv
            have hnotlt : ¬ (m + w.1 < m) := by omega
            have hCw : C_all ⟨m + w.1, by omega⟩ = {w} := by
              dsimp only [C_all]; rw [dif_neg hnotlt]; congr 1; exact Fin.ext (by simp)
            rw [hCw, if_neg (by simp [Ne.symm hwv])]
          · intro hv_not; exact absurd (Finset.mem_univ v) hv_not
        rw [hpart1_zero, hpart2_eq, zero_add]
        linarith

/-- **Unconditional `O(log h + log log n)` Weak-Diameter Separating Decomposition**
for `K_h^{(1)}`-induced-minor-free graphs (`2 ≤ h`). -/
theorem kSubdivInducedMinorFree_separatingDecomp_logLog {h n : ℕ} (hh : 2 ≤ h)
    {Γ : SimpleGraph (Fin n)} (hfree : IsKSubdivInducedMinorFree h Γ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {Δ : ℝ} (hΔ : 0 < Δ) :
    HasWeakDiamSeparatingDecomp Γ ℓ Δ
      (250000 * (Real.log (max (h : ℝ) 2) + Real.log (Real.log (max (n : ℝ) 2) + 2) + 1)) := by
  let H_r : ℝ := max (h : ℝ) 2
  let N_r : ℝ := max (n : ℝ) 2
  have hH_ge2 : (2 : ℝ) ≤ H_r := le_max_right _ _
  have hN_ge2 : (2 : ℝ) ≤ N_r := le_max_right _ _
  have hlogH_nn : 0 ≤ Real.log H_r := Real.log_nonneg (by linarith)
  have hlogN_nn : 0 ≤ Real.log N_r := Real.log_nonneg (by linarith)
  have hloglogN_nn : 0 ≤ Real.log (Real.log N_r + 2) := Real.log_nonneg (by linarith)
  let A : ℝ := 42 + 2 * Real.log H_r + Real.log (Real.log N_r + 2)
  have hA_ge42 : (42 : ℝ) ≤ A := by dsimp only [A]; linarith
  let r : ℕ := Nat.ceil A
  have hr_ge : A ≤ (r : ℝ) := Nat.le_ceil A
  have hr_le : (r : ℝ) ≤ A + 1 := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
    linarith
  have hr_ge42 : 42 ≤ r := by
    have : (42 : ℝ) ≤ (r : ℝ) := hA_ge42.trans hr_ge
    exact_mod_cast this
  have hr2 : 2 ≤ r := by omega
  -- Verify the exponential threshold `hcond` for `τ = 4`.
  have hcond : 8 * ((3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2) *
      (2 * Real.log (4 * max (n : ℝ) 1) + 2) ≤ (4 : ℝ) ^ (r - 1) := by
    have hlog_4n : 2 * Real.log (4 * max (n : ℝ) 1) + 2 ≤ 3 * (Real.log N_r + 2) := by
      have hmax_le : max (n : ℝ) 1 ≤ N_r := max_le_max_left _ (by norm_num)
      have h1 : Real.log (4 * max (n : ℝ) 1) ≤ Real.log (4 * N_r) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log (4 * N_r) = Real.log 4 + Real.log N_r :=
        Real.log_mul (by norm_num) (by linarith)
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hh_le : (h : ℝ) ≤ H_r := le_max_left _ _
    have h10_12 : (10 : ℝ) ^ 12 ≤ Real.exp 36 := by
      have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h10_le : (10 : ℝ) ≤ Real.exp 3 := by
        calc (10 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      calc (10 : ℝ) ^ 12 ≤ (Real.exp 3) ^ 12 := pow_le_pow_left₀ (by norm_num) h10_le 12
        _ = Real.exp 36 := by rw [← Real.exp_nat_mul]; norm_num
    have hr2_le : (r : ℝ) ^ 2 ≤ Real.exp (4 + (r : ℝ) / 3) := by
      have hr6 : (r : ℝ) / 6 ≤ Real.exp ((r : ℝ) / 6) := by
        linarith [Real.add_one_le_exp ((r : ℝ) / 6)]
      have h36 : (36 : ℝ) ≤ Real.exp 4 := by
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (36 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hsq : ((r : ℝ) / 6) ^ 2 ≤ Real.exp ((r : ℝ) / 3) := by
        calc ((r : ℝ) / 6) ^ 2 ≤ (Real.exp ((r : ℝ) / 6)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hr6 2
          _ = Real.exp ((r : ℝ) / 3) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
      calc (r : ℝ) ^ 2 = 36 * ((r : ℝ) / 6) ^ 2 := by ring
        _ ≤ Real.exp 4 * Real.exp ((r : ℝ) / 3) :=
            mul_le_mul h36 hsq (by positivity) (by positivity)
        _ = Real.exp (4 + (r : ℝ) / 3) := (Real.exp_add _ _).symm
    have hH2_eq : H_r ^ 2 = Real.exp (2 * Real.log H_r) := by
      rw [mul_comm 2, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_two]
    have hN_eq : Real.log N_r + 2 = Real.exp (Real.log (Real.log N_r + 2)) :=
      (Real.exp_log (by linarith)).symm
    have hlhs_le : 8 * ((3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2) *
        (2 * Real.log (4 * max (n : ℝ) 1) + 2) ≤
        Real.exp (40 + (r : ℝ) / 3 + 2 * Real.log H_r + Real.log (Real.log N_r + 2)) := by
      have hstep1 : 8 * ((3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2) *
          (2 * Real.log (4 * max (n : ℝ) 1) + 2) ≤
          (10 : ℝ) ^ 12 * (r : ℝ) ^ 2 * H_r ^ 2 * (Real.log N_r + 2) := by
        have hh2 : (h : ℝ) ^ 2 ≤ H_r ^ 2 := pow_le_pow_left₀ (by positivity) hh_le 2
        have hcoeff : 8 * ((3 : ℝ) * 10 ^ 10) * 3 ≤ (10 : ℝ) ^ 12 := by norm_num
        have hmul1 : 8 * ((3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2) *
            (2 * Real.log (4 * max (n : ℝ) 1) + 2) ≤
            8 * ((3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2) * (3 * (Real.log N_r + 2)) :=
          mul_le_mul_of_nonneg_left hlog_4n (by positivity)
        have hmul2 : (8 * ((3 : ℝ) * 10 ^ 10) * 3) *
            ((r : ℝ) ^ 2 * (h : ℝ) ^ 2 * (Real.log N_r + 2)) ≤
            (10 : ℝ) ^ 12 * ((r : ℝ) ^ 2 * H_r ^ 2 * (Real.log N_r + 2)) := by
          refine mul_le_mul hcoeff ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2 (by positivity))
            (by linarith)
        linarith
      calc 8 * ((3 : ℝ) * 10 ^ 10 * (r : ℝ) ^ 2 * (h : ℝ) ^ 2) *
              (2 * Real.log (4 * max (n : ℝ) 1) + 2)
          ≤ (10 : ℝ) ^ 12 * (r : ℝ) ^ 2 * H_r ^ 2 * (Real.log N_r + 2) := hstep1
        _ ≤ Real.exp 36 * Real.exp (4 + (r : ℝ) / 3) * Real.exp (2 * Real.log H_r) *
              Real.exp (Real.log (Real.log N_r + 2)) := by
            rw [← hH2_eq, ← hN_eq]
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul h10_12 hr2_le (by positivity) (by positivity))
                (by positivity))
              (by linarith)
        _ = Real.exp (40 + (r : ℝ) / 3 + 2 * Real.log H_r + Real.log (Real.log N_r + 2)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_le : 40 + (r : ℝ) / 3 + 2 * Real.log H_r + Real.log (Real.log N_r + 2) ≤
        ((r - 1 : ℕ) : ℝ) * Real.log 4 := by
      have hrcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      rw [hrcast]
      have hlog4 : (4 : ℝ) / 3 ≤ Real.log 4 := by
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_gt_d9]
      have hrm1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
        have : (42 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge42
        linarith
      have h1 : ((r : ℝ) - 1) * (4 / 3) ≤ ((r : ℝ) - 1) * Real.log 4 :=
        mul_le_mul_of_nonneg_left hlog4 hrm1_nn
      dsimp only [A] at hr_ge
      linarith
    have h4pow : Real.exp (((r - 1 : ℕ) : ℝ) * Real.log 4) = (4 : ℝ) ^ (r - 1) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    exact hlhs_le.trans ((Real.exp_le_exp.mpr hexp_le).trans_eq h4pow)
  have hcov := weighted_fracSparseCover_of_kSubdivFree hh hfree hℓ hΔ hr2
    (by norm_num : (2 : ℝ) ≤ 4) hcond
  have hsep := fracSparseCover_to_separatingDecomp hℓ hΔ
    (by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith : (1 : ℝ) ≤ 4 * (20 * (r : ℝ) + 4))
    (by norm_num : (1 : ℝ) ≤ 2 * 4)
    hcov
  refine hsep.mono hℓ hΔ ?_
  have hlog32 : Real.log (4 * (2 * (4 : ℝ))) ≤ 4 := by
    have h32 : 4 * (2 * (4 : ℝ)) = (2 : ℝ) ^ 5 := by norm_num
    rw [h32, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have hρ_le : 4 * (20 * (r : ℝ) + 4) ≤
      3456 + 160 * Real.log H_r + 80 * Real.log (Real.log N_r + 2) := by
    dsimp only [A] at hr_le
    linarith
  have hρ_nn : 0 ≤ 4 * (20 * (r : ℝ) + 4) := by positivity
  calc 16 * (4 * (20 * (r : ℝ) + 4)) * Real.log (4 * (2 * 4))
      ≤ 16 * (4 * (20 * (r : ℝ) + 4)) * 4 :=
        mul_le_mul_of_nonneg_left hlog32 (by positivity)
    _ ≤ 64 * (3456 + 160 * Real.log H_r + 80 * Real.log (Real.log N_r + 2)) := by linarith
    _ ≤ 250000 * (Real.log H_r + Real.log (Real.log N_r + 2) + 1) := by linarith

/-- **Unconditional `O(log h + log log n)` Weak-Diameter Separating Decomposition**
for EVERY finite `H`-induced-minor-free graph `Γ` (no restriction on `h`, `n`, `H`, or `Γ`). -/
theorem inducedMinorFree_separatingDecomp_logLog {h n : ℕ}
    {H : SimpleGraph (Fin h)} {Γ : SimpleGraph (Fin n)}
    (hfree : IsInducedMinorFree H Γ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {Δ : ℝ} (hΔ : 0 < Δ) :
    HasWeakDiamSeparatingDecomp Γ ℓ Δ
      (250000 * (Real.log (max (h : ℝ) 2) + Real.log (Real.log (max (n : ℝ) 2) + 2) + 1)) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨1, 1, fun _ => 1, fun _ v => Fin.elim0 v,
      fun _ => zero_le_one, by simp, fun _ u => Fin.elim0 u, fun u => Fin.elim0 u⟩
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hh : 2 ≤ h := two_le_of_isInducedMinorFree hn hfree
  exact kSubdivInducedMinorFree_separatingDecomp_logLog hh
    (isInducedMinorFree_to_kSubdiv hfree) hℓ hΔ

end WeightedAndFinal

end Formalgo.Algorithms.DirectedSpectralCuts.Math

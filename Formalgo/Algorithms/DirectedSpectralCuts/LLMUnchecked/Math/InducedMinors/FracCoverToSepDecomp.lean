import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.PaddedTaRounding
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Compactness.Compact

set_option linter.all false

/-!
# Fractional Point-Sparse Covers, Exact MIN-CCL LP Duality, and Separating Decompositions

Self-contained, zero-axiom formalization of the two pure-metric / LP-duality pillars behind the
unconditional `O(log h + log log n)` weak-diameter separating decomposition theorem for
`H`-induced-minor-free graphs:

1. **Exact MIN-CCL LP Duality & Two-to-One Measure Reduction (`farkas_unweighted_fracSparseCover`,
   `two_to_one_measure_reduction`)**:
   On any unweighted graph `G` on `Fin n` (`n ≥ 1`), `R₀ ≥ 5`, and `τ_f > 0`, either `G` admits an
   unweighted fractional weak `(R₀, τ_f)`-point-sparse cover of all closed `1`-balls `N_G[v]`, or
   there exist a nonempty `W ⊆ Fin n` and a probability distribution `π` supported on `W` such that
   every `S ⊆ W` with `0 < ∑ v ∈ S, π v` and ambient weak `G`-diameter `≤ R₀ - 4` satisfies
   `τ_f * ∑ v ∈ S, π v < ∑ v ∈ closedBall2 (G[W]) S, π v`.
2. **Fractional Point-Sparse Cover ⇒ Weak-Diameter Separating Decomposition
   (`fracSparseCover_to_separatingDecomp`)**:
   Any weighted fractional weak `(ρ, τ_f)`-point-sparse cover of `(Fin n, vertexDist Γ ℓ)` at scale
   `Δ > 0` (`1 ≤ ρ`, `1 ≤ τ_f`) yields a finite weak-diameter `β`-separating decomposition
   `HasWeakDiamSeparatingDecomp Γ ℓ Δ (16 * ρ * Real.log (4 * τ_f))` via a finite `T`-round
   weighted discrete truncated-geometric ball-carving distribution (zero `MeasureTheory`).
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Section 1: Definitions of Fractional Point-Sparse Covers -/

section Definitions

open Classical in
/-- Weighted fractional weak `(ρ, τ_f)`-point-sparse cover of `(Fin n, vertexDist Γ ℓ)` at scale
`Δ > 0`: a finite family of clusters `C : Fin m → Finset (Fin n)` with nonnegative weights
`lam : Fin m → ℝ` such that every cluster has weak diameter `≤ Δ`, every `(Δ / ρ)`-ball is covered
with total weight `≥ 1`, and every vertex has total fractional overlap `≤ τ_f`. -/
def HasFracSparseCover {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (Δ ρ τ_f : ℝ) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Finset (Fin n)) (lam : Fin m → ℝ),
    (∀ i : Fin m, 0 ≤ lam i) ∧
    (∀ i : Fin m, ∀ u ∈ C i, ∀ v ∈ C i, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ) ∧
    (∀ v : Fin n, 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
      ∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / ρ → u ∈ C i), lam i) ∧
    (∀ v : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin m => v ∈ C i), lam i) ≤ τ_f)

/-- Closed `1`-neighborhood of a vertex `v` in an unweighted graph `G`. -/
def closedNhd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun u => u = v ∨ G.Adj v u

/-- Closed `1`-neighborhood of a vertex subset `S` in an unweighted graph `G`. -/
def closedNhdSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ s ∈ S, u = s ∨ G.Adj s u

/-- Closed `r`-ball in an unweighted graph `G` (using `G.Reachable` and `G.dist`). -/
noncomputable def graphBall {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => G.Reachable v u ∧ G.dist v u ≤ r

/-- Unweighted weak diameter `≤ R` of a subset `C ⊆ Fin n` in `G`. -/
def HasWeakGraphDiam {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (R : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, G.Reachable u v ∧ G.dist u v ≤ R

/-- Unweighted fractional weak `(R₀, τ_f)`-point-sparse cover of all closed `1`-balls in `G`. -/
def HasUnweightedFracSparseCover {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R₀ : ℕ) (τ_f : ℝ) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Finset (Fin n)) (lam : Fin m → ℝ),
    (∀ i : Fin m, 0 ≤ lam i) ∧
    (∀ i : Fin m, HasWeakGraphDiam G (C i) R₀) ∧
    (∀ v : Fin n, 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m =>
      closedNhd G v ⊆ C i), lam i) ∧
    (∀ v : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin m => v ∈ C i), lam i) ≤ τ_f)

lemma mem_closedNhd_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {v u : Fin n} :
    u ∈ closedNhd G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNhd]

lemma self_mem_closedNhd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    v ∈ closedNhd G v :=
  mem_closedNhd_iff.mpr (Or.inl rfl)

lemma mem_closedNhdSet_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} {u : Fin n} :
    u ∈ closedNhdSet G S ↔ ∃ s ∈ S, u = s ∨ G.Adj s u := by
  simp [closedNhdSet]

lemma subset_closedNhdSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : S ⊆ closedNhdSet G S := fun u hu =>
  mem_closedNhdSet_iff.mpr ⟨u, hu, Or.inl rfl⟩

lemma closedNhd_weakDiam_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    HasWeakGraphDiam G (closedNhd G v) 2 := by
  intro a ha b hb
  rcases mem_closedNhd_iff.mp ha with rfl | hva <;>
  rcases mem_closedNhd_iff.mp hb with rfl | hvb
  · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
  · exact ⟨hvb.reachable, (SimpleGraph.dist_le (SimpleGraph.Walk.cons hvb .nil)).trans (by simp)⟩
  · exact ⟨hva.symm.reachable,
      (SimpleGraph.dist_le (SimpleGraph.Walk.cons hva.symm .nil)).trans (by simp)⟩
  · exact ⟨hva.symm.reachable.trans hvb.reachable,
      (SimpleGraph.dist_le (SimpleGraph.Walk.cons hva.symm (SimpleGraph.Walk.cons hvb .nil))).trans
        (by simp)⟩

lemma dist_le_one_of_eq_or_adj {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (h : a = b ∨ G.Adj a b) : G.Reachable a b ∧ G.dist a b ≤ 1 := by
  rcases h with rfl | hab
  · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
  · exact ⟨hab.reachable, (SimpleGraph.dist_le (SimpleGraph.Walk.cons hab .nil)).trans (by simp)⟩

lemma graph_dist_triangle {n : ℕ} {G : SimpleGraph (Fin n)} {u v w : Fin n}
    (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hvw.exists_walk_length_eq_dist
  have hle := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at hle
  exact hle

end Definitions

/-! ## Section 2: Exact MIN-CCL LP Duality (Compact Simplex + Closed Cone Hahn–Banach) -/

section MinCclDuality

set_option maxHeartbeats 400000 in
-- Hahn-Banach separation over `Fin n → ℝ` with finite-dimensional compact simplex elaboration.
/-- Exact LP dual of `HasUnweightedFracSparseCover`: for `n ≥ 1`, `2 ≤ R₀`, `0 < τ_f`, either `G`
admits an unweighted fractional weak `(R₀, τ_f)`-point-sparse cover, or there exist probability
measures `μ, ν` on `Fin n` such that every nonempty `C ⊆ Fin n` of weak `G`-diameter `≤ R₀`
satisfies `τ_f * μ(C°) < ν(C)`. -/
theorem farkas_unweighted_fracSparseCover {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {R₀ : ℕ} (hR₀ : 2 ≤ R₀) {τ_f : ℝ} (hτ : 0 < τ_f) :
    HasUnweightedFracSparseCover G R₀ τ_f ∨
      ∃ (μ ν : Fin n → ℝ),
        (∀ v, 0 ≤ μ v) ∧ (∑ v : Fin n, μ v = 1) ∧
        (∀ v, 0 ≤ ν v) ∧ (∑ v : Fin n, ν v = 1) ∧
        (∀ C : Finset (Fin n), C.Nonempty → HasWeakGraphDiam G C R₀ →
          τ_f * (∑ v ∈ Finset.univ.filter (fun v : Fin n => closedNhd G v ⊆ C), μ v) <
            ∑ v ∈ C, ν v) := by
  classical
  by_cases hcov : HasUnweightedFracSparseCover G R₀ τ_f
  · exact Or.inl hcov
  right
  -- Finite family `F` of all nonempty clusters `C` of weak `G`-diameter `≤ R₀`.
  let F : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun C : Finset (Fin n) => C.Nonempty ∧ HasWeakGraphDiam G C R₀
  have hF_ne : F.Nonempty := by
    let v0 : Fin n := ⟨0, by omega⟩
    refine ⟨closedNhd G v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨v0, self_mem_closedNhd G v0⟩, ?_⟩⟩
    intro a ha b hb
    have h := closedNhd_weakDiam_two G v0 a ha b hb
    exact ⟨h.1, h.2.trans hR₀⟩
  let m := F.card
  let eF : Fin m ≃ { C : Finset (Fin n) // C ∈ F } := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe])).symm
  let Cl : Fin m → Finset (Fin n) := fun i => (eF i).1
  have hCl_ne : ∀ i : Fin m, (Cl i).Nonempty := fun i =>
    (Finset.mem_filter.mp (eF i).2).2.1
  have hCl_diam : ∀ i : Fin m, HasWeakGraphDiam G (Cl i) R₀ := fun i =>
    (Finset.mem_filter.mp (eF i).2).2.2
  -- Ambient real vector space `E = (Fin n → ℝ) × (Fin n → ℝ)`.
  let evalMap : (Fin m → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) := fun lam =>
    (fun v => ∑ i : Fin m, if closedNhd G v ⊆ Cl i then lam i else 0,
     fun v => ∑ i : Fin m, if v ∈ Cl i then lam i else 0)
  let Δm : Set (Fin m → ℝ) := { lam | (∀ i, 0 ≤ lam i) ∧ (∑ i : Fin m, lam i = 1) }
  have hΔm_comp : IsCompact Δm := by
    have hsub : Δm ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
      intro lam hlam i _
      refine ⟨hlam.1 i, ?_⟩
      have hle := Finset.single_le_sum (fun j _ => hlam.1 j) (Finset.mem_univ i)
      linarith [hlam.2]
    have hclosed : IsClosed Δm := by
      have h1 : IsClosed { lam : Fin m → ℝ | ∀ i : Fin m, 0 ≤ lam i } := by
        rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { lam : Fin m → ℝ | ∑ i : Fin m, lam i = 1 } :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hΔm_conv : Convex ℝ Δm := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => by
        dsimp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2, mul_one, hab]
  have heval_cont : Continuous evalMap := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun v => continuous_finsetSum _ fun i _ => ?_
      by_cases h : closedNhd G v ⊆ Cl i
      · simp only [if_pos h]; exact continuous_apply i
      · simp only [if_neg h]; exact continuous_const
    · refine continuous_pi fun v => continuous_finsetSum _ fun i _ => ?_
      by_cases h : v ∈ Cl i
      · simp only [if_pos h]; exact continuous_apply i
      · simp only [if_neg h]; exact continuous_const
  let K1 : Set ((Fin n → ℝ) × (Fin n → ℝ)) := evalMap '' Δm
  have hK1_comp : IsCompact K1 := hΔm_comp.image heval_cont
  have hK1_conv : Convex ℝ K1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hΔm_conv hx hy ha hb hab, ?_⟩
    ext v
    · simp only [evalMap, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · simp only [evalMap, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
  let K2 : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    { p | (∀ v : Fin n, 0 ≤ p.1 v) ∧ (∀ v w : Fin n, p.2 w ≤ τ_f * p.1 v) }
  have hK2_closed : IsClosed K2 := by
    have h1 : IsClosed { p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ v : Fin n, 0 ≤ p.1 v } := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun v =>
        isClosed_le continuous_const ((continuous_apply v).comp continuous_fst)
    have h2 : IsClosed { p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ v w : Fin n, p.2 w ≤ τ_f * p.1 v } := by
      rw [Set.setOf_forall]
      refine isClosed_iInter fun v => ?_
      rw [Set.setOf_forall]
      exact isClosed_iInter fun w =>
        isClosed_le ((continuous_apply w).comp continuous_snd)
          (continuous_const.mul ((continuous_apply v).comp continuous_fst))
    exact h1.inter h2
  have hK2_conv : Convex ℝ K2 := by
    intro p hp q hq a b ha hb _
    refine ⟨fun v => by
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hp.1 v)) (mul_nonneg hb (hq.1 v)),
      fun v w => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    nlinarith [hp.2 v w, hq.2 v w]
  -- `K1` and `K2` are disjoint because no fractional cover exists.
  have hdisj : Disjoint K1 K2 := by
    rw [Set.disjoint_left]
    rintro p ⟨lam, hlam, rfl⟩ hp2
    have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨v0, _, hv0_min⟩ := Finset.univ.exists_min_image (evalMap lam).1 hne_n
    let t : ℝ := (evalMap lam).1 v0
    have ht_nn : 0 ≤ t := hp2.1 v0
    have ht_pos : 0 < t := by
      rcases lt_or_eq_of_le ht_nn with hlt | heq
      · exact hlt
      · exfalso
        have hy_le0 : ∀ w : Fin n, (evalMap lam).2 w ≤ 0 := fun w => by
          have h1 := hp2.2 v0 w
          have h2 : (evalMap lam).1 v0 = 0 := heq.symm
          rw [h2, mul_zero] at h1
          exact h1
        have hy_nn : ∀ w : Fin n, 0 ≤ (evalMap lam).2 w := fun w => by
          dsimp only [evalMap]
          refine Finset.sum_nonneg fun i _ => ?_
          split_ifs
          · exact hlam.1 i
          · exact le_rfl
        have hsum_y : ∑ w : Fin n, (evalMap lam).2 w = 0 :=
          le_antisymm (Finset.sum_nonpos fun w _ => hy_le0 w)
            (Finset.sum_nonneg fun w _ => hy_nn w)
        have hswap : ∑ w : Fin n, (evalMap lam).2 w =
            ∑ i : Fin m, ((Cl i).card : ℝ) * lam i := by
          dsimp only [evalMap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun w : Fin n => w ∈ Cl i) = Cl i := by
            ext w; simp
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        have hge : 1 ≤ ∑ i : Fin m, ((Cl i).card : ℝ) * lam i := by
          rw [← hlam.2]
          refine Finset.sum_le_sum fun i _ => ?_
          have hcard1 : (1 : ℝ) ≤ ((Cl i).card : ℝ) := by
            exact_mod_cast Finset.Nonempty.card_pos (hCl_ne i)
          nlinarith [hlam.1 i]
        linarith
    apply hcov
    refine ⟨m, Cl, fun i => lam i / t, fun i => div_nonneg (hlam.1 i) (le_of_lt ht_pos),
      hCl_diam, ?_, ?_⟩
    · intro v
      rw [← Finset.sum_div, Finset.sum_filter]
      have hge_t : t ≤ (evalMap lam).1 v := hv0_min v (Finset.mem_univ v)
      exact (one_le_div ht_pos).mpr hge_t
    · intro v
      rw [← Finset.sum_div, Finset.sum_filter]
      exact (div_le_iff₀ ht_pos).mpr (hp2.2 v0 v)
  -- Hahn–Banach separation between compact convex `K1` and closed convex cone `K2`.
  obtain ⟨φ, a, b, hφ1, hab, hφ2⟩ :=
    geometric_hahn_banach_compact_closed hK1_conv hK1_comp hK2_conv hK2_closed hdisj
  let e1 : Fin n → (Fin n → ℝ) × (Fin n → ℝ) := fun v => (fun x => if x = v then 1 else 0, 0)
  let e2 : Fin n → (Fin n → ℝ) × (Fin n → ℝ) := fun v => (0, fun x => if x = v then 1 else 0)
  let u : Fin n → ℝ := fun v => φ (e1 v)
  let w : Fin n → ℝ := fun v => -φ (e2 v)
  have hφ_eq : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      φ p = (∑ v : Fin n, u v * p.1 v) - (∑ v : Fin n, w v * p.2 v) := by
    intro p
    have hp_decomp : p = (∑ v : Fin n, p.1 v • e1 v) + (∑ v : Fin n, p.2 v • e2 v) := by
      ext x
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, e1, e2, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero]
        rw [Finset.sum_eq_single x]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, e1, e2, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          zero_add]
        rw [Finset.sum_eq_single x]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hp_decomp]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, u, w, neg_mul, Finset.sum_neg_distrib,
      sub_neg_eq_add]
    congr 1 <;> refine Finset.sum_congr rfl fun v _ => by ring
  have hzero_K2 : (0 : (Fin n → ℝ) × (Fin n → ℝ)) ∈ K2 := ⟨fun _ => le_rfl, fun _ _ => by simp⟩
  have hb_neg : b < 0 := by
    have := hφ2 0 hzero_K2; rwa [map_zero] at this
  have ha_neg : a < 0 := lt_trans hab hb_neg
  have hK2_nn : ∀ q ∈ K2, 0 ≤ φ q := by
    intro q hq
    by_contra hneg; push Not at hneg
    let c : ℝ := (|b| + 1) / (-φ q)
    have hc_pos : 0 < c := div_pos (by positivity) (by linarith)
    have hcq_K2 : c • q ∈ K2 := ⟨fun v => by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (le_of_lt hc_pos) (hq.1 v),
      fun v w => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        nlinarith [hq.2 v w]⟩
    have hlt := hφ2 (c • q) hcq_K2
    rw [map_smul, smul_eq_mul] at hlt
    have heq : c * φ q = -(|b| + 1) := by
      dsimp only [c]; field_simp [show φ q ≠ 0 by linarith]
    rw [heq] at hlt
    linarith [neg_abs_le b]
  have hu_nn : ∀ v : Fin n, 0 ≤ u v := by
    intro v
    have he1_K2 : e1 v ∈ K2 := by
      refine ⟨fun x => by dsimp [e1]; split_ifs <;> norm_num, fun x y => ?_⟩
      dsimp only [e1]
      split_ifs
      · exact mul_nonneg (le_of_lt hτ) zero_le_one
      · exact mul_nonneg (le_of_lt hτ) le_rfl
    exact hK2_nn (e1 v) he1_K2
  have hw_nn : ∀ v : Fin n, 0 ≤ w v := by
    intro v
    have hne2_K2 : (-e2 v) ∈ K2 := by
      refine ⟨fun x => by simp [e2], fun x y => ?_⟩
      simp only [Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, e2, Pi.zero_apply, neg_zero, mul_zero]
      split_ifs <;> norm_num
    have h := hK2_nn (-e2 v) hne2_K2
    rw [map_neg] at h
    exact h
  have hsum_ge : τ_f * (∑ v : Fin n, w v) ≤ ∑ v : Fin n, u v := by
    let q0 : (Fin n → ℝ) × (Fin n → ℝ) := (fun _ => 1, fun _ => τ_f)
    have hq0_K2 : q0 ∈ K2 := ⟨fun _ => zero_le_one, fun _ _ => by simp [q0]⟩
    have h := hK2_nn q0 hq0_K2
    rw [hφ_eq q0] at h
    simp only [q0, mul_one, ← Finset.sum_mul] at h
    linarith
  have hC_strict : ∀ C : Finset (Fin n), C.Nonempty → HasWeakGraphDiam G C R₀ →
      (∑ v ∈ Finset.univ.filter (fun v : Fin n => closedNhd G v ⊆ C), u v) <
        ∑ v ∈ C, w v := by
    intro C hCne hCdiam
    have hCF : C ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCne, hCdiam⟩
    let i0 : Fin m := eF.symm ⟨C, hCF⟩
    have hCli0 : Cl i0 = C := by
      dsimp only [Cl, i0]; simp
    let lam0 : Fin m → ℝ := fun i => if i = i0 then 1 else 0
    have hlam0_Δ : lam0 ∈ Δm := by
      refine ⟨fun i => by dsimp [lam0]; split_ifs <;> norm_num, ?_⟩
      simp [lam0]
    have hlt := hφ1 (evalMap lam0) ⟨lam0, hlam0_Δ, rfl⟩
    rw [hφ_eq (evalMap lam0)] at hlt
    have h1 : ∑ v : Fin n, u v * (evalMap lam0).1 v =
        ∑ v ∈ Finset.univ.filter (fun v : Fin n => closedNhd G v ⊆ C), u v := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [evalMap, lam0]
      rw [Finset.sum_eq_single i0]
      · rw [hCli0]; split_ifs <;> simp_all
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ v : Fin n, w v * (evalMap lam0).2 v = ∑ v ∈ C, w v := by
      have hfilt : Finset.univ.filter (fun v : Fin n => v ∈ C) = C := by ext v; simp
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [evalMap, lam0]
      rw [Finset.sum_eq_single i0]
      · rw [hCli0]; split_ifs <;> simp_all
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  have hSw_pos : 0 < ∑ v : Fin n, w v := by
    let v0 : Fin n := ⟨0, by omega⟩
    have hdiam : HasWeakGraphDiam G (closedNhd G v0) R₀ := fun a ha b hb =>
      let h := closedNhd_weakDiam_two G v0 a ha b hb; ⟨h.1, h.2.trans hR₀⟩
    have hlt := hC_strict (closedNhd G v0) ⟨v0, self_mem_closedNhd G v0⟩ hdiam
    have hnn : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n => closedNhd G v ⊆ closedNhd G v0),
        u v := Finset.sum_nonneg fun v _ => hu_nn v
    have hle : ∑ v ∈ closedNhd G v0, w v ≤ ∑ v : Fin n, w v :=
      Finset.sum_le_univ_sum_of_nonneg hw_nn
    linarith
  have hSu_pos : 0 < ∑ v : Fin n, u v := lt_of_lt_of_le (mul_pos hτ hSw_pos) hsum_ge
  let Su : ℝ := ∑ v : Fin n, u v
  let Sw : ℝ := ∑ v : Fin n, w v
  refine ⟨fun v => u v / Su, fun v => w v / Sw,
    fun v => div_nonneg (hu_nn v) (le_of_lt hSu_pos),
    by rw [← Finset.sum_div, div_self (ne_of_gt hSu_pos)],
    fun v => div_nonneg (hw_nn v) (le_of_lt hSw_pos),
    by rw [← Finset.sum_div, div_self (ne_of_gt hSw_pos)], ?_⟩
  intro C hCne hCdiam
  rw [← Finset.sum_div, ← Finset.sum_div]
  have hlt := hC_strict C hCne hCdiam
  have h1 : τ_f * ((∑ v ∈ Finset.univ.filter (fun v : Fin n => closedNhd G v ⊆ C), u v) / Su) <
      τ_f * ((∑ v ∈ C, w v) / Su) :=
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlt hSu_pos) hτ
  have h2 : τ_f * ((∑ v ∈ C, w v) / Su) ≤ (∑ v ∈ C, w v) / Sw := by
    have hC_nn : 0 ≤ ∑ v ∈ C, w v := Finset.sum_nonneg fun v _ => hw_nn v
    rw [mul_div_assoc', div_le_div_iff₀ hSu_pos hSw_pos]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hC_nn
    linarith
  exact lt_of_lt_of_le h1 h2

/-- Closed `2`-neighborhood of `S ⊆ W` inside the induced subgraph `G[W]`. -/
def closedNhd2In {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun u =>
    u ∈ W ∧ ∃ x ∈ W, (u = x ∨ G.Adj x u) ∧ ∃ s ∈ S, x = s ∨ G.Adj s x

/-- **Lemma 2.2 (Exact two-to-one measure reduction — zero ratio loss)**:
if `μ, ν` are probability measures on `Fin n` satisfying `τ_f * μ(C°) < ν(C)` for all nonempty
`C` of weak `G`-diameter `≤ R₀` (`R₀ ≥ 4`), then there exist a nonempty `W ⊆ Fin n` and a
probability measure `π` supported on `W` (`∑ v ∈ W, π v = 1`) such that every `S ⊆ W` with
`0 < ∑ v ∈ S, π v` and `HasWeakGraphDiam G S (R₀ - 4)` satisfies
`τ_f * ∑ v ∈ S, π v < ∑ v ∈ closedNhd2In G W S, π v`. -/
theorem two_to_one_measure_reduction {n : ℕ} (_hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {R₀ : ℕ} (hR₀ : 4 ≤ R₀) {τ_f : ℝ} (hτ : 0 < τ_f)
    {μ ν : Fin n → ℝ}
    (hμ_nn : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : Fin n, μ v = 1)
    (hν_nn : ∀ v, 0 ≤ ν v) (hν_sum : ∑ v : Fin n, ν v = 1)
    (hdual : ∀ C : Finset (Fin n), C.Nonempty → HasWeakGraphDiam G C R₀ →
      τ_f * (∑ v ∈ Finset.univ.filter (fun v : Fin n => closedNhd G v ⊆ C), μ v) <
        ∑ v ∈ C, ν v) :
    ∃ (W : Finset (Fin n)) (π : Fin n → ℝ),
      W.Nonempty ∧
      (∀ v, 0 ≤ π v) ∧
      (∀ v, v ∉ W → π v = 0) ∧
      (∑ v ∈ W, π v = 1) ∧
      (∀ S : Finset (Fin n), S ⊆ W → 0 < ∑ v ∈ S, π v → HasWeakGraphDiam G S (R₀ - 4) →
        τ_f * (∑ v ∈ S, π v) < ∑ v ∈ closedNhd2In G W S, π v) := by
  classical
  -- Strong induction on `(closedNhdSet G U).card` maintaining `ν(N[U]) ≤ μ(U)` and `0 < μ(U)`.
  have hrec : ∀ k : ℕ, ∀ U : Finset (Fin n),
      (closedNhdSet G U).card ≤ k →
      (∑ v ∈ closedNhdSet G U, ν v) ≤ (∑ v ∈ U, μ v) →
      0 < ∑ v ∈ U, μ v →
      ∃ U' : Finset (Fin n),
        0 < ∑ v ∈ U', μ v ∧
        (∀ S : Finset (Fin n), S ⊆ closedNhdSet G U' → 0 < ∑ v ∈ S, ν v →
          HasWeakGraphDiam G S (R₀ - 4) →
          τ_f * (∑ v ∈ S, ν v) < ∑ v ∈ closedNhd2In G (closedNhdSet G U') S, ν v) := by
    intro k
    induction k with
    | zero =>
      intro U hk _ hUpos
      exfalso
      have hemp : closedNhdSet G U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      have hUemp : U = ∅ := Finset.subset_empty.mp (hemp ▸ subset_closedNhdSet G U)
      rw [hUemp, Finset.sum_empty] at hUpos
      exact lt_irrefl 0 hUpos
    | succ k ih =>
      intro U hk hinv hUpos
      by_cases hbad : ∃ S : Finset (Fin n),
          S ⊆ closedNhdSet G U ∧ 0 < ∑ v ∈ S, ν v ∧ HasWeakGraphDiam G S (R₀ - 4) ∧
          ∑ v ∈ closedNhd2In G (closedNhdSet G U) S, ν v ≤ τ_f * (∑ v ∈ S, ν v)
      · obtain ⟨S, hSW, hSpos, hSdiam, hSle⟩ := hbad
        let U' : Finset (Fin n) := U \ closedNhdSet G S
        -- `N[U'] ⊆ N[U] \ S`.
        have hNU'_sub : closedNhdSet G U' ⊆ closedNhdSet G U \ S := by
          intro x hx
          obtain ⟨u, huU', hux⟩ := mem_closedNhdSet_iff.mp hx
          have huU : u ∈ U := (Finset.mem_sdiff.mp huU').1
          have hu_not : u ∉ closedNhdSet G S := (Finset.mem_sdiff.mp huU').2
          refine Finset.mem_sdiff.mpr ⟨mem_closedNhdSet_iff.mpr ⟨u, huU, hux⟩, ?_⟩
          intro hxS
          apply hu_not
          refine mem_closedNhdSet_iff.mpr ⟨x, hxS, ?_⟩
          rcases hux with rfl | hux'
          · exact Or.inl rfl
          · exact Or.inr hux'.symm
        -- `S` is nonempty since `0 < ν(S)`.
        have hSne : S.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty] at hSpos
          exact lt_irrefl 0 hSpos
        -- Strictly smaller `|N[U']| < |N[U]|`.
        have hcard_lt : (closedNhdSet G U').card < (closedNhdSet G U).card := by
          have hsub_sdiff : closedNhdSet G U \ S ⊂ closedNhdSet G U := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
            obtain ⟨s, hs⟩ := hSne
            have hs_in : s ∈ closedNhdSet G U \ S := heq.symm ▸ hSW hs
            exact (Finset.mem_sdiff.mp hs_in).2 hs
          exact lt_of_le_of_lt (Finset.card_le_card hNU'_sub) (Finset.card_lt_card hsub_sdiff)
        -- `C := N[N[S] ∩ U]`.
        let A : Finset (Fin n) := closedNhdSet G S ∩ U
        let C : Finset (Fin n) := closedNhdSet G A
        have hμ_A_lt : ∑ v ∈ A, μ v < ∑ v ∈ S, ν v := by
          by_cases hAne : A.Nonempty
          · have hCne : C.Nonempty := hAne.mono (subset_closedNhdSet G A)
            -- Every `x ∈ C` is within `G`-distance `≤ 2` of some `s ∈ S`, so `diam_G(C) ≤ R₀`.
            have hC_near : ∀ x ∈ C, ∃ s ∈ S, G.Reachable s x ∧ G.dist s x ≤ 2 := by
              intro x hx
              obtain ⟨a, haA, hax⟩ := mem_closedNhdSet_iff.mp hx
              obtain ⟨s, hsS, hsa⟩ := mem_closedNhdSet_iff.mp (Finset.mem_inter.mp haA).1
              have h1 := dist_le_one_of_eq_or_adj (Or.imp Eq.symm id hsa)
              have h2 := dist_le_one_of_eq_or_adj (Or.imp Eq.symm id hax)
              exact ⟨s, hsS, h1.1.trans h2.1,
                (graph_dist_triangle h1.1 h2.1).trans (by omega)⟩
            have hCdiam : HasWeakGraphDiam G C R₀ := by
              intro x hx y hy
              obtain ⟨sx, hsx, hrx, hdx⟩ := hC_near x hx
              obtain ⟨sy, hsy, hry, hdy⟩ := hC_near y hy
              have hmid := hSdiam sx hsx sy hsy
              refine ⟨hrx.symm.trans (hmid.1.trans hry), ?_⟩
              have ht1 := graph_dist_triangle hrx.symm (hmid.1.trans hry)
              have ht2 := graph_dist_triangle hmid.1 hry
              rw [SimpleGraph.dist_comm] at hdx
              omega
            -- `A ⊆ C°`.
            have hA_sub : A ⊆ Finset.univ.filter (fun v : Fin n => closedNhd G v ⊆ C) := by
              intro a ha
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
              exact mem_closedNhdSet_iff.mpr ⟨a, ha, mem_closedNhd_iff.mp hx⟩
            -- `C ⊆ closedNhd2In G (closedNhdSet G U) S`.
            have hC_sub : C ⊆ closedNhd2In G (closedNhdSet G U) S := by
              intro x hx
              obtain ⟨a, haA, hax⟩ := mem_closedNhdSet_iff.mp hx
              have haS : a ∈ closedNhdSet G S := (Finset.mem_inter.mp haA).1
              have haU : a ∈ U := (Finset.mem_inter.mp haA).2
              obtain ⟨s, hsS, hsa⟩ := mem_closedNhdSet_iff.mp haS
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                mem_closedNhdSet_iff.mpr ⟨a, haU, hax⟩,
                a, subset_closedNhdSet G U haU, hax, s, hsS, hsa⟩
            have hdual_C := hdual C hCne hCdiam
            have h1 : ∑ v ∈ A, μ v ≤
                ∑ v ∈ Finset.univ.filter (fun v : Fin n => closedNhd G v ⊆ C), μ v :=
              Finset.sum_le_sum_of_subset_of_nonneg hA_sub (fun v _ _ => hμ_nn v)
            have h2 : ∑ v ∈ C, ν v ≤ ∑ v ∈ closedNhd2In G (closedNhdSet G U) S, ν v :=
              Finset.sum_le_sum_of_subset_of_nonneg hC_sub (fun v _ _ => hν_nn v)
            nlinarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hAne
            rw [hAne, Finset.sum_empty]
            exact hSpos
        -- Update invariant on `U'`.
        have hν_U' : ∑ v ∈ closedNhdSet G U', ν v ≤
            (∑ v ∈ closedNhdSet G U, ν v) - ∑ v ∈ S, ν v := by
          have h1 : ∑ v ∈ closedNhdSet G U', ν v ≤ ∑ v ∈ closedNhdSet G U \ S, ν v :=
            Finset.sum_le_sum_of_subset_of_nonneg hNU'_sub (fun v _ _ => hν_nn v)
          have h2 : ∑ v ∈ closedNhdSet G U \ S, ν v + ∑ v ∈ S, ν v =
              ∑ v ∈ closedNhdSet G U, ν v :=
            Finset.sum_sdiff hSW
          linarith
        have hμ_U' : ∑ v ∈ U', μ v = (∑ v ∈ U, μ v) - ∑ v ∈ A, μ v := by
          have hdisj : Disjoint U' A := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            exact (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp hv2).1
          have hunion : U' ∪ A = U := by
            ext v; simp [U', A, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
          have hsum := Finset.sum_union hdisj (f := μ)
          rw [hunion] at hsum
          linarith
        have hinv' : ∑ v ∈ closedNhdSet G U', ν v ≤ ∑ v ∈ U', μ v := by linarith
        have hU'pos : 0 < ∑ v ∈ U', μ v := by
          have hnn : 0 ≤ ∑ v ∈ closedNhdSet G U', ν v := Finset.sum_nonneg fun v _ => hν_nn v
          linarith
        exact ih U' (by omega) hinv' hU'pos
      · push Not at hbad
        exact ⟨U, hUpos, fun S hSW hSpos hSdiam => hbad S hSW hSpos hSdiam⟩
  have hinit_inv : ∑ v ∈ closedNhdSet G Finset.univ, ν v ≤
      ∑ v ∈ (Finset.univ : Finset (Fin n)), μ v := by
    rw [hμ_sum]
    calc ∑ v ∈ closedNhdSet G Finset.univ, ν v
        ≤ ∑ v : Fin n, ν v := Finset.sum_le_univ_sum_of_nonneg hν_nn
      _ = 1 := hν_sum
  obtain ⟨U', hU'pos, hU'exp⟩ := hrec (closedNhdSet G Finset.univ).card Finset.univ le_rfl hinit_inv
    (by rw [hμ_sum]; norm_num)
  let W : Finset (Fin n) := closedNhdSet G U'
  have hW_mass_pos : 0 < ∑ v ∈ W, ν v := by
    have hU'ne : ∃ u ∈ U', 0 < μ u := by
      by_contra hall; push Not at hall
      have hle : ∑ v ∈ U', μ v ≤ 0 := Finset.sum_nonpos fun v hv => hall v hv
      linarith
    obtain ⟨u, huU', hμu⟩ := hU'ne
    have hCsub : closedNhd G u ⊆ W := fun x hx =>
      mem_closedNhdSet_iff.mpr ⟨u, huU', mem_closedNhd_iff.mp hx⟩
    have hdiam : HasWeakGraphDiam G (closedNhd G u) R₀ := fun a ha b hb =>
      let h := closedNhd_weakDiam_two G u a ha b hb; ⟨h.1, h.2.trans (by omega)⟩
    have hlt := hdual (closedNhd G u) ⟨u, self_mem_closedNhd G u⟩ hdiam
    have hu_le : μ u ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n => closedNhd G v ⊆ closedNhd G u),
        μ v :=
      Finset.single_le_sum (fun v _ => hμ_nn v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _⟩)
    have hW_ge : ∑ v ∈ closedNhd G u, ν v ≤ ∑ v ∈ W, ν v :=
      Finset.sum_le_sum_of_subset_of_nonneg hCsub (fun v _ _ => hν_nn v)
    nlinarith
  have hW_ne : W.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hW_mass_pos; exact lt_irrefl 0 hW_mass_pos
  let Z : ℝ := ∑ v ∈ W, ν v
  let π : Fin n → ℝ := fun v => if v ∈ W then ν v / Z else 0
  refine ⟨W, π, hW_ne,
    fun v => by
      dsimp [π]
      split_ifs
      · exact div_nonneg (hν_nn v) (le_of_lt hW_mass_pos)
      · exact le_rfl,
    fun v hv => by simp [π, hv], ?_, ?_⟩
  · have : ∑ v ∈ W, π v = (∑ v ∈ W, ν v) / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => by simp [π, hv]
    rw [this, div_self (ne_of_gt hW_mass_pos)]
  · intro S hSW hSpos hSdiam
    have hS_eq : ∑ v ∈ S, π v = (∑ v ∈ S, ν v) / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => by simp [π, hSW hv]
    have hN2_sub : closedNhd2In G W S ⊆ W := fun v hv => (Finset.mem_filter.mp hv).2.1
    have hN2_eq : ∑ v ∈ closedNhd2In G W S, π v = (∑ v ∈ closedNhd2In G W S, ν v) / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => by simp [π, hN2_sub hv]
    have hSν_pos : 0 < ∑ v ∈ S, ν v := by
      rw [hS_eq] at hSpos; exact (div_pos_iff_of_pos_right hW_mass_pos).mp hSpos
    rw [hS_eq, hN2_eq, mul_div_assoc']
    exact div_lt_div_of_pos_right (hU'exp S hSW hSν_pos hSdiam) hW_mass_pos

end MinCclDuality

/-! ## Section 3: Fractional Point-Sparse Cover ⇒ Weak-Diameter Separating Decomposition -/

section FracCoverToSepDecomp

/-- Discrete truncated geometric interval sum: for `r ∈ (0, 1)` and `a ≤ b ≤ N`,
`∑_{k ∈ [a, b)} r^k (1 - r) / (1 - r^N) = (r^a - r^b) / (1 - r^N)`. -/
private theorem fc_geom_interval_sum {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b),
      r ^ k.val * (1 - r) / (1 - r ^ N)) = (r ^ a - r ^ b) / (1 - r ^ N) := by
  by_cases hN : N = 0
  · subst hN
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; simp
  have hden : 1 - r ^ N ≠ 0 := by
    have : r ^ N < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 hN
    linarith
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hemp : Finset.univ.filter (fun k : Fin N => b + 1 ≤ k.val ∧ k.val < b + 1) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hemp, Finset.sum_empty, sub_self, zero_div]
    · have hb_lt : b < N := by omega
      let kb : Fin N := ⟨b, hb_lt⟩
      have hsplit : Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b + 1) =
          insert kb (Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kb]
        omega
      have hnot : kb ∉ Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b) := by
        simp [kb]
      rw [hsplit, Finset.sum_insert hnot, ih (by omega) (by omega)]
      dsimp only [kb]
      rw [pow_succ]
      field_simp [hden]
      ring

/-- Discrete truncated geometric tail-to-window bound:
for `r ∈ (0, 1)`, `0 < N`, and `a ≤ b`:
`Pr[a ≤ k < b] ≤ (1 - r^(b - a)) * (Pr[a ≤ k] + r^N / (1 - r^N))`. -/
private theorem fc_geom_window_le {N : ℕ} (hN : 0 < N) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {a b : ℕ} (hab : a ≤ b) :
    let g : Fin N → ℝ := fun k => r ^ k.val * (1 - r) / (1 - r ^ N)
    (∑ k ∈ Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b), g k) ≤
      (1 - r ^ (b - a)) *
        ((∑ k ∈ Finset.univ.filter (fun k : Fin N => a ≤ k.val), g k) +
          r ^ N / (1 - r ^ N)) := by
  intro g
  have hrN_lt1 : r ^ N < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (by omega)
  have hden_pos : 0 < 1 - r ^ N := by linarith
  have hg_nn : ∀ k : Fin N, 0 ≤ g k := fun k =>
    div_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr0) _) (by linarith)) (le_of_lt hden_pos)
  have hrba_le1 : r ^ (b - a) ≤ 1 := pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)
  by_cases haN : N ≤ a
  · have hemp : Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (by linarith)
      (add_nonneg (Finset.sum_nonneg fun k _ => hg_nn k)
        (div_nonneg (pow_nonneg (le_of_lt hr0) _) (le_of_lt hden_pos)))
  · push Not at haN
    let b' : ℕ := min N b
    have hfilt1 : Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b) =
        Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < b') := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, b']; omega
    have hfilt2 : Finset.univ.filter (fun k : Fin N => a ≤ k.val) =
        Finset.univ.filter (fun k : Fin N => a ≤ k.val ∧ k.val < N) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt1, fc_geom_interval_sum hr0 hr1 (le_min (le_of_lt haN) hab) (min_le_left N _),
      hfilt2, fc_geom_interval_sum hr0 hr1 (le_of_lt haN) le_rfl]
    have hpow_le : r ^ b ≤ r ^ b' :=
      pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (min_le_right N b)
    have hba : a + (b - a) = b := Nat.add_sub_of_le hab
    have hnum_le : r ^ a - r ^ b' ≤ r ^ a * (1 - r ^ (b - a)) := by
      rw [← hba, pow_add] at hpow_le; linarith
    have hrhs_eq : (1 - r ^ (b - a)) * ((r ^ a - r ^ N) / (1 - r ^ N) +
        r ^ N / (1 - r ^ N)) = r ^ a * (1 - r ^ (b - a)) / (1 - r ^ N) := by
      field_simp [ne_of_gt hden_pos]; ring
    rw [hrhs_eq]
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)

/-- Product factorization over `Fintype.piFinset`:
`∑ σ ∈ Fintype.piFinset good, ∏ s, q (σ s) = ∏ s, ∑ ω ∈ good s, q ω`. -/
private theorem sum_piFinset_prod {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (good : ι → Finset Ω) (q : Ω → ℝ) :
    (∑ σ ∈ Fintype.piFinset good, ∏ s : ι, q (σ s)) = ∏ s : ι, ∑ ω ∈ good s, q ω := by
  classical
  rw [Finset.prod_univ_sum]

/-- Exact finite-horizon absorption identity for i.i.d. rounds:
given a distribution `q` on `Ω` with events `Sep ⊆ Cap ⊆ Ω`, the probability that in `T` i.i.d.
draws `(ω₁, ..., ω_T)` the first round hitting `Cap` actually hits `Sep` equals
`Pr[Sep] / Pr[Cap] * (1 - (1 - Pr[Cap])^T)` (and in particular is `≤ Pr[Sep] / Pr[Cap]`). -/
private theorem iid_first_hit_prob_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (q : Ω → ℝ) (hq_nn : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω : Ω, q ω = 1)
    (Sep Cap : Finset Ω) (hsub : Sep ⊆ Cap) (hcap_pos : 0 < ∑ ω ∈ Cap, q ω) (T : ℕ) :
    let P_T : (Fin T → Ω) → ℝ := fun σ => ∏ t : Fin T, q (σ t)
    let hitSepFirst : (Fin T → Ω) → Prop := fun σ =>
      ∃ t : Fin T, σ t ∈ Sep ∧ ∀ s : Fin T, s < t → σ s ∉ Cap
    (∑ σ ∈ Finset.univ.filter hitSepFirst, P_T σ) ≤
      (∑ ω ∈ Sep, q ω) / (∑ ω ∈ Cap, q ω) := by
  classical
  intro P_T hitSepFirst
  let pS : ℝ := ∑ ω ∈ Sep, q ω
  let pC : ℝ := ∑ ω ∈ Cap, q ω
  have hpS_nn : 0 ≤ pS := Finset.sum_nonneg fun ω _ => hq_nn ω
  have hpC_le1 : pC ≤ 1 := by
    calc pC ≤ ∑ ω : Ω, q ω := Finset.sum_le_univ_sum_of_nonneg hq_nn
      _ = 1 := hq_sum
  -- Partition `hitSepFirst` by the unique first hitting round `t : Fin T`.
  let At (t : Fin T) : Finset (Fin T → Ω) :=
    Finset.univ.filter fun σ => σ t ∈ Sep ∧ ∀ s : Fin T, s < t → σ s ∉ Cap
  have hsub_biUnion : Finset.univ.filter hitSepFirst ⊆ Finset.univ.biUnion At := by
    intro σ hσ
    obtain ⟨t, htS, htprev⟩ := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS, htprev⟩⟩
  have hPT_nn : ∀ σ, 0 ≤ P_T σ := fun σ => Finset.prod_nonneg fun t _ => hq_nn (σ t)
  have hAt_disj : Pairwise fun t₁ t₂ : Fin T => Disjoint (At t₁) (At t₂) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2'.2 t₁ hlt (hsub h1'.1)
    · exact h1'.2 t₂ hgt (hsub h2'.1)
  have hle_sum : ∑ σ ∈ Finset.univ.filter hitSepFirst, P_T σ ≤
      ∑ t : Fin T, ∑ σ ∈ At t, P_T σ := by
    calc ∑ σ ∈ Finset.univ.filter hitSepFirst, P_T σ
        ≤ ∑ σ ∈ Finset.univ.biUnion At, P_T σ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_biUnion (fun σ _ _ => hPT_nn σ)
      _ = ∑ t : Fin T, ∑ σ ∈ At t, P_T σ :=
          Finset.sum_biUnion fun t₁ _ t₂ _ hne => hAt_disj hne
  -- Exact product factorization for `∑ σ ∈ At t, P_T σ = (1 - pC)^t.val * pS`.
  have hAt_eval : ∀ t : Fin T, ∑ σ ∈ At t, P_T σ = (1 - pC) ^ t.val * pS := by
    intro t
    let good : Fin T → Finset Ω := fun s =>
      if s < t then Finset.univ \ Cap
      else if s = t then Sep
      else Finset.univ
    have hAt_eq : At t = Fintype.piFinset good := by
      ext σ
      simp only [At, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro ⟨htS, htprev⟩ s
        dsimp only [good]
        split_ifs with hlt heq
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htprev s hlt⟩
        · subst heq; exact htS
        · exact Finset.mem_univ _
      · intro hall
        refine ⟨?_, ?_⟩
        · have h := hall t
          simp only [good, lt_irrefl, ↓reduceIte] at h
          exact h
        · intro s hlt
          have h := hall s
          simp only [good, hlt, ↓reduceIte, Finset.mem_sdiff] at h
          exact h.2
    rw [hAt_eq]
    have hfactor : ∑ σ ∈ Fintype.piFinset good, ∏ s : Fin T, q (σ s) =
        ∏ s : Fin T, ∑ ω ∈ good s, q ω :=
      sum_piFinset_prod good q
    rw [show (∑ σ ∈ Fintype.piFinset good, P_T σ) = ∏ s : Fin T, ∑ ω ∈ good s, q ω from hfactor]
    have hterm : ∀ s : Fin T, ∑ ω ∈ good s, q ω =
        if s < t then 1 - pC else if s = t then pS else 1 := by
      intro s
      dsimp only [good]
      split_ifs with hlt heq
      · have hsdiff : ∑ ω ∈ Finset.univ \ Cap, q ω + ∑ ω ∈ Cap, q ω = ∑ ω : Ω, q ω :=
          Finset.sum_sdiff (Finset.subset_univ Cap)
        linarith
      · rfl
      · exact hq_sum
    simp_rw [hterm]
    -- Evaluate product over `s : Fin T`.
    have hlt_card : (Finset.univ.filter (fun s : Fin T => s < t)).card = t.val := by
      have hbij : (Finset.univ.filter (fun s : Fin T => s < t)).card =
          (Finset.range t.val).card := by
        refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
        · intro s hs; exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
        · intro s₁ _ s₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' : k < t.val := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_trans hk' t.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin T => s < t)]
    have hp1 : ∏ s ∈ Finset.univ.filter (fun s : Fin T => s < t),
        (if s < t then 1 - pC else if s = t then pS else 1) = (1 - pC) ^ t.val := by
      calc _ = ∏ _s ∈ Finset.univ.filter (fun s : Fin T => s < t), (1 - pC) :=
            Finset.prod_congr rfl fun s hs => by rw [if_pos (Finset.mem_filter.mp hs).2]
        _ = (1 - pC) ^ (Finset.univ.filter (fun s : Fin T => s < t)).card := Finset.prod_const _
        _ = (1 - pC) ^ t.val := by rw [hlt_card]
    have hp2 : ∏ s ∈ Finset.univ.filter (fun s : Fin T => ¬ s < t),
        (if s < t then 1 - pC else if s = t then pS else 1) = pS := by
      rw [Finset.prod_eq_single t]
      · simp
      · intro s hs hne
        have hnotlt : ¬ s < t := (Finset.mem_filter.mp hs).2
        simp [hnotlt, hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩)
    rw [hp1, hp2]
  -- Sum the geometric series `∑_{t < T} (1 - pC)^t * pS ≤ pS / pC`.
  have hgeom : ∑ t : Fin T, (1 - pC) ^ t.val * pS ≤ pS / pC := by
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => (1 - pC) ^ k)]
    have hsum_le : ∑ k ∈ Finset.range T, (1 - pC) ^ k ≤ 1 / pC := by
      have hmul : pC * ∑ k ∈ Finset.range T, (1 - pC) ^ k = 1 - (1 - pC) ^ T := by
        have h1 : (1 - (1 - pC)) * ∑ k ∈ Finset.range T, (1 - pC) ^ k = 1 - (1 - pC) ^ T := by
          rw [mul_comm]; exact geom_sum_mul_neg (1 - pC) T
        simpa [sub_sub_cancel] using h1
      have hpow_nn : 0 ≤ (1 - pC) ^ T := pow_nonneg (by linarith) T
      rw [le_div_iff₀ hcap_pos, mul_comm]
      linarith
    calc (∑ k ∈ Finset.range T, (1 - pC) ^ k) * pS
        ≤ (1 / pC) * pS := mul_le_mul_of_nonneg_right hsum_le hpS_nn
      _ = pS / pC := by ring
  calc ∑ σ ∈ Finset.univ.filter hitSepFirst, P_T σ
      ≤ ∑ t : Fin T, ∑ σ ∈ At t, P_T σ := hle_sum
    _ = ∑ t : Fin T, (1 - pC) ^ t.val * pS := Finset.sum_congr rfl fun t _ => hAt_eval t
    _ ≤ pS / pC := hgeom

set_option maxHeartbeats 600000 in
-- Finite T-round geometric carving product-space sum and exponential tail bounds.
/-- **Fractional Point-Sparse Cover ⇒ Weak-Diameter Separating Decomposition**:
any weighted fractional weak `(ρ, τ_f)`-point-sparse cover of `(Fin n, vertexDist Γ ℓ)` at scale
`Δ > 0` (`1 ≤ ρ`, `1 ≤ τ_f`) yields a finite weak-diameter `β`-separating decomposition
`HasWeakDiamSeparatingDecomp Γ ℓ Δ (16 * ρ * Real.log (4 * τ_f))` (works for arbitrary,
possibly disconnected `Γ`). -/
theorem fracSparseCover_to_separatingDecomp {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {Δ ρ τ_f : ℝ} (hΔ : 0 < Δ) (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ_f)
    (hcov : HasFracSparseCover Γ ℓ Δ ρ τ_f) :
    HasWeakDiamSeparatingDecomp Γ ℓ Δ (16 * ρ * Real.log (4 * τ_f)) := by
  classical
  have hlog4τ_gt1 : (1 : ℝ) < Real.log (4 * τ_f) := by
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 4 * τ_f)
    linarith [Real.log_two_gt_d9]
  let β : ℝ := 16 * ρ * Real.log (4 * τ_f)
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨1, 1, fun _ => 1, fun _ v => Fin.elim0 v,
      fun _ => zero_le_one, by simp, fun _ u => Fin.elim0 u, fun u => Fin.elim0 u⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  obtain ⟨m, C, lam, hlam_nn, hC_diam, hC_cov, hC_ov⟩ := hcov
  let r_rad : ℝ := Δ / ρ
  have hr_rad_pos : 0 < r_rad := div_pos hΔ (by linarith)
  -- Core `C_core i := {u ∈ C i : B(u, r_rad) ⊆ C i}`.
  let C_core : Fin m → Finset (Fin n) := fun i =>
    Finset.univ.filter fun u =>
      ∀ z : Fin n, Γ.Reachable u z → vertexDist Γ ℓ u z ≤ r_rad → z ∈ C i
  have hC_cov' : ∀ v : Fin n,
      1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => v ∈ C_core i), lam i := by
    intro v
    have heq : Finset.univ.filter (fun i : Fin m => v ∈ C_core i) =
        Finset.univ.filter (fun i : Fin m =>
          ∀ u : Fin n, Γ.Reachable v u → vertexDist Γ ℓ v u ≤ Δ / ρ → u ∈ C i) := by
      ext i; simp [C_core, r_rad]
    rw [heq]; exact hC_cov v
  let S_tot : ℝ := ∑ i : Fin m, lam i
  have hS_ge1 : 1 ≤ S_tot := by
    let v0 : Fin n := ⟨0, hn_pos⟩
    exact (hC_cov' v0).trans (Finset.sum_le_univ_sum_of_nonneg hlam_nn)
  have hS_pos : 0 < S_tot := by linarith
  -- Distance from `v` to `C_core i` within `v`'s connected component, capped at `2 * r_rad`.
  let dCore : Fin m → Fin n → ℝ := fun i v =>
    let R := (C_core i).filter fun z => Γ.Reachable v z
    if hR : R.Nonempty then min (2 * r_rad) (R.inf' hR (fun z => vertexDist Γ ℓ v z))
    else 2 * r_rad
  have hdCore_nn : ∀ i v, 0 ≤ dCore i v := by
    intro i v; dsimp only [dCore]; split_ifs with hR
    · exact le_min (by positivity) (Finset.le_inf' hR _ fun z _ => vertexDist_nonneg Γ hℓ v z)
    · positivity
  have hdCore_zero_of_mem : ∀ i v, v ∈ C_core i → dCore i v = 0 := by
    intro i v hv
    have hvR : v ∈ (C_core i).filter (fun z => Γ.Reachable v z) :=
      Finset.mem_filter.mpr ⟨hv, SimpleGraph.Reachable.refl v⟩
    dsimp only [dCore]; rw [dif_pos ⟨v, hvR⟩]
    have hinf_le : ((C_core i).filter (fun z => Γ.Reachable v z)).inf' ⟨v, hvR⟩
        (fun z => vertexDist Γ ℓ v z) ≤ 0 := by
      calc _ ≤ vertexDist Γ ℓ v v := Finset.inf'_le _ hvR
        _ = 0 := vertexDist_self Γ hℓ v
    have hinf_nn : 0 ≤ ((C_core i).filter (fun z => Γ.Reachable v z)).inf' ⟨v, hvR⟩
        (fun z => vertexDist Γ ℓ v z) :=
      Finset.le_inf' _ _ fun z _ => vertexDist_nonneg Γ hℓ v z
    have hinf0 : ((C_core i).filter (fun z => Γ.Reachable v z)).inf' ⟨v, hvR⟩
        (fun z => vertexDist Γ ℓ v z) = 0 := le_antisymm hinf_le hinf_nn
    rw [hinf0, min_eq_right (by positivity)]
  have hdCore_mem_C : ∀ i v, dCore i v ≤ r_rad → v ∈ C i := by
    intro i v hle
    dsimp only [dCore] at hle
    split_ifs at hle with hR
    · have hlt : ((C_core i).filter (fun z => Γ.Reachable v z)).inf' hR
          (fun z => vertexDist Γ ℓ v z) ≤ r_rad := by
        rcases min_cases (2 * r_rad) (((C_core i).filter (fun z => Γ.Reachable v z)).inf' hR
            (fun z => vertexDist Γ ℓ v z)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · linarith
        · linarith
      obtain ⟨z, hzR, hzeq⟩ := Finset.exists_mem_eq_inf' hR (fun z => vertexDist Γ ℓ v z)
      have hz_core : z ∈ C_core i := (Finset.mem_filter.mp hzR).1
      have hreach : Γ.Reachable v z := (Finset.mem_filter.mp hzR).2
      have hdz : vertexDist Γ ℓ z v ≤ r_rad := by
        rw [vertexDist_symm]; linarith
      exact (Finset.mem_filter.mp hz_core).2 v hreach.symm hdz
    · linarith
  have hdCore_lip : ∀ i u v, Γ.Reachable u v → |dCore i u - dCore i v| ≤ vertexDist Γ ℓ u v := by
    have hone : ∀ i u v, Γ.Reachable u v → dCore i u ≤ dCore i v + vertexDist Γ ℓ u v := by
      intro i u v huv
      have hR_eq : (C_core i).filter (fun z => Γ.Reachable u z) =
          (C_core i).filter (fun z => Γ.Reachable v z) := by
        ext z; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, huv.symm.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1, huv.trans h2⟩⟩
      dsimp only [dCore]
      rw [hR_eq]
      split_ifs with hR
      · rcases le_total (2 * r_rad) (((C_core i).filter (fun z => Γ.Reachable v z)).inf' hR
            (fun z => vertexDist Γ ℓ v z)) with hle | hle
        · rw [min_eq_left hle]
          exact (min_le_left _ _).trans (by linarith [vertexDist_nonneg Γ hℓ u v])
        · rw [min_eq_right hle]
          obtain ⟨z, hzR, hzeq⟩ := Finset.exists_mem_eq_inf' hR (fun z => vertexDist Γ ℓ v z)
          have hzv : Γ.Reachable v z := (Finset.mem_filter.mp hzR).2
          calc min (2 * r_rad) (((C_core i).filter (fun z => Γ.Reachable v z)).inf' hR
                (fun z => vertexDist Γ ℓ u z))
              ≤ ((C_core i).filter (fun z => Γ.Reachable v z)).inf' hR
                  (fun z => vertexDist Γ ℓ u z) := min_le_right _ _
            _ ≤ vertexDist Γ ℓ u z := Finset.inf'_le _ hzR
            _ ≤ vertexDist Γ ℓ u v + vertexDist Γ ℓ v z :=
                vertexDist_triangle Γ hℓ huv hzv
            _ = ((C_core i).filter (fun z => Γ.Reachable v z)).inf' hR
                  (fun z => vertexDist Γ ℓ v z) + vertexDist Γ ℓ u v := by linarith
      · linarith [vertexDist_nonneg Γ hℓ u v]
    intro i u v huv
    rw [abs_le]
    have h1 := hone i u v huv
    have h2 := hone i v u huv.symm
    rw [vertexDist_symm] at h2
    exact ⟨by linarith, by linarith⟩
  -- Minimum positive distance `d_min > 0` across all reachable pairs.
  let Dpos : Finset ℝ :=
    (Finset.univ.image (fun p : Fin n × Fin n => vertexDist Γ ℓ p.1 p.2)).filter (0 < ·)
  let d_min : ℝ := if h : Dpos.Nonempty then Dpos.min' h else Δ
  have hd_min_pos : 0 < d_min := by
    dsimp only [d_min]; split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem Dpos h)).2
    · exact hΔ
  have hd_min_le : ∀ u v : Fin n, 0 < vertexDist Γ ℓ u v → d_min ≤ vertexDist Γ ℓ u v := by
    intro u v hpos
    have hmem : vertexDist Γ ℓ u v ∈ Dpos :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩, hpos⟩
    dsimp only [d_min]; rw [dif_pos ⟨_, hmem⟩]
    exact Finset.min'_le Dpos _ hmem
  -- Truncated geometric parameters: `L = Real.log (4 * τ_f)`, fine grid `N`, horizon `T`.
  let L : ℝ := Real.log (4 * τ_f)
  have hL_gt1 : 1 < L := hlog4τ_gt1
  have hL_pos : 0 < L := by linarith
  let N : ℕ := max 2 (Nat.ceil (2 * r_rad / d_min))
  have hN_pos : 0 < N := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_ge : 2 * r_rad / d_min ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  let r_geom : ℝ := Real.exp (-L / (N : ℝ))
  have hr_pos : 0 < r_geom := Real.exp_pos _
  have hr_lt1 : r_geom < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hL_pos hN_posR))
  have hrN_eq : r_geom ^ N = Real.exp (-L) := by
    dsimp only [r_geom]; rw [← Real.exp_nat_mul]; congr 1; field_simp [ne_of_gt hN_posR]
  have hrN_val : r_geom ^ N = 1 / (4 * τ_f) := by
    rw [hrN_eq, Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]
  have hden_ge : 3 / 4 ≤ 1 - r_geom ^ N := by
    rw [hrN_val]
    have : 1 / (4 * τ_f) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hden_pos : 0 < 1 - r_geom ^ N := by linarith
  let g : Fin N → ℝ := fun k => r_geom ^ k.val * (1 - r_geom) / (1 - r_geom ^ N)
  have hg_nn : ∀ k : Fin N, 0 ≤ g k := fun k =>
    div_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr_pos) _) (by linarith)) (le_of_lt hden_pos)
  have hg_sum : ∑ k : Fin N, g k = 1 := by
    have hfilt : Finset.univ.filter (fun k : Fin N => 0 ≤ k.val ∧ k.val < N) = Finset.univ := by
      ext k; simp
    rw [← hfilt, fc_geom_interval_sum hr_pos hr_lt1 (Nat.zero_le N) le_rfl, pow_zero,
      div_self (ne_of_gt hden_pos)]
  -- Single-round distribution `q` on `Ω = Fin m × Fin N`.
  let q : Fin m × Fin N → ℝ := fun ω => (lam ω.1 / S_tot) * g ω.2
  have hq_nn : ∀ ω, 0 ≤ q ω := fun ω =>
    mul_nonneg (div_nonneg (hlam_nn ω.1) (le_of_lt hS_pos)) (hg_nn ω.2)
  have hq_sum : ∑ ω : Fin m × Fin N, q ω = 1 := by
    rw [Fintype.sum_prod_type]
    have : ∑ i : Fin m, ∑ k : Fin N, (lam i / S_tot) * g k =
        (∑ i : Fin m, lam i / S_tot) * (∑ k : Fin N, g k) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [this, hg_sum, mul_one, ← Finset.sum_div, div_self (ne_of_gt hS_pos)]
  -- Capture predicate for round `(i, k)` at vertex `v`: `dCore i v ≤ (k.val / N) * r_rad`.
  let cap : Fin m × Fin N → Fin n → Prop := fun ω v =>
    dCore ω.1 v ≤ ((ω.2.val : ℝ) / (N : ℝ)) * r_rad
  have hcap_in_C : ∀ ω v, cap ω v → v ∈ C ω.1 := by
    intro ω v hcap
    have hlt : ((ω.2.val : ℝ) / (N : ℝ)) * r_rad ≤ r_rad := by
      have hk : (ω.2.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt ω.2.isLt
      have hdiv : (ω.2.val : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_posR).mpr hk
      nlinarith
    exact hdCore_mem_C ω.1 v (hcap.trans hlt)
  -- Every vertex is captured in a single round with probability `≥ 1 / S_tot`.
  have hcap_ge : ∀ v : Fin n, 1 / S_tot ≤ ∑ ω ∈ Finset.univ.filter (fun ω => cap ω v), q ω := by
    intro v
    let goodI : Finset (Fin m) := Finset.univ.filter fun i => v ∈ C_core i
    have hsub : goodI ×ˢ (Finset.univ : Finset (Fin N)) ⊆
        Finset.univ.filter (fun ω => cap ω v) := by
      intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hv_core : v ∈ C_core ω.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hω).1).2
      dsimp only [cap]
      rw [hdCore_zero_of_mem ω.1 v hv_core]
      positivity
    calc 1 / S_tot
        ≤ (∑ i ∈ goodI, lam i) / S_tot := div_le_div_of_nonneg_right (hC_cov' v) (le_of_lt hS_pos)
      _ = (∑ i ∈ goodI, lam i / S_tot) * (∑ k : Fin N, g k) := by
          rw [hg_sum, mul_one, ← Finset.sum_div]
      _ = ∑ ω ∈ goodI ×ˢ (Finset.univ : Finset (Fin N)), q ω := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => cap ω v), q ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hq_nn ω)
  -- Choose horizon `T` large enough that `2 * (1 - 1 / S_tot)^T ≤ (β / Δ) * d_min / 2`.
  let eps_tail : ℝ := (β / Δ) * d_min / 4
  have heps_pos : 0 < eps_tail := by dsimp only [eps_tail]; positivity
  -- Use `(1 - 1 / S)^T ≤ exp(-T / S) ≤ S / T`? Even simpler: `S_tot / T` via `1 + x ≤ exp x`!
  -- Specifically, `(1 - 1 / S)^T ≤ exp(-T / S) = 1 / exp(T / S) ≤ 1 / (1 + T / S) ≤ S / T`!
  let T : ℕ := max 1 (Nat.ceil (S_tot / eps_tail))
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_le : (1 - 1 / S_tot) ^ T ≤ eps_tail := by
    have h1 : 1 - 1 / S_tot ≤ Real.exp (-1 / S_tot) := by
      have h := Real.add_one_le_exp (-1 / S_tot)
      have hneg : -1 / S_tot = -(1 / S_tot) := neg_div _ _
      linarith
    have hnn : 0 ≤ 1 - 1 / S_tot := by
      have : 1 / S_tot ≤ 1 := (div_le_one hS_pos).mpr hS_ge1; linarith
    have hpow : (1 - 1 / S_tot) ^ T ≤ Real.exp (-(T : ℝ) / S_tot) := by
      calc (1 - 1 / S_tot) ^ T
          ≤ (Real.exp (-1 / S_tot)) ^ T := pow_le_pow_left₀ hnn h1 T
        _ = Real.exp ((T : ℝ) * (-1 / S_tot)) := (Real.exp_nat_mul _ T).symm
        _ = Real.exp (-(T : ℝ) / S_tot) := by congr 1; ring
    have hexp_inv : Real.exp (-(T : ℝ) / S_tot) ≤ S_tot / (T : ℝ) := by
      rw [neg_div, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have hlin := Real.add_one_le_exp ((T : ℝ) / S_tot)
      have hmul := mul_le_mul_of_nonneg_left hlin (le_of_lt hS_pos)
      have hsimp : S_tot * ((T : ℝ) / S_tot + 1) = (T : ℝ) + S_tot := by
        field_simp [ne_of_gt hS_pos]
      linarith
    have hT_ge : S_tot / eps_tail ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hSdivT : S_tot / (T : ℝ) ≤ eps_tail := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (T : ℝ))]
      have := (div_le_iff₀ heps_pos).mp hT_ge
      linarith
    exact hpow.trans (hexp_inv.trans hSdivT)
  -- Define the `T`-round product probability space `Fin T → Fin m × Fin N`.
  -- Assign each vertex `v` either to `(Sum.inl (t, (σ t).1))` for the first capturing round `t`,
  -- or to `(Sum.inr (min of zero-distance class of v))` if never captured.
  let zeroRep : Fin n → Fin n := fun v =>
    (Finset.univ.filter fun z => Γ.Reachable v z ∧ vertexDist Γ ℓ v z = 0).min'
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v,
        vertexDist_self Γ hℓ v⟩⟩
  have hzeroRep_eq : ∀ u v : Fin n, Γ.Reachable u v → vertexDist Γ ℓ u v = 0 →
      zeroRep u = zeroRep v := by
    intro u v huv hd0
    have hset : (Finset.univ.filter fun z => Γ.Reachable u z ∧ vertexDist Γ ℓ u z = 0) =
        (Finset.univ.filter fun z => Γ.Reachable v z ∧ vertexDist Γ ℓ v z = 0) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huz, hduz⟩
        refine ⟨huv.symm.trans huz, le_antisymm ?_ (vertexDist_nonneg Γ hℓ v z)⟩
        have ht := vertexDist_triangle Γ hℓ huv.symm huz
        rw [vertexDist_symm Γ ℓ v u] at ht; linarith
      · rintro ⟨hvz, hdvz⟩
        refine ⟨huv.trans hvz, le_antisymm ?_ (vertexDist_nonneg Γ hℓ u z)⟩
        have ht := vertexDist_triangle Γ hℓ huv hvz; linarith
    dsimp only [zeroRep]; congr 1
  have hzeroRep_mem : ∀ v : Fin n,
      Γ.Reachable v (zeroRep v) ∧ vertexDist Γ ℓ v (zeroRep v) = 0 := by
    intro v
    have hmem := Finset.min'_mem
      (Finset.univ.filter fun z => Γ.Reachable v z ∧ vertexDist Γ ℓ v z = 0)
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v,
        vertexDist_self Γ hℓ v⟩⟩
    exact (Finset.mem_filter.mp hmem).2
  let Ω := Fin m × Fin N
  let P_T : (Fin T → Ω) → ℝ := fun σ => ∏ t : Fin T, q (σ t)
  have hPT_nn : ∀ σ, 0 ≤ P_T σ := fun σ => Finset.prod_nonneg fun t _ => hq_nn (σ t)
  have hPT_sum : ∑ σ : Fin T → Ω, P_T σ = 1 := by
    have hfac : ∑ σ : Fin T → Ω, ∏ t : Fin T, q (σ t) = ∏ _t : Fin T, ∑ ω : Ω, q ω :=
      (Fintype.prod_sum fun (_ : Fin T) (ω : Ω) => q ω).symm
    rw [show (∑ σ : Fin T → Ω, P_T σ) = ∏ _t : Fin T, ∑ ω : Ω, q ω from hfac,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hq_sum, one_pow]
  let partRaw : (Fin T → Ω) → Fin n → (Fin T × Fin m) ⊕ Fin n := fun σ v =>
    if h : ∃ t : Fin T, cap (σ t) v then
      let t0 := (Finset.univ.filter fun t : Fin T => cap (σ t) v).min' (by
        obtain ⟨t, ht⟩ := h; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩)
      Sum.inl (t0, (σ t0).1)
    else Sum.inr (zeroRep v)
  -- Weak diameter `≤ Δ` of every cluster of `partRaw`.
  have hpart_diam : ∀ σ u v, partRaw σ u = partRaw σ v →
      Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ Δ := by
    intro σ u v heq
    dsimp only [partRaw] at heq
    split_ifs at heq with hu hv hv
    · have hnu : (Finset.univ.filter fun t : Fin T => cap (σ t) u).Nonempty := by
        obtain ⟨t, ht⟩ := hu; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      have hnv : (Finset.univ.filter fun t : Fin T => cap (σ t) v).Nonempty := by
        obtain ⟨t, ht⟩ := hv; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      set tu := (Finset.univ.filter fun t : Fin T => cap (σ t) u).min' hnu
      set tv := (Finset.univ.filter fun t : Fin T => cap (σ t) v).min' hnv
      have ht_eq : tu = tv := by
        injection heq with hpair; exact congrArg Prod.fst hpair
      have hcapu : cap (σ tu) u :=
        (Finset.mem_filter.mp (Finset.min'_mem
          (Finset.univ.filter fun t : Fin T => cap (σ t) u) hnu)).2
      have hcapv : cap (σ tv) v :=
        (Finset.mem_filter.mp (Finset.min'_mem
          (Finset.univ.filter fun t : Fin T => cap (σ t) v) hnv)).2
      rw [← ht_eq] at hcapv
      exact hC_diam (σ tu).1 u (hcap_in_C _ u hcapu) v (hcap_in_C _ v hcapv)
    · injection heq with hrep
      have hu0 := hzeroRep_mem u
      have hv0 := hzeroRep_mem v
      rw [hrep] at hu0
      refine ⟨hu0.1.trans hv0.1.symm, ?_⟩
      have ht := vertexDist_triangle Γ hℓ hu0.1 hv0.1.symm
      rw [vertexDist_symm Γ ℓ (zeroRep v) v] at ht
      linarith
  -- Pairwise separation bound on `(Fin T → Ω)`.
  have hpart_sep : ∀ u v : Fin n, Γ.Reachable u v →
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin T → Ω => partRaw σ u ≠ partRaw σ v), P_T σ) ≤
        (β / Δ) * vertexDist Γ ℓ u v := by
    intro u v huv
    by_cases hd0 : vertexDist Γ ℓ u v = 0
    · -- Zero-distance pairs have identical `dCore` and identical `zeroRep`, so `Pr[sep] = 0`!
      have hsame : ∀ σ : Fin T → Ω, partRaw σ u = partRaw σ v := by
        intro σ
        have hd_eq : ∀ i : Fin m, dCore i u = dCore i v := fun i => by
          have := hdCore_lip i u v huv; rw [hd0] at this; linarith [abs_nonpos_iff.mp this]
        have hcap_iff : ∀ t : Fin T, cap (σ t) u ↔ cap (σ t) v := fun t => by
          simp [cap, hd_eq]
        dsimp only [partRaw]
        simp_rw [hcap_iff]
        split_ifs
        · rfl
        · exact congrArg Sum.inr (hzeroRep_eq u v huv hd0)
      have hemp : Finset.univ.filter (fun σ : Fin T → Ω => partRaw σ u ≠ partRaw σ v) = ∅ := by
        ext σ; simp [hsame σ]
      rw [hemp, Finset.sum_empty, hd0, mul_zero]
    · have hd_pos : 0 < vertexDist Γ ℓ u v :=
        lt_of_le_of_ne (vertexDist_nonneg Γ hℓ u v) (Ne.symm hd0)
      have hd_ge_min : d_min ≤ vertexDist Γ ℓ u v := hd_min_le u v hd_pos
      let Sep : Finset Ω :=
        Finset.univ.filter fun ω => (cap ω u ∧ ¬ cap ω v) ∨ (cap ω v ∧ ¬ cap ω u)
      let Cap : Finset Ω := Finset.univ.filter fun ω => cap ω u ∨ cap ω v
      let Uncap : Finset (Fin T → Ω) := Finset.univ.filter fun σ => ∀ t : Fin T, ¬ cap (σ t) u
      let HitSep : Finset (Fin T → Ω) := Finset.univ.filter fun σ =>
        ∃ t : Fin T, σ t ∈ Sep ∧ ∀ s : Fin T, s < t → σ s ∉ Cap
      -- If `partRaw σ u ≠ partRaw σ v`, then either `σ ∈ HitSep` or `σ ∈ Uncap` (or uncap for `v`
      -- which is already in `HitSep` if `u` was captured!).
      have hsub_ev : Finset.univ.filter (fun σ : Fin T → Ω => partRaw σ u ≠ partRaw σ v) ⊆
          HitSep ∪ Uncap := by
        intro σ hσ
        have hne : partRaw σ u ≠ partRaw σ v := (Finset.mem_filter.mp hσ).2
        by_cases hu : ∃ t : Fin T, cap (σ t) u
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hcap_ne : (Finset.univ.filter fun t : Fin T => σ t ∈ Cap).Nonempty := by
            obtain ⟨t, ht⟩ := hu
            exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ht⟩⟩⟩
          let t0 := (Finset.univ.filter fun t : Fin T => σ t ∈ Cap).min' hcap_ne
          have ht0_cap : σ t0 ∈ Cap :=
            (Finset.mem_filter.mp (Finset.min'_mem
              (Finset.univ.filter fun t : Fin T => σ t ∈ Cap) hcap_ne)).2
          have ht0_first : ∀ s : Fin T, s < t0 → σ s ∉ Cap := fun s hs hcap =>
            not_lt.mpr (Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcap⟩)) hs
          refine ⟨t0, ?_, ht0_first⟩
          -- If both `cap (σ t0) u` and `cap (σ t0) v`, then `t0` is minimal for both,
          -- contradicting `hne`.
          by_contra hnotS
          have hor : cap (σ t0) u ∨ cap (σ t0) v := (Finset.mem_filter.mp ht0_cap).2
          have hboth : cap (σ t0) u ∧ cap (σ t0) v := by
            simp only [Sep, Finset.mem_filter, Finset.mem_univ, true_and] at hnotS
            tauto
          have hv : ∃ t : Fin T, cap (σ t) v := ⟨t0, hboth.2⟩
          have hmin_u : (Finset.univ.filter fun t : Fin T => cap (σ t) u).min' (by
              obtain ⟨t, ht⟩ := hu
              exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩) = t0 := by
            apply le_antisymm
            · exact Finset.min'_le (Finset.univ.filter fun t : Fin T => cap (σ t) u) t0
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩)
            · apply Finset.le_min'; intro t ht
              have htu : cap (σ t) u := (Finset.mem_filter.mp ht).2
              exact Finset.min'_le (Finset.univ.filter fun t : Fin T => σ t ∈ Cap) t
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl htu⟩⟩)
          have hmin_v : (Finset.univ.filter fun t : Fin T => cap (σ t) v).min' (by
              obtain ⟨t, ht⟩ := hv
              exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩) = t0 := by
            apply le_antisymm
            · exact Finset.min'_le (Finset.univ.filter fun t : Fin T => cap (σ t) v) t0
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩)
            · apply Finset.le_min'; intro t ht
              have htv : cap (σ t) v := (Finset.mem_filter.mp ht).2
              exact Finset.min'_le (Finset.univ.filter fun t : Fin T => σ t ∈ Cap) t
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr htv⟩⟩)
          apply hne
          dsimp only [partRaw]
          rw [dif_pos hu, dif_pos hv, hmin_u, hmin_v]
        · push Not at hu
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      -- Bound `Pr[Uncap] ≤ (1 - 1 / S_tot)^T ≤ eps_tail`.
      have hUncap_le : ∑ σ ∈ Uncap, P_T σ ≤ eps_tail := by
        let noU : Finset Ω := Finset.univ.filter fun ω => ¬ cap ω u
        have hUncap_eq : Uncap = Fintype.piFinset (fun _ : Fin T => noU) := by
          ext σ; simp [Uncap, noU, Fintype.mem_piFinset]
        have hfactor : ∑ σ ∈ Uncap, P_T σ = (∑ ω ∈ noU, q ω) ^ T := by
          rw [hUncap_eq]
          have hf := sum_piFinset_prod (fun _ : Fin T => noU) q
          rw [show (∑ σ ∈ Fintype.piFinset (fun _ : Fin T => noU), P_T σ) =
              ∏ _t : Fin T, ∑ ω ∈ noU, q ω from hf, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        have hnoU_le : ∑ ω ∈ noU, q ω ≤ 1 - 1 / S_tot := by
          have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω => cap ω u) q
          have := hcap_ge u
          linarith
        have hnoU_nn : 0 ≤ ∑ ω ∈ noU, q ω := Finset.sum_nonneg fun ω _ => hq_nn ω
        rw [hfactor]
        exact (pow_le_pow_left₀ hnoU_nn hnoU_le T).trans htail_le
      -- Bound `Pr[Sep] / Pr[Cap]` via `fc_geom_window_le`.
      have hCap_ge : 1 / S_tot ≤ ∑ ω ∈ Cap, q ω := by
        have hsub : Finset.univ.filter (fun ω : Ω => cap ω u) ⊆ Cap := fun ω hω =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hω).2⟩
        exact (hcap_ge u).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hq_nn ω)
      have hCap_pos : 0 < ∑ ω ∈ Cap, q ω := lt_of_lt_of_le (by positivity) hCap_ge
      have hSep_sub_Cap : Sep ⊆ Cap := fun ω hω => by
        rcases (Finset.mem_filter.mp hω).2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩
      have hHit_le := iid_first_hit_prob_le q hq_nn hq_sum Sep Cap hSep_sub_Cap hCap_pos T
      -- Bound `∑ ω ∈ Sep, q ω` fiberwise over `i : Fin m`.
      let d_uv : ℝ := vertexDist Γ ℓ u v
      let w_step : ℕ := Nat.ceil ((N : ℝ) * d_uv / r_rad) + 1
      have hw_le : (w_step : ℝ) ≤ 2 * (N : ℝ) * d_uv / r_rad := by
        have h1 : (Nat.ceil ((N : ℝ) * d_uv / r_rad) : ℝ) < (N : ℝ) * d_uv / r_rad + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h2 : (2 : ℝ) ≤ (N : ℝ) * d_uv / r_rad := by
          have h3 : 2 * r_rad ≤ (N : ℝ) * d_min := (div_le_iff₀ hd_min_pos).mp hN_ge
          have h4 : (N : ℝ) * d_min ≤ (N : ℝ) * d_uv :=
            mul_le_mul_of_nonneg_left hd_ge_min (le_of_lt hN_posR)
          exact (le_div_iff₀ hr_rad_pos).mpr (by linarith)
        have hcast : (w_step : ℝ) = (Nat.ceil ((N : ℝ) * d_uv / r_rad) : ℝ) + 1 := by
          dsimp only [w_step]; push_cast; rfl
        have h2eq : 2 * (N : ℝ) * d_uv / r_rad = 2 * ((N : ℝ) * d_uv / r_rad) := by ring
        linarith
      have h1m_rw : 1 - r_geom ^ w_step ≤ 2 * L * d_uv / r_rad := by
        have hpow : r_geom ^ w_step = Real.exp (-(w_step : ℝ) * L / (N : ℝ)) := by
          dsimp only [r_geom]; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hpow]
        have h1 := Real.add_one_le_exp (-(w_step : ℝ) * L / (N : ℝ))
        have hneg : -(w_step : ℝ) * L / (N : ℝ) = -((w_step : ℝ) * L / (N : ℝ)) := by ring
        have h2 : (w_step : ℝ) * L / (N : ℝ) ≤ 2 * L * d_uv / r_rad := by
          have hm := mul_le_mul_of_nonneg_right hw_le (le_of_lt hL_pos)
          have hd := div_le_div_of_nonneg_right hm (le_of_lt hN_posR)
          have hsimp : 2 * (N : ℝ) * d_uv / r_rad * L / (N : ℝ) = 2 * L * d_uv / r_rad := by
            field_simp [ne_of_gt hN_posR, ne_of_gt hr_rad_pos]
          linarith
        linarith
      have hSep_bound : ∑ ω ∈ Sep, q ω ≤
          (2 * L * d_uv / r_rad) *
            ((∑ ω ∈ Cap, q ω) + (2 * τ_f / S_tot) * (r_geom ^ N / (1 - r_geom ^ N))) := by
        -- Fiberwise over `i : Fin m`.
        have hSep_eq : ∑ ω ∈ Sep, q ω =
            ∑ i : Fin m, (lam i / S_tot) *
              ∑ k ∈ Finset.univ.filter (fun k : Fin N => (i, k) ∈ Sep), g k := by
          have h1 : ∑ ω ∈ Sep, q ω = ∑ ω : Ω, if ω ∈ Sep then q ω else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [h1, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by by_cases h : (i, k) ∈ Sep <;> simp [q, h]
        have hCap_eq : ∑ ω ∈ Cap, q ω =
            ∑ i : Fin m, (lam i / S_tot) *
              ∑ k ∈ Finset.univ.filter (fun k : Fin N => (i, k) ∈ Cap), g k := by
          have h1 : ∑ ω ∈ Cap, q ω = ∑ ω : Ω, if ω ∈ Cap then q ω else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [h1, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by by_cases h : (i, k) ∈ Cap <;> simp [q, h]
        have hfiber : ∀ i : Fin m,
            ∑ k ∈ Finset.univ.filter (fun k : Fin N => (i, k) ∈ Sep), g k ≤
              (2 * L * d_uv / r_rad) *
                ((∑ k ∈ Finset.univ.filter (fun k : Fin N => (i, k) ∈ Cap), g k) +
                  (if u ∈ C i ∨ v ∈ C i then r_geom ^ N / (1 - r_geom ^ N) else 0)) := by
          intro i
          let a_val : ℝ := min (dCore i u) (dCore i v)
          let b_val : ℝ := max (dCore i u) (dCore i v)
          have hab_diff : b_val - a_val ≤ d_uv := by
            have := hdCore_lip i u v huv
            rcases le_total (dCore i u) (dCore i v) with hle | hle
            · simp only [a_val, b_val, min_eq_left hle, max_eq_right hle]
              rw [abs_le] at this; linarith
            · simp only [a_val, b_val, min_eq_right hle, max_eq_left hle]
              rw [abs_le] at this; linarith
          by_cases ha_gt : r_rad < a_val
          · -- Neither `u` nor `v` can be captured at any `k < N`, so `Sep`-fiber is empty!
            have hemp : Finset.univ.filter (fun k : Fin N => (i, k) ∈ Sep) = ∅ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, Sep, cap]
              have hk : ((k.val : ℝ) / (N : ℝ)) * r_rad ≤ r_rad := by
                have h1 : (k.val : ℝ) / (N : ℝ) ≤ 1 :=
                  (div_le_one hN_posR).mpr (by exact_mod_cast le_of_lt k.isLt)
                nlinarith
              have hdu : r_rad < dCore i u := lt_of_lt_of_le ha_gt (min_le_left _ _)
              have hdv : r_rad < dCore i v := lt_of_lt_of_le ha_gt (min_le_right _ _)
              rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith
            rw [hemp, Finset.sum_empty]
            refine mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun k _ => hg_nn k) ?_)
            split_ifs <;> positivity
          · push Not at ha_gt
            have huv_in : u ∈ C i ∨ v ∈ C i := by
              rcases min_cases (dCore i u) (dCore i v) with ⟨hm, _⟩ | ⟨hm, _⟩
              · exact Or.inl (hdCore_mem_C i u (by linarith))
              · exact Or.inr (hdCore_mem_C i v (by linarith))
            rw [if_pos huv_in]
            let ka : ℕ := Nat.ceil ((N : ℝ) * a_val / r_rad)
            let kb : ℕ := ka + w_step
            have hcap_iff_k : ∀ k : Fin N, (i, k) ∈ Cap ↔ ka ≤ k.val := by
              intro k
              simp only [Cap, Finset.mem_filter, Finset.mem_univ, true_and, cap]
              have hiff1 : (dCore i u ≤ ((k.val : ℝ) / (N : ℝ)) * r_rad ∨
                  dCore i v ≤ ((k.val : ℝ) / (N : ℝ)) * r_rad) ↔
                  a_val ≤ ((k.val : ℝ) / (N : ℝ)) * r_rad := min_le_iff.symm
              rw [hiff1]
              have hiff2 : a_val ≤ ((k.val : ℝ) / (N : ℝ)) * r_rad ↔
                  (N : ℝ) * a_val / r_rad ≤ (k.val : ℝ) := by
                rw [div_le_iff₀ hr_rad_pos, div_mul_eq_mul_div, le_div_iff₀ hN_posR]; ring_nf
              rw [hiff2]
              exact Nat.ceil_le.symm
            have hsep_sub_k : Finset.univ.filter (fun k : Fin N => (i, k) ∈ Sep) ⊆
                Finset.univ.filter (fun k : Fin N => ka ≤ k.val ∧ k.val < kb) := by
              intro k hk
              have hsep_k := (Finset.mem_filter.mp hk).2
              have hcap_k : (i, k) ∈ Cap := hSep_sub_Cap hsep_k
              have hka : ka ≤ k.val := (hcap_iff_k k).mp hcap_k
              have hlt_b : ((k.val : ℝ) / (N : ℝ)) * r_rad < b_val := by
                simp only [Sep, Finset.mem_filter, Finset.mem_univ, true_and, cap] at hsep_k
                rcases hsep_k with ⟨_, hnv⟩ | ⟨_, hnu⟩
                · exact lt_of_lt_of_le (not_le.mp hnv) (le_max_right _ _)
                · exact lt_of_lt_of_le (not_le.mp hnu) (le_max_left _ _)
              have hk_lt_real : (k.val : ℝ) < (kb : ℝ) := by
                have h1 : (k.val : ℝ) < (N : ℝ) * b_val / r_rad := by
                  rw [lt_div_iff₀ hr_rad_pos]
                  have := (div_mul_eq_mul_div (k.val : ℝ) (N : ℝ) r_rad)
                  have hmul := mul_lt_mul_of_pos_left hlt_b hN_posR
                  have hsimp : (N : ℝ) * (((k.val : ℝ) / (N : ℝ)) * r_rad) =
                      (k.val : ℝ) * r_rad := by
                    field_simp [ne_of_gt hN_posR]
                  linarith
                have h2 : (N : ℝ) * b_val / r_rad ≤
                    (N : ℝ) * a_val / r_rad + (N : ℝ) * d_uv / r_rad := by
                  rw [← add_div, ← mul_add]
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN_posR))
                    (le_of_lt hr_rad_pos)
                have h3 : (N : ℝ) * a_val / r_rad ≤ (ka : ℝ) := Nat.le_ceil _
                have h4 : (N : ℝ) * d_uv / r_rad < (w_step : ℝ) := by
                  have := Nat.le_ceil ((N : ℝ) * d_uv / r_rad)
                  dsimp only [w_step]; push_cast; linarith
                have h5 : (kb : ℝ) = (ka : ℝ) + (w_step : ℝ) := by dsimp only [kb]; push_cast; rfl
                linarith
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka, by exact_mod_cast hk_lt_real⟩
            have hcap_set_eq : Finset.univ.filter (fun k : Fin N => (i, k) ∈ Cap) =
                Finset.univ.filter (fun k : Fin N => ka ≤ k.val) := by
              ext k; simp [hcap_iff_k k]
            have hwin := fc_geom_window_le hN_pos hr_pos hr_lt1 (Nat.le_add_right ka w_step)
            rw [Nat.add_sub_cancel_left] at hwin
            calc ∑ k ∈ Finset.univ.filter (fun k : Fin N => (i, k) ∈ Sep), g k
                ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N => ka ≤ k.val ∧ k.val < kb), g k :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsep_sub_k (fun k _ _ => hg_nn k)
              _ ≤ (1 - r_geom ^ w_step) *
                    ((∑ k ∈ Finset.univ.filter (fun k : Fin N => ka ≤ k.val), g k) +
                      r_geom ^ N / (1 - r_geom ^ N)) := hwin
              _ ≤ (2 * L * d_uv / r_rad) *
                    ((∑ k ∈ Finset.univ.filter (fun k : Fin N => (i, k) ∈ Cap), g k) +
                      r_geom ^ N / (1 - r_geom ^ N)) := by
                  rw [← hcap_set_eq]
                  exact mul_le_mul_of_nonneg_right h1m_rw
                    (add_nonneg (Finset.sum_nonneg fun k _ => hg_nn k) (by positivity))
        -- Sum `hfiber` over `i : Fin m`.
        have hov_uv : ∑ i : Fin m, (lam i / S_tot) * (if u ∈ C i ∨ v ∈ C i then 1 else 0) ≤
            2 * τ_f / S_tot := by
          have h1 : ∀ i : Fin m, (if u ∈ C i ∨ v ∈ C i then (1 : ℝ) else 0) ≤
              (if u ∈ C i then 1 else 0) + (if v ∈ C i then 1 else 0) := by
            intro i; split_ifs <;> norm_num; tauto
          calc ∑ i : Fin m, (lam i / S_tot) * (if u ∈ C i ∨ v ∈ C i then (1 : ℝ) else 0)
              ≤ ∑ i : Fin m, (lam i / S_tot) * ((if u ∈ C i then 1 else 0) +
                  (if v ∈ C i then 1 else 0)) :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left (h1 i) (div_nonneg (hlam_nn i) (le_of_lt hS_pos))
            _ = (∑ i ∈ Finset.univ.filter (fun i : Fin m => u ∈ C i), lam i) / S_tot +
                (∑ i ∈ Finset.univ.filter (fun i : Fin m => v ∈ C i), lam i) / S_tot := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_div]
                congr 1 <;> refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
            _ ≤ τ_f / S_tot + τ_f / S_tot :=
                add_le_add (div_le_div_of_nonneg_right (hC_ov u) (le_of_lt hS_pos))
                  (div_le_div_of_nonneg_right (hC_ov v) (le_of_lt hS_pos))
            _ = 2 * τ_f / S_tot := by ring
        rw [hSep_eq, hCap_eq]
        calc ∑ i : Fin m, (lam i / S_tot) *
              ∑ k ∈ Finset.univ.filter (fun k : Fin N => (i, k) ∈ Sep), g k
            ≤ ∑ i : Fin m, (lam i / S_tot) * ((2 * L * d_uv / r_rad) *
                ((∑ k ∈ Finset.univ.filter (fun k : Fin N => (i, k) ∈ Cap), g k) +
                  (if u ∈ C i ∨ v ∈ C i then r_geom ^ N / (1 - r_geom ^ N) else 0))) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hfiber i) (div_nonneg (hlam_nn i) (le_of_lt hS_pos))
          _ = (2 * L * d_uv / r_rad) *
                ((∑ i : Fin m, (lam i / S_tot) *
                    ∑ k ∈ Finset.univ.filter (fun k : Fin N => (i, k) ∈ Cap), g k) +
                  (∑ i : Fin m, (lam i / S_tot) *
                    (if u ∈ C i ∨ v ∈ C i then (1 : ℝ) else 0)) *
                    (r_geom ^ N / (1 - r_geom ^ N))) := by
              rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          _ ≤ (2 * L * d_uv / r_rad) *
                ((∑ i : Fin m, (lam i / S_tot) *
                    ∑ k ∈ Finset.univ.filter (fun k : Fin N => (i, k) ∈ Cap), g k) +
                  (2 * τ_f / S_tot) * (r_geom ^ N / (1 - r_geom ^ N))) := by
              refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
                (mul_le_mul_of_nonneg_right hov_uv (by positivity))) (by positivity)
      -- Divide by `Pr[Cap] ≥ 1 / S_tot`.
      have hratio_le : (∑ ω ∈ Sep, q ω) / (∑ ω ∈ Cap, q ω) ≤ 4 * L * d_uv / r_rad := by
        have htail_fac : (2 * τ_f / S_tot) * (r_geom ^ N / (1 - r_geom ^ N)) ≤ ∑ ω ∈ Cap, q ω := by
          have hnum : (2 * τ_f) * (r_geom ^ N / (1 - r_geom ^ N)) ≤ 1 := by
            rw [← mul_div_assoc, show (2 * τ_f) * r_geom ^ N = 1 / 2 by
              rw [hrN_val]; field_simp [show τ_f ≠ 0 by linarith]; norm_num,
              div_le_one hden_pos]
            linarith
          have h2 : (2 * τ_f / S_tot) * (r_geom ^ N / (1 - r_geom ^ N)) =
              (2 * τ_f * (r_geom ^ N / (1 - r_geom ^ N))) * (1 / S_tot) := by ring
          rw [h2]
          calc (2 * τ_f * (r_geom ^ N / (1 - r_geom ^ N))) * (1 / S_tot)
              ≤ 1 * (1 / S_tot) := mul_le_mul_of_nonneg_right hnum (by positivity)
            _ = 1 / S_tot := one_mul _
            _ ≤ ∑ ω ∈ Cap, q ω := hCap_ge
        rw [div_le_iff₀ hCap_pos]
        calc ∑ ω ∈ Sep, q ω
            ≤ (2 * L * d_uv / r_rad) * ((∑ ω ∈ Cap, q ω) + (∑ ω ∈ Cap, q ω)) :=
              hSep_bound.trans
                (mul_le_mul_of_nonneg_left (add_le_add le_rfl htail_fac) (by positivity))
          _ = (4 * L * d_uv / r_rad) * ∑ ω ∈ Cap, q ω := by ring
      have heps_le : eps_tail ≤ (β / Δ) * d_uv / 4 := by
        dsimp only [eps_tail]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd_ge_min (div_nonneg (le_of_lt hβ_pos) (le_of_lt hΔ)))
          (by norm_num)
      have h4L_eq : 4 * L * d_uv / r_rad = (4 * ρ * L / Δ) * d_uv := by
        dsimp only [r_rad]; field_simp [ne_of_gt hΔ, show ρ ≠ 0 by linarith]
      have htot : (∑ σ ∈ HitSep, P_T σ) + (∑ σ ∈ Uncap, P_T σ) ≤ (β / Δ) * d_uv := by
        have h1 : (∑ σ ∈ HitSep, P_T σ) ≤ 4 * L * d_uv / r_rad := hHit_le.trans hratio_le
        rw [h4L_eq] at h1
        have h2 : (4 * ρ * L / Δ) * d_uv = (β / Δ) * d_uv / 4 := by
          dsimp only [β, L]; ring
        linarith
      calc ∑ σ ∈ Finset.univ.filter (fun σ : Fin T → Ω => partRaw σ u ≠ partRaw σ v), P_T σ
          ≤ ∑ σ ∈ HitSep ∪ Uncap, P_T σ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ev (fun σ _ _ => hPT_nn σ)
        _ ≤ (∑ σ ∈ HitSep, P_T σ) + (∑ σ ∈ Uncap, P_T σ) := by
            have hiu := Finset.sum_union_inter (s₁ := HitSep) (s₂ := Uncap) (f := P_T)
            have hnn : 0 ≤ ∑ σ ∈ HitSep ∩ Uncap, P_T σ := Finset.sum_nonneg fun σ _ => hPT_nn σ
            linarith
        _ ≤ (β / Δ) * d_uv := htot
  -- Reindex `(Fin T → Ω)` to `Fin M` and `(Fin T × Fin m) ⊕ Fin n` to `Fin K`.
  let eM := Fintype.equivFin (Fin T → Ω)
  let eK := Fintype.equivFin ((Fin T × Fin m) ⊕ Fin n)
  refine ⟨Fintype.card (Fin T → Ω), Fintype.card ((Fin T × Fin m) ⊕ Fin n),
    fun j => P_T (eM.symm j),
    fun j v => eK (partRaw (eM.symm j) v),
    fun j => hPT_nn (eM.symm j), ?_, ?_, ?_⟩
  · rw [Fintype.sum_equiv eM.symm _ P_T (fun _ => rfl)]; exact hPT_sum
  · intro j u v heq
    exact hpart_diam (eM.symm j) u v (eK.injective heq)
  · intro u v huv
    have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j => eK (partRaw (eM.symm j) u) ≠
        eK (partRaw (eM.symm j) v)), P_T (eM.symm j) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin T → Ω => partRaw σ u ≠ partRaw σ v), P_T σ := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Fintype.sum_equiv eM.symm _ _ fun j => ?_
      simp [eK.injective.ne_iff]
    rw [hsum_eq]
    exact hpart_sep u v huv

end FracCoverToSepDecomp

end Formalgo.Algorithms.DirectedSpectralCuts.Math

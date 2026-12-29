import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallEntropy
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Transfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Optimization
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Cut

set_option linter.all false

/-!
# Special Graph Classes: Ball Entropy, Separators, and Spectral Cut Guarantees

Concrete graph-class theorems combining the ball-entropy profile `Ξ_π(Γ)`, reweighted
second eigenvalues `λ₂*(Γ, μ)`, unbalanced-to-balanced spectral transfer, and the
near-linear directed spectral cut specification `DirectedCutInput.accepts`:

1. **Ball-entropy bounds for concrete graph families**: average-degree / edge-density
   bounds under uniform measure (`ballEntropyProfile_uniform_le_of_edgeBound`), the
   universal uniform `O(log n / log log n)` bound (`ballEntropyProfile_uniform_logLog`),
   and polynomial ball-growth bounds (`ballEntropyProfile_le_of_polyBallGrowth`).
2. **Vertex separators to `λ₂*`**: greedy component bipartition
   (`exists_partition_of_component_separator`) and explicit test-vector bounds yielding
   `λ₂*(Γ, μ) ≤ (s / β) · M` for balanced separators (`lambda2Star_le_of_balancedSeparator`)
   and unconditional `λ₂*(Γ, μ) ≤ 12 s M` for `2/3`-component separators
   (`lambda2Star_le_of_componentSeparator`).
3. **Forests and trees (from scratch from `SimpleGraph.IsAcyclic`)**: degree-sum bound
   (`forest_sum_deg_le`), weighted centroid existence (`forest_exists_centroid_separator`),
   eigenvalue bound (`forest_lambda2Star_le`), constant ball entropy
   (`forest_ballEntropy_le`), and balanced `O(√n)` vertex separators
   (`accepts_forest_separator`).
4. **Hereditary-small-separator sparse graphs** (`accepts_hereditarySeparator_sparse`),
   covering bounded-treewidth, outerplanar, and series-parallel graphs.
5. **Planar and bounded orientable genus `g` graphs** (`accepts_boundedGenus_separator`,
   `accepts_planar_separator`), yielding `O(√(g n))` vertex separators with no `log n`
   factor and no genus parameter supplied to the algorithm.
6. **`K_h`-minor-free graphs** (`accepts_minorFree_separator`,
   `accepts_minorFree_separator_simplified`), yielding `O(h log h √n)` vertex separators.
7. **General uniform-measure and polynomial ball-growth graphs**
   (`accepts_uniform_logLog`, `accepts_polyBallGrowth`).
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-! ## Basic Structural Helpers -/

/-- On a bidirected realization `G` of a simple graph `Γ`, the vertex-capacitated
shadow graph coincides with `Γ`. -/
theorem shadowGraph_vertexCapacities_bidirected {n m : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ) (π : ProbMeasure n) :
    shadowGraph G (vertexCapacities G π) = Γ := by
  ext u v
  rw [shadowGraph_vertexCapacities_adj]
  constructor
  · rintro ⟨_, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩
    · exact hbi.adj_of_arc e
    · exact (hbi.adj_of_arc e).symm
  · intro huv
    exact ⟨huv.ne, Or.inl (hbi.exists_arc u v huv)⟩

/-- Convert a uniform-measure directed vertex expansion bound into an out-boundary
cardinality bound. -/
theorem min_outBoundary_card_le_of_directedVertexExpansion {n m : ℕ} {G : Digraph n m}
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (S : Finset (Fin n)) {B : ℝ} (hB : directedVertexExpansion G π S ≤ B)
    (hbal : 0 < min (π.measure S) (π.measure Sᶜ)) :
    min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ (n : ℝ) * B := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast π.pos_n
  have hmeas_card : ∀ T : Finset (Fin n), π.measure T = (T.card : ℝ) / (n : ℝ) := by
    intro T
    unfold ProbMeasure.measure
    calc
      ∑ v ∈ T, π v = ∑ _v ∈ T, (1 / (n : ℝ)) := Finset.sum_congr rfl (fun v _ => hπ v)
      _ = (T.card : ℝ) * (1 / (n : ℝ)) := by simp
      _ = (T.card : ℝ) / (n : ℝ) := by ring
  have hmin_le_one : min (π.measure S) (π.measure Sᶜ) ≤ 1 :=
    (min_le_left _ _).trans (π.measure_le_one S)
  have hexp_mul :
      min (π.measure (G.outBoundary S)) (π.measure (G.outBoundary Sᶜ)) ≤
        B * min (π.measure S) (π.measure Sᶜ) :=
    (div_le_iff₀ hbal).mp hB
  have hB_nn : 0 ≤ B := (expansion_nonneg G π (vertexCapacities G π) S).trans
    ((expansion_vertexCapacities G π S).symm ▸ hB)
  have hmin_meas : min (π.measure (G.outBoundary S)) (π.measure (G.outBoundary Sᶜ)) ≤ B :=
    hexp_mul.trans (mul_le_of_le_one_right hB_nn hmin_le_one)
  rw [hmeas_card (G.outBoundary S), hmeas_card (G.outBoundary Sᶜ),
    min_div_div_right (le_of_lt hn_pos), div_le_iff₀ hn_pos] at hmin_meas
  linarith

private theorem uniform_le_half {n : ℕ} {π : ProbMeasure n} (hn : 2 ≤ n)
    (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) (v : Fin n) :
    π v ≤ 1 / 2 := by
  rw [hπ v]
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (by norm_num) h2

/-! ## Ball-Entropy Bounds for Concrete Graph Families -/

/-- Shannon entropy of the uniform distribution on `Fin n` equals `ln n`. -/
theorem shannonEntropy_uniform {n : ℕ} {π : ProbMeasure n}
    (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    shannonEntropy π = Real.log (n : ℝ) := by
  unfold shannonEntropy
  have hsum : ∑ v : Fin n, π v * Real.log (π v) = -Real.log (n : ℝ) := by
    calc
      ∑ v : Fin n, π v * Real.log (π v)
          = ∑ v : Fin n, π v * (-Real.log (n : ℝ)) := by
            apply Finset.sum_congr rfl
            intro v _
            rw [hπ v, one_div, Real.log_inv]
      _ = (∑ v : Fin n, π v) * (-Real.log (n : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = -Real.log (n : ℝ) := by rw [π.sum_eq_one, one_mul]
  linarith

/-- Ball-entropy profile under uniform measure for any graph with average degree at most
`2 d` (equivalently `∑_v deg_Γ(v) ≤ 2 d n`):
`Ξ_π(Γ) ≤ 1 / 2 + ln 2 + ln(1 + 2 d)`. -/
theorem ballEntropyProfile_uniform_le_of_edgeBound {n : ℕ} {π : ProbMeasure n}
    (hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (Γ : SimpleGraph (Fin n)) {d : ℝ} (_hd : 0 ≤ d)
    (hedge : (∑ v : Fin n, (deg Γ v : ℝ)) ≤ 2 * d * (n : ℝ)) :
    ballEntropyProfile π Γ ≤ 1 / 2 + Real.log 2 + Real.log (1 + 2 * d) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have havg : ∑ v : Fin n, π v * (deg Γ v : ℝ) ≤ 2 * d := by
    have heq : ∑ v : Fin n, π v * (deg Γ v : ℝ) = (∑ v : Fin n, (deg Γ v : ℝ)) / (n : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      rw [hπ v]
      ring
    rw [heq, div_le_iff₀ hn_pos]
    exact hedge
  have havg_nn : 0 ≤ ∑ v : Fin n, π v * (deg Γ v : ℝ) :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (Nat.cast_nonneg _))
  have hlog : Real.log (1 + ∑ v : Fin n, π v * (deg Γ v : ℝ)) ≤ Real.log (1 + 2 * d) :=
    Real.log_le_log (by linarith) (by linarith)
  linarith [ballEntropyProfile_le_log_avgDeg π Γ]

/-- Simplified edge-density ball-entropy bound under uniform measure:
`Ξ_π(Γ) ≤ 2 + ln(1 + 2 d)`. -/
theorem ballEntropyProfile_uniform_le_two_add_log {n : ℕ} {π : ProbMeasure n}
    (hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (Γ : SimpleGraph (Fin n)) {d : ℝ} (hd : 0 ≤ d)
    (hedge : (∑ v : Fin n, (deg Γ v : ℝ)) ≤ 2 * d * (n : ℝ)) :
    ballEntropyProfile π Γ ≤ 2 + Real.log (1 + 2 * d) := by
  have h1 := ballEntropyProfile_uniform_le_of_edgeBound hn hπ Γ hd hedge
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  linarith

/-- Universal uniform-measure ball-entropy bound:
`Ξ_π(Γ) ≤ 3 (1 + ln n) / ln(2 + ln n)` for any graph `Γ` on `n ≥ 2` vertices. -/
theorem ballEntropyProfile_uniform_logLog {n : ℕ} {π : ProbMeasure n}
    (_hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile π Γ ≤ 3 * (1 + Real.log (n : ℝ)) / Real.log (2 + Real.log (n : ℝ)) := by
  have h := ballEntropyProfile_le_entropy π Γ
  rwa [shannonEntropy_uniform hπ] at h

/-- Polynomial ball-growth bound: if `π(B_Γ(v, r)) ≤ C r^D π(v)` for all `r ≥ 1` and
`v : Fin n` (with `C ≥ 1`, `D ≥ 1`), then `Ξ_π(Γ) ≤ ln C + 3 D`. -/
theorem ballEntropyProfile_le_of_polyBallGrowth {n : ℕ} (π : ProbMeasure n)
    (Γ : SimpleGraph (Fin n)) {C : ℝ} {D : ℕ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hgrow : ∀ r : ℕ, 1 ≤ r → ∀ v : Fin n, π.measure (ball Γ v r) ≤ C * (r : ℝ) ^ D * π v) :
    ballEntropyProfile π Γ ≤ Real.log C + 3 * (D : ℝ) :=
  ballEntropyProfile_le_polyGrowth π Γ hC hD (hgrow D hD)

/-! ## From Vertex Separators to `lambda2Star` -/

open Classical in
/-- Vertex set of a connected component `c` of the induced subgraph `Γ - Z`. -/
noncomputable def compVerts {k : ℕ} (Γ : SimpleGraph (Fin k)) (Z : Finset (Fin k))
    (c : (Γ.induce {v : Fin k | v ∉ Z}).ConnectedComponent) : Finset (Fin k) :=
  Finset.univ.filter (fun v =>
    ∃ hv : v ∉ Z, (Γ.induce {x : Fin k | x ∉ Z}).connectedComponentMk ⟨v, hv⟩ = c)

/-- A `(s, β)`-balanced vertex separator `(A, Z, B)` of `(Γ, μ)`: disjoint sets covering
`Fin k` with no edges of `Γ` between `A` and `B`, separator size `|Z| ≤ s`, and
`β ≤ μ(A)`, `β ≤ μ(B)`. -/
def HasBalancedSeparator {k : ℕ} (Γ : SimpleGraph (Fin k)) (μ : ProbMeasure k)
    (s β : ℝ) : Prop :=
  ∃ A Z B : Finset (Fin k),
    Disjoint A B ∧ Disjoint A Z ∧ Disjoint B Z ∧
    A ∪ Z ∪ B = Finset.univ ∧
    (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
    (Z.card : ℝ) ≤ s ∧ β ≤ μ.measure A ∧ β ≤ μ.measure B

/-- A `(s, θ)`-component separator of `(Γ, μ)`: a vertex set `Z` of size `|Z| ≤ s` such
that every connected component of `Γ - Z` has `μ`-measure at most `θ`. -/
def HasComponentSeparator {k : ℕ} (Γ : SimpleGraph (Fin k)) (μ : ProbMeasure k)
    (s θ : ℝ) : Prop :=
  ∃ Z : Finset (Fin k),
    (Z.card : ℝ) ≤ s ∧
    ∀ c : (Γ.induce {v : Fin k | v ∉ Z}).ConnectedComponent,
      μ.measure (compVerts Γ Z c) ≤ θ

/-- Greedy bipartition of nonnegative weights: if `∑_{x ∈ S} w(x) ≥ 5/6` and every item
satisfies `0 ≤ w(x) ≤ 2/3`, then `S` can be partitioned into `P` and `S \ P` each having
weight at least `1/6`. -/
private theorem exists_balanced_subset_of_weights {α : Type*} [DecidableEq α]
    (w : α → ℝ) (S : Finset α)
    (hsum : 5 / 6 ≤ ∑ x ∈ S, w x) (hmax : ∀ x ∈ S, w x ≤ 2 / 3) :
    ∃ P : Finset α, P ⊆ S ∧
      1 / 6 ≤ ∑ x ∈ P, w x ∧ 1 / 6 ≤ ∑ x ∈ S \ P, w x := by
  by_cases hbig : ∃ x ∈ S, 1 / 6 ≤ w x
  · obtain ⟨x, hxS, hwx⟩ := hbig
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hxS, by simpa using hwx, ?_⟩
    have hsplit : ∑ y ∈ S, w y = w x + ∑ y ∈ S \ {x}, w y := by
      have hdisj : Disjoint ({x} : Finset α) (S \ {x}) := Finset.disjoint_sdiff
      have hunion : {x} ∪ (S \ {x}) = S :=
        Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxS)
      calc
        ∑ y ∈ S, w y = ∑ y ∈ {x} ∪ (S \ {x}), w y := by rw [hunion]
        _ = (∑ y ∈ ({x} : Finset α), w y) + ∑ y ∈ S \ {x}, w y := Finset.sum_union hdisj
        _ = w x + ∑ y ∈ S \ {x}, w y := by simp
    linarith [hmax x hxS]
  · push Not at hbig
    -- Pick a minimum-cardinality subset `P ⊆ S` with weight at least `1/6`.
    let Cand : Finset (Finset α) := S.powerset.filter (fun P => 1 / 6 ≤ ∑ x ∈ P, w x)
    have hCand_ne : Cand.Nonempty :=
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, by linarith⟩⟩
    obtain ⟨P, hPCand, hPmin⟩ := Finset.exists_min_image Cand Finset.card hCand_ne
    have hPsub : P ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hPCand).1
    have hPge : 1 / 6 ≤ ∑ x ∈ P, w x := (Finset.mem_filter.mp hPCand).2
    have hPne : P.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.sum_empty] at hPge
      linarith
    obtain ⟨x, hxP⟩ := hPne
    have hlt_erase : ∑ y ∈ P.erase x, w y < 1 / 6 := by
      by_contra hge
      push Not at hge
      have herase_mem : P.erase x ∈ Cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x P).trans hPsub), hge⟩
      have hcard_le := hPmin (P.erase x) herase_mem
      have hcard_lt : (P.erase x).card < P.card := Finset.card_erase_lt_of_mem hxP
      omega
    have hPsum : ∑ y ∈ P, w y = ∑ y ∈ P.erase x, w y + w x := by
      rw [add_comm, Finset.add_sum_erase _ _ hxP]
    have hP_lt : ∑ y ∈ P, w y < 1 / 3 := by
      linarith [hbig x (hPsub hxP)]
    have hsplit : ∑ y ∈ S, w y = (∑ y ∈ P, w y) + ∑ y ∈ S \ P, w y := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPsub]
    exact ⟨P, hPsub, hPge, by linarith⟩

/-- Greedy component grouping: if `Z ⊆ Fin k` has `μ(Z) ≤ 1/6` and every connected
component of `Γ - Z` has `μ`-mass at most `2/3`, then grouping components yields a
partition `(A, Z, B)` with no edges between `A` and `B` and `1/6 ≤ μ(A)`, `1/6 ≤ μ(B)`. -/
theorem exists_partition_of_component_separator {k : ℕ} (Γ : SimpleGraph (Fin k))
    (μ : ProbMeasure k) (Z : Finset (Fin k))
    (hZ : μ.measure Z ≤ 1 / 6)
    (hcomp : ∀ c : (Γ.induce {v : Fin k | v ∉ Z}).ConnectedComponent,
      μ.measure (compVerts Γ Z c) ≤ 2 / 3) :
    ∃ A B : Finset (Fin k),
      Disjoint A B ∧ Disjoint A Z ∧ Disjoint B Z ∧
      A ∪ Z ∪ B = Finset.univ ∧
      (∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v) ∧
      1 / 6 ≤ μ.measure A ∧ 1 / 6 ≤ μ.measure B := by
  classical
  let H := Γ.induce {v : Fin k | v ∉ Z}
  let fComp : {v : Fin k // v ∉ Z} → H.ConnectedComponent := H.connectedComponentMk
  let comps : Finset H.ConnectedComponent := Finset.univ.image fComp
  have hdisj_comps : ∀ c₁ c₂ : H.ConnectedComponent, c₁ ≠ c₂ →
      Disjoint (compVerts Γ Z c₁) (compVerts Γ Z c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨hvZ, hc₁⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨_, hc₂⟩ := (Finset.mem_filter.mp hv₂).2
    exact hne (hc₁.symm.trans hc₂)
  have hbiUnion_all : comps.biUnion (compVerts Γ Z) = Zᶜ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_compl, compVerts, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, hvZ, _⟩
      exact hvZ
    · intro hvZ
      refine ⟨fComp ⟨v, hvZ⟩, Finset.mem_image_of_mem fComp (Finset.mem_univ _), hvZ, rfl⟩
  have hsum_comps : ∑ c ∈ comps, μ.measure (compVerts Γ Z c) = μ.measure Zᶜ := by
    unfold ProbMeasure.measure
    rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hne => hdisj_comps c₁ c₂ hne), hbiUnion_all]
  have hsum_ge : 5 / 6 ≤ ∑ c ∈ comps, μ.measure (compVerts Γ Z c) := by
    rw [hsum_comps, μ.measure_compl Z]
    linarith
  obtain ⟨P, hPsub, hPge, hQge⟩ := exists_balanced_subset_of_weights
    (fun c => μ.measure (compVerts Γ Z c))
    comps hsum_ge (fun c _ => hcomp c)
  let Q : Finset H.ConnectedComponent := comps \ P
  let A : Finset (Fin k) := P.biUnion (compVerts Γ Z)
  let B : Finset (Fin k) := Q.biUnion (compVerts Γ Z)
  have hA_meas : μ.measure A = ∑ c ∈ P, μ.measure (compVerts Γ Z c) := by
    unfold ProbMeasure.measure A
    exact Finset.sum_biUnion (fun c₁ _ c₂ _ hne => hdisj_comps c₁ c₂ hne)
  have hB_meas : μ.measure B = ∑ c ∈ Q, μ.measure (compVerts Γ Z c) := by
    unfold ProbMeasure.measure B
    exact Finset.sum_biUnion (fun c₁ _ c₂ _ hne => hdisj_comps c₁ c₂ hne)
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, by linarith, by linarith⟩
  · rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨c₁, hc₁P, hvc₁⟩ := Finset.mem_biUnion.mp hvA
    obtain ⟨c₂, hc₂Q, hvc₂⟩ := Finset.mem_biUnion.mp hvB
    have hne : c₁ ≠ c₂ := by
      intro heq
      subst heq
      exact (Finset.mem_sdiff.mp hc₂Q).2 hc₁P
    exact Finset.disjoint_left.mp (hdisj_comps c₁ c₂ hne) hvc₁ hvc₂
  · rw [Finset.disjoint_left]
    intro v hvA hvZ
    obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hvA
    exact (Finset.mem_filter.mp hvc).2.1 hvZ
  · rw [Finset.disjoint_left]
    intro v hvB hvZ
    obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hvB
    exact (Finset.mem_filter.mp hvc).2.1 hvZ
  · ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hvZ : v ∈ Z
    · exact Or.inl (Or.inr hvZ)
    · let c := fComp ⟨v, hvZ⟩
      have hc_mem : c ∈ comps := Finset.mem_image_of_mem fComp (Finset.mem_univ _)
      have hvc : v ∈ compVerts Γ Z c := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvZ, rfl⟩
      by_cases hcP : c ∈ P
      · exact Or.inl (Or.inl (Finset.mem_biUnion.mpr ⟨c, hcP, hvc⟩))
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hc_mem, hcP⟩, hvc⟩)
  · intro u huA v hvB huv
    obtain ⟨c₁, hc₁P, huc₁⟩ := Finset.mem_biUnion.mp huA
    obtain ⟨c₂, hc₂Q, hvc₂⟩ := Finset.mem_biUnion.mp hvB
    obtain ⟨huZ, hcu⟩ := (Finset.mem_filter.mp huc₁).2
    obtain ⟨hvZ, hcv⟩ := (Finset.mem_filter.mp hvc₂).2
    have hadjH : H.Adj ⟨u, huZ⟩ ⟨v, hvZ⟩ := huv
    have heq_c : c₁ = c₂ := by
      rw [← hcu, ← hcv]
      exact SimpleGraph.ConnectedComponent.sound hadjH.reachable
    subst heq_c
    exact (Finset.mem_sdiff.mp hc₂Q).2 hc₁P

/-- `lambda2Star` is always nonnegative. -/
theorem lambda2Star_nonneg {k : ℕ} (Γ : SimpleGraph (Fin k)) (μ : ProbMeasure k) :
    0 ≤ lambda2Star Γ μ := by
  unfold lambda2Star
  by_cases hne : { r : ℝ | ∃ f : Fin k → Fin k → ℝ,
      IsUnitEmbedding μ f ∧ r = supDirichletEnergy Γ μ f }.Nonempty
  · refine le_csInf hne ?_
    rintro r ⟨f, _, rfl⟩
    exact le_csSup (supDirichletEnergy_set_bddAbove Γ μ f)
      ⟨fun _ _ => 0, zero_mem_admissibleWeights Γ μ, by simp [dirichletEnergy]⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Universal upper bound `λ₂*(Γ, μ) ≤ 2` for every graph `Γ` and probability measure `μ`. -/
theorem lambda2Star_le_two {k : ℕ} (Γ : SimpleGraph (Fin k)) (μ : ProbMeasure k) :
    lambda2Star Γ μ ≤ 2 := by
  by_cases hk2 : 2 ≤ k
  · let v0 : Fin k := ⟨0, by omega⟩
    let v1 : Fin k := ⟨1, by omega⟩
    have hv01 : v0 ≠ v1 := by
      intro h
      have := congrArg Fin.val h
      simp [v0, v1] at this
    have hp : 0 < μ.measure ({v0} : Finset (Fin k)) :=
      μ.measure_pos_of_nonempty (Finset.singleton_nonempty v0)
    have hq : 0 < μ.measure (({v0} : Finset (Fin k))ᶜ) :=
      μ.measure_pos_of_nonempty ⟨v1, Finset.mem_compl.mpr (by simp [hv01.symm])⟩
    have hf0 : IsUnitEmbedding μ (cutIndicator μ {v0}) := by
      refine ⟨isCentred_embed1D μ _ (cutIndicator1D_centred μ {v0} hp hq), ?_⟩
      rw [cutIndicator, normSq_embed1D]
      exact cutIndicator1D_normSq μ {v0} hp hq
    have hbdd : BddBelow { r : ℝ | ∃ f : Fin k → Fin k → ℝ,
        IsUnitEmbedding μ f ∧ r = supDirichletEnergy Γ μ f } := by
      refine ⟨0, ?_⟩
      rintro r ⟨f, _, rfl⟩
      exact le_csSup (supDirichletEnergy_set_bddAbove Γ μ f)
        ⟨fun _ _ => 0, zero_mem_admissibleWeights Γ μ, by simp [dirichletEnergy]⟩
    have hle_sup : lambda2Star Γ μ ≤ supDirichletEnergy Γ μ (cutIndicator μ {v0}) :=
      csInf_le hbdd ⟨cutIndicator μ {v0}, hf0, rfl⟩
    have hsup_le : supDirichletEnergy Γ μ (cutIndicator μ {v0}) ≤ 2 := by
      apply csSup_le (supDirichletEnergy_set_nonempty Γ μ _)
      rintro r ⟨w, hw, rfl⟩
      have hbound := supDirichletEnergy_set_bddAbove Γ μ (cutIndicator μ {v0})
      -- Directly bound `dirichletEnergy w f ≤ 2 * normSq μ f = 2`.
      have hsq : ∀ u v : Fin k,
          sqDist (cutIndicator μ {v0}) u v ≤
            2 * vecNormSq (cutIndicator μ {v0} u) + 2 * vecNormSq (cutIndicator μ {v0} v) := by
        intro u v
        unfold sqDist vecNormSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        nlinarith [sq_nonneg (cutIndicator μ {v0} u j + cutIndicator μ {v0} v j)]
      have h1 : ∑ u : Fin k, ∑ v : Fin k, w u v * sqDist (cutIndicator μ {v0}) u v ≤
          ∑ u : Fin k, ∑ v : Fin k, w u v *
            (2 * vecNormSq (cutIndicator μ {v0} u) + 2 * vecNormSq (cutIndicator μ {v0} v)) :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ =>
          mul_le_mul_of_nonneg_left (hsq u v) (hw.nonneg u v)))
      have h2 : ∑ u : Fin k, ∑ v : Fin k, w u v *
          (2 * vecNormSq (cutIndicator μ {v0} u) + 2 * vecNormSq (cutIndicator μ {v0} v)) =
          2 * (∑ u : Fin k, (∑ v : Fin k, w u v) * vecNormSq (cutIndicator μ {v0} u)) +
            2 * (∑ v : Fin k, (∑ u : Fin k, w u v) * vecNormSq (cutIndicator μ {v0} v)) := by
        have hsplit : ∀ u : Fin k,
            ∑ v : Fin k, w u v *
              (2 * vecNormSq (cutIndicator μ {v0} u) + 2 * vecNormSq (cutIndicator μ {v0} v)) =
              (∑ v : Fin k, w u v) * (2 * vecNormSq (cutIndicator μ {v0} u)) +
                ∑ v : Fin k, w u v * (2 * vecNormSq (cutIndicator μ {v0} v)) := by
          intro u
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun u v => w u v * (2 * vecNormSq (cutIndicator μ {v0} v)))]
        simp_rw [← Finset.sum_mul]
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro u _; ring
        · apply Finset.sum_congr rfl; intro v _; ring
      have hdegL : ∑ u : Fin k, (∑ v : Fin k, w u v) * vecNormSq (cutIndicator μ {v0} u) ≤ 1 := by
        rw [← hf0.2]
        unfold normSq
        apply Finset.sum_le_sum
        intro u _
        have hsym : ∑ v : Fin k, w u v = ∑ v : Fin k, w v u :=
          Finset.sum_congr rfl (fun v _ => hw.symm u v)
        rw [hsym]
        exact mul_le_mul_of_nonneg_right (hw.deg_le u) (vecNormSq_nonneg _)
      have hdegR : ∑ v : Fin k, (∑ u : Fin k, w u v) * vecNormSq (cutIndicator μ {v0} v) ≤ 1 := by
        rw [← hf0.2]
        unfold normSq
        apply Finset.sum_le_sum
        intro v _
        exact mul_le_mul_of_nonneg_right (hw.deg_le v) (vecNormSq_nonneg _)
      unfold dirichletEnergy
      linarith
    exact hle_sup.trans hsup_le
  · -- When `k ≤ 1`, `k = 1`, so no centred unit embedding exists and `sInf ∅ = 0 ≤ 2`.
    have hk1 : k = 1 := by have := μ.pos_n; omega
    subst hk1
    have hemp : { r : ℝ | ∃ f : Fin 1 → Fin 1 → ℝ,
        IsUnitEmbedding μ f ∧ r = supDirichletEnergy Γ μ f } = ∅ := by
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro f hf _
      have hc0 := hf.1 0
      simp only [Fin.sum_univ_one] at hc0
      have hf00 : f 0 0 = 0 := (mul_eq_zero.mp hc0).resolve_left (ne_of_gt (μ.pos 0))
      have hn0 := hf.2
      simp only [normSq, vecNormSq, Fin.sum_univ_one, hf00] at hn0
      norm_num at hn0
    unfold lambda2Star
    rw [hemp, Real.sInf_empty]
    norm_num

/-- Sharp test-vector bound from a balanced vertex separator: if `(Γ, μ)` has a
`(s, β)`-balanced separator (`0 < β`) and `∀ v, μ v ≤ M`, then
`λ₂*(Γ, μ) ≤ (s / β) · M`. -/
theorem lambda2Star_le_of_balancedSeparator {k : ℕ} (Γ : SimpleGraph (Fin k))
    (μ : ProbMeasure k) {s β M : ℝ} (hβ : 0 < β)
    (hsep : HasBalancedSeparator Γ μ s β) (hM : ∀ v : Fin k, μ v ≤ M) :
    lambda2Star Γ μ ≤ (s / β) * M := by
  classical
  obtain ⟨A, Z, B, hAB, hAZ, hBZ, huniv, hnoedge, hZcard, hAβ, hBβ⟩ := hsep
  set p := μ.measure A
  set q := μ.measure B
  have hp : 0 < p := lt_of_lt_of_le hβ hAβ
  have hq : 0 < q := lt_of_lt_of_le hβ hBβ
  have hM_nn : 0 ≤ M := le_trans (le_of_lt (μ.pos ⟨0, μ.pos_n⟩)) (hM ⟨0, μ.pos_n⟩)
  -- Explicit 1D centred test vector: `1/p` on `A`, `-1/q` on `B`, `0` on `Z`.
  let g : Fin k → ℝ := fun v => if v ∈ A then 1 / p else if v ∈ B then -(1 / q) else 0
  have hmem_tri : ∀ v : Fin k, v ∈ A ∨ v ∈ Z ∨ v ∈ B := by
    intro v
    have hv : v ∈ A ∪ Z ∪ B := by rw [huniv]; exact Finset.mem_univ v
    simp only [Finset.mem_union] at hv
    tauto
  have hsum_tri : ∀ F : Fin k → ℝ,
      ∑ v : Fin k, F v = (∑ v ∈ A, F v) + (∑ v ∈ Z, F v) + (∑ v ∈ B, F v) := by
    intro F
    have hdisj_AZ_B : Disjoint (A ∪ Z) B := Finset.disjoint_union_left.mpr ⟨hAB, hBZ.symm⟩
    rw [← Finset.sum_union hAZ, ← Finset.sum_union hdisj_AZ_B, huniv]
  have hg_cent : ∑ v : Fin k, μ v * g v = 0 := by
    rw [hsum_tri]
    have h1 : ∑ v ∈ A, μ v * g v = 1 := by
      have hc : ∑ v ∈ A, μ v * g v = ∑ v ∈ A, μ v * (1 / p) :=
        Finset.sum_congr rfl (fun v hv => by simp [g, hv])
      rw [hc, ← Finset.sum_mul]
      exact mul_one_div_cancel (ne_of_gt hp)
    have h2 : ∑ v ∈ Z, μ v * g v = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hnA : v ∉ A := Finset.disjoint_right.mp hAZ hv
      have hnB : v ∉ B := Finset.disjoint_right.mp hBZ hv
      simp [g, hnA, hnB]
    have h3 : ∑ v ∈ B, μ v * g v = -1 := by
      have hc : ∑ v ∈ B, μ v * g v = ∑ v ∈ B, μ v * (-(1 / q)) :=
        Finset.sum_congr rfl (fun v hv => by
          have hnA : v ∉ A := Finset.disjoint_right.mp hAB hv
          simp [g, hnA, hv])
      rw [hc, ← Finset.sum_mul]
      change q * (-(1 / q)) = -1
      rw [mul_neg, mul_one_div_cancel (ne_of_gt hq)]
    linarith
  set N : ℝ := 1 / p + 1 / q
  have hN_pos : 0 < N := add_pos (one_div_pos.mpr hp) (one_div_pos.mpr hq)
  have hg_norm : ∑ v : Fin k, μ v * (g v) ^ 2 = N := by
    rw [hsum_tri]
    have h1 : ∑ v ∈ A, μ v * (g v) ^ 2 = 1 / p := by
      have hc : ∑ v ∈ A, μ v * (g v) ^ 2 = ∑ v ∈ A, μ v * (1 / p) ^ 2 :=
        Finset.sum_congr rfl (fun v hv => by simp [g, hv])
      rw [hc, ← Finset.sum_mul]
      change p * (1 / p) ^ 2 = 1 / p
      field_simp [ne_of_gt hp]
    have h2 : ∑ v ∈ Z, μ v * (g v) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hnA : v ∉ A := Finset.disjoint_right.mp hAZ hv
      have hnB : v ∉ B := Finset.disjoint_right.mp hBZ hv
      simp [g, hnA, hnB]
    have h3 : ∑ v ∈ B, μ v * (g v) ^ 2 = 1 / q := by
      have hc : ∑ v ∈ B, μ v * (g v) ^ 2 = ∑ v ∈ B, μ v * (-(1 / q)) ^ 2 :=
        Finset.sum_congr rfl (fun v hv => by
          have hnA : v ∉ A := Finset.disjoint_right.mp hAB hv
          simp [g, hnA, hv])
      rw [hc, ← Finset.sum_mul]
      change q * (-(1 / q)) ^ 2 = 1 / q
      field_simp [ne_of_gt hq]
    rw [h1, h2, h3]
    dsimp only [N]
    ring
  let f : Fin k → Fin k → ℝ := embed1D (fun v => g v / Real.sqrt N)
  have hf_unit : IsUnitEmbedding μ f := by
    refine ⟨isCentred_embed1D μ _ ?_, ?_⟩
    · have h1 : ∑ v : Fin k, μ v * (g v / Real.sqrt N) =
          (∑ v : Fin k, μ v * g v) / Real.sqrt N := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [h1, hg_cent, zero_div]
    · rw [normSq_embed1D]
      have h1 : ∑ v : Fin k, μ v * (g v / Real.sqrt N) ^ 2 =
          (∑ v : Fin k, μ v * (g v) ^ 2) / N := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro v _
        rw [div_pow, Real.sq_sqrt (le_of_lt hN_pos)]
        ring
      rw [h1, hg_norm, div_self (ne_of_gt hN_pos)]
  have hsq_le : ∀ v : Fin k, (g v) ^ 2 ≤ N / β := by
    intro v
    dsimp only [g, N]
    split_ifs with hvA hvB
    · have h1 : 1 / p ≤ 1 / β := one_div_le_one_div_of_le hβ hAβ
      have h2 : (1 / p) ^ 2 ≤ (1 / p) * (1 / β) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.mpr hp))
      have h3 : (1 / p) * (1 / β) ≤ (1 / p + 1 / q) / β := by
        have hqnn : 0 ≤ 1 / q := le_of_lt (one_div_pos.mpr hq)
        have hβnn : 0 ≤ 1 / β := le_of_lt (one_div_pos.mpr hβ)
        have := mul_le_mul_of_nonneg_right (show 1 / p ≤ 1 / p + 1 / q by linarith) hβnn
        linarith [show (1 / p + 1 / q) * (1 / β) = (1 / p + 1 / q) / β by ring]
      exact h2.trans h3
    · have h1 : 1 / q ≤ 1 / β := one_div_le_one_div_of_le hβ hBβ
      have h2 : (-(1 / q)) ^ 2 ≤ (1 / q) * (1 / β) := by
        rw [neg_sq, sq]
        exact mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.mpr hq))
      have h3 : (1 / q) * (1 / β) ≤ (1 / p + 1 / q) / β := by
        have hpnn : 0 ≤ 1 / p := le_of_lt (one_div_pos.mpr hp)
        have hβnn : 0 ≤ 1 / β := le_of_lt (one_div_pos.mpr hβ)
        have := mul_le_mul_of_nonneg_right (show 1 / q ≤ 1 / p + 1 / q by linarith) hβnn
        linarith [show (1 / p + 1 / q) * (1 / β) = (1 / p + 1 / q) / β by ring]
      exact h2.trans h3
    · rw [zero_pow (by norm_num)]
      exact div_nonneg (le_of_lt hN_pos) (le_of_lt hβ)
  have hsup_le : supDirichletEnergy Γ μ f ≤ μ.measure Z / β := by
    apply csSup_le (supDirichletEnergy_set_nonempty Γ μ f)
    rintro r ⟨w, hw, rfl⟩
    have hpt : ∀ u v : Fin k,
        w u v * sqDist f u v ≤
          ((if u ∈ Z then w u v else 0) + (if v ∈ Z then w u v else 0)) / β := by
      intro u v
      rw [sqDist_embed1D μ.pos_n, ← sub_div, div_pow, Real.sq_sqrt (le_of_lt hN_pos)]
      have hw_nn : 0 ≤ w u v := hw.nonneg u v
      have hgZ : ∀ z ∈ Z, g z = 0 := by
        intro z hz
        have hnA : z ∉ A := Finset.disjoint_right.mp hAZ hz
        have hnB : z ∉ B := Finset.disjoint_right.mp hBZ hz
        simp [g, hnA, hnB]
      by_cases huZ : u ∈ Z
      · by_cases hvZ : v ∈ Z
        · rw [hgZ u huZ, hgZ v hvZ]
          simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero,
            huZ, hvZ, ↓reduceIte]
          exact div_nonneg (by linarith) (le_of_lt hβ)
        · rw [hgZ u huZ, zero_sub, neg_sq]
          simp only [huZ, hvZ, ↓reduceIte, add_zero]
          have h1 : (g v) ^ 2 / N ≤ 1 / β := by
            rw [div_le_iff₀ hN_pos]
            have := hsq_le v
            linarith [show 1 / β * N = N / β by ring]
          have h2 := mul_le_mul_of_nonneg_left h1 hw_nn
          linarith [show w u v * (1 / β) = w u v / β by ring]
      · by_cases hvZ : v ∈ Z
        · rw [hgZ v hvZ, sub_zero]
          simp only [huZ, hvZ, ↓reduceIte, zero_add]
          have h1 : (g u) ^ 2 / N ≤ 1 / β := by
            rw [div_le_iff₀ hN_pos]
            have := hsq_le u
            linarith [show 1 / β * N = N / β by ring]
          have h2 := mul_le_mul_of_nonneg_left h1 hw_nn
          linarith [show w u v * (1 / β) = w u v / β by ring]
        · -- Neither `u` nor `v` is in `Z`: either same side or non-adjacent.
          simp only [huZ, hvZ, ↓reduceIte, add_zero, zero_div]
          rcases hmem_tri u with huA | huZ' | huB
          · rcases hmem_tri v with hvA | hvZ' | hvB
            · simp [g, huA, hvA]
            · exact absurd hvZ' hvZ
            · rw [hw.support u v (hnoedge u huA v hvB)]
              simp
          · exact absurd huZ' huZ
          · rcases hmem_tri v with hvA | hvZ' | hvB
            · rw [hw.support u v (fun h => hnoedge v hvA u huB h.symm)]
              simp
            · exact absurd hvZ' hvZ
            · have hnAu : u ∉ A := Finset.disjoint_right.mp hAB huB
              have hnAv : v ∉ A := Finset.disjoint_right.mp hAB hvB
              simp [g, hnAu, hnAv, huB, hvB]
    have hsum_le : ∑ u : Fin k, ∑ v : Fin k, w u v * sqDist f u v ≤
        2 * μ.measure Z / β := by
      have h1 : ∑ u : Fin k, ∑ v : Fin k, w u v * sqDist f u v ≤
          ∑ u : Fin k, ∑ v : Fin k,
            ((if u ∈ Z then w u v else 0) + (if v ∈ Z then w u v else 0)) / β :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hpt u v))
      have h2 : ∑ u : Fin k, ∑ v : Fin k,
          ((if u ∈ Z then w u v else 0) + (if v ∈ Z then w u v else 0)) / β =
          ((∑ u ∈ Z, ∑ v : Fin k, w u v) + (∑ v ∈ Z, ∑ u : Fin k, w u v)) / β := by
        simp_rw [← Finset.sum_div]
        congr 1
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · have hite : ∀ u : Fin k,
              (∑ v : Fin k, if u ∈ Z then w u v else 0) =
                if u ∈ Z then ∑ v : Fin k, w u v else 0 := fun u => by
            by_cases hu : u ∈ Z <;> simp [hu]
          simp_rw [hite]
          rw [← Finset.sum_filter]
          congr 1
          ext u
          simp
        · rw [Finset.sum_comm]
          have hite : ∀ v : Fin k,
              (∑ u : Fin k, if v ∈ Z then w u v else 0) =
                if v ∈ Z then ∑ u : Fin k, w u v else 0 := fun v => by
            by_cases hv : v ∈ Z <;> simp [hv]
          simp_rw [hite]
          rw [← Finset.sum_filter]
          congr 1
          ext v
          simp
      have hdeg1 : ∑ u ∈ Z, ∑ v : Fin k, w u v ≤ μ.measure Z := by
        unfold ProbMeasure.measure
        apply Finset.sum_le_sum
        intro u _
        have hsym : ∑ v : Fin k, w u v = ∑ v : Fin k, w v u :=
          Finset.sum_congr rfl (fun v _ => hw.symm u v)
        rw [hsym]
        exact hw.deg_le u
      have hdeg2 : ∑ v ∈ Z, ∑ u : Fin k, w u v ≤ μ.measure Z := by
        unfold ProbMeasure.measure
        exact Finset.sum_le_sum (fun v _ => hw.deg_le v)
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hβ))
    unfold dirichletEnergy
    have hhalf : (1 / 2 : ℝ) * (2 * μ.measure Z / β) = μ.measure Z / β := by ring
    linarith
  have hmeasZ : μ.measure Z ≤ s * M := by
    calc
      μ.measure Z = ∑ z ∈ Z, μ z := rfl
      _ ≤ ∑ _z ∈ Z, M := Finset.sum_le_sum (fun z _ => hM z)
      _ = (Z.card : ℝ) * M := by simp
      _ ≤ s * M := mul_le_mul_of_nonneg_right hZcard hM_nn
  have hbdd : BddBelow { r : ℝ | ∃ f : Fin k → Fin k → ℝ,
      IsUnitEmbedding μ f ∧ r = supDirichletEnergy Γ μ f } := by
    refine ⟨0, ?_⟩
    rintro r ⟨f', _, rfl⟩
    exact le_csSup (supDirichletEnergy_set_bddAbove Γ μ f')
      ⟨fun _ _ => 0, zero_mem_admissibleWeights Γ μ, by simp [dirichletEnergy]⟩
  have hlam : lambda2Star Γ μ ≤ μ.measure Z / β :=
    (csInf_le hbdd ⟨f, hf_unit, rfl⟩).trans hsup_le
  calc
    lambda2Star Γ μ ≤ μ.measure Z / β := hlam
    _ ≤ (s * M) / β := div_le_div_of_nonneg_right hmeasZ (le_of_lt hβ)
    _ = (s / β) * M := by ring

/-- Unconditional eigenvalue bound from a `2/3`-component separator: if `Γ` has a vertex
set `Z` of size `|Z| ≤ s` (`0 ≤ s`) splitting `Γ - Z` into components of `μ`-mass at most
`2/3`, and `∀ v, μ v ≤ M`, then `λ₂*(Γ, μ) ≤ 12 s M` (with NO restriction on `μ(Z)`). -/
theorem lambda2Star_le_of_componentSeparator {k : ℕ} (Γ : SimpleGraph (Fin k))
    (μ : ProbMeasure k) {s M : ℝ} (hs : 0 ≤ s)
    (hsep : HasComponentSeparator Γ μ s (2 / 3)) (hM : ∀ v : Fin k, μ v ≤ M) :
    lambda2Star Γ μ ≤ 12 * s * M := by
  obtain ⟨Z, hZcard, hcomp⟩ := hsep
  have hM_nn : 0 ≤ M := le_trans (le_of_lt (μ.pos ⟨0, μ.pos_n⟩)) (hM ⟨0, μ.pos_n⟩)
  by_cases hZ : μ.measure Z ≤ 1 / 6
  · obtain ⟨A, B, hAB, hAZ, hBZ, huniv, hnoedge, hA, hB⟩ :=
      exists_partition_of_component_separator Γ μ Z hZ hcomp
    have hbal : HasBalancedSeparator Γ μ s (1 / 6) :=
      ⟨A, Z, B, hAB, hAZ, hBZ, huniv, hnoedge, hZcard, hA, hB⟩
    have h1 := lambda2Star_le_of_balancedSeparator Γ μ (by norm_num : (0 : ℝ) < 1 / 6) hbal hM
    have hsm : 0 ≤ s * M := mul_nonneg hs hM_nn
    linarith [show (s / (1 / 6 : ℝ)) * M = 6 * (s * M) by ring]
  · push Not at hZ
    have hmeasZ : μ.measure Z ≤ s * M := by
      calc
        μ.measure Z = ∑ z ∈ Z, μ z := rfl
        _ ≤ ∑ _z ∈ Z, M := Finset.sum_le_sum (fun z _ => hM z)
        _ = (Z.card : ℝ) * M := by simp
        _ ≤ s * M := mul_le_mul_of_nonneg_right hZcard hM_nn
    have h2 : (2 : ℝ) ≤ 12 * s * M := by linarith
    exact (lambda2Star_le_two Γ μ).trans h2

/-! ## Forests and Trees (Self-Contained from `SimpleGraph.IsAcyclic`) -/

/-- Every finite acyclic simple graph on `Fin n` has degree sum at most `2 n`. -/
theorem forest_sum_deg_le_nat {n : ℕ} {Γ : SimpleGraph (Fin n)} (hΓ : Γ.IsAcyclic) :
    ∑ v : Fin n, deg Γ v ≤ 2 * n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have htop : (⊤ : SimpleGraph (Fin n)).Connected := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact SimpleGraph.connected_top
    obtain ⟨T, hΓT, _, hT⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hΓ
    have hdeg_le : ∀ v : Fin n, deg Γ v ≤ T.degree v := by
      intro v
      unfold deg
      rw [SimpleGraph.degree]
      apply Finset.card_le_card
      intro u hu
      rw [SimpleGraph.mem_neighborFinset]
      exact hΓT (Finset.mem_filter.mp hu).2
    have hsum1 : ∑ v : Fin n, deg Γ v ≤ ∑ v : Fin n, T.degree v :=
      Finset.sum_le_sum (fun v _ => hdeg_le v)
    have hhand : ∑ v : Fin n, T.degree v = 2 * T.edgeFinset.card :=
      T.sum_degrees_eq_twice_card_edges
    have hedge : T.edgeFinset.card + 1 = Fintype.card (Fin n) := hT.card_edgeFinset
    simp only [Fintype.card_fin] at hedge
    omega

/-- Real-valued degree-sum bound for any finite forest: `∑_v deg_Γ(v) ≤ 2 n`. -/
theorem forest_sum_deg_le {n : ℕ} {Γ : SimpleGraph (Fin n)} (hΓ : Γ.IsAcyclic) :
    (∑ v : Fin n, (deg Γ v : ℝ)) ≤ 2 * (n : ℝ) := by
  exact_mod_cast forest_sum_deg_le_nat hΓ

section TreeCentroid

open Classical in
/-- Vertices reachable from `w` in `T - {z}` (empty when `w = z`). -/
private noncomputable def reachAvoid {k : ℕ} (T : SimpleGraph (Fin k)) (z w : Fin k) :
    Finset (Fin k) :=
  if hw : w = z then ∅
  else Finset.univ.filter (fun x =>
    ∃ hx : x ≠ z, (T.induce {v : Fin k | v ≠ z}).Reachable ⟨w, hw⟩ ⟨x, hx⟩)

private theorem mem_reachAvoid_iff {k : ℕ} (T : SimpleGraph (Fin k)) {z w x : Fin k}
    (hw : w ≠ z) :
    x ∈ reachAvoid T z w ↔
      ∃ hx : x ≠ z, (T.induce {v : Fin k | v ≠ z}).Reachable ⟨w, hw⟩ ⟨x, hx⟩ := by
  classical
  simp [reachAvoid, hw]

private theorem reachAvoid_self_mem {k : ℕ} (T : SimpleGraph (Fin k)) {z w : Fin k}
    (hw : w ≠ z) : w ∈ reachAvoid T z w :=
  (mem_reachAvoid_iff T hw).mpr ⟨hw, SimpleGraph.Reachable.refl _⟩

private theorem reachAvoid_eq_of_mem {k : ℕ} (T : SimpleGraph (Fin k)) {z w x : Fin k}
    (hw : w ≠ z) (hx : x ∈ reachAvoid T z w) :
    reachAvoid T z x = reachAvoid T z w := by
  obtain ⟨hxne, hwx⟩ := (mem_reachAvoid_iff T hw).mp hx
  ext y
  rw [mem_reachAvoid_iff T hxne, mem_reachAvoid_iff T hw]
  constructor
  · rintro ⟨hyne, hxy⟩
    exact ⟨hyne, hwx.trans hxy⟩
  · rintro ⟨hyne, hwy⟩
    exact ⟨hyne, hwx.symm.trans hwy⟩

/-- Bridge partition of a tree across an edge `z ~ u`: `reachAvoid T z u` and
`reachAvoid T u z` are disjoint and cover `Fin k`. -/
private theorem tree_edge_partition {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    {z u : Fin k} (hzu : T.Adj z u) :
    Disjoint (reachAvoid T z u) (reachAvoid T u z) ∧
      reachAvoid T z u ∪ reachAvoid T u z = Finset.univ := by
  classical
  have huz_ne : u ≠ z := hzu.ne'
  have hzu_ne : z ≠ u := hzu.ne
  constructor
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨hyz, hr1⟩ := (mem_reachAvoid_iff T huz_ne).mp hy1
    obtain ⟨hyu, hr2⟩ := (mem_reachAvoid_iff T hzu_ne).mp hy2
    obtain ⟨p1⟩ := hr1
    obtain ⟨p2⟩ := hr2
    let p1' : T.Walk u y := p1.map (SimpleGraph.Embedding.induce {v : Fin k | v ≠ z}).toHom
    let p2' : T.Walk z y := p2.map (SimpleGraph.Embedding.induce {v : Fin k | v ≠ u}).toHom
    have hz_not_p1 : z ∉ p1'.support := by
      intro hz
      have hmap : p1'.support =
          p1.support.map (SimpleGraph.Embedding.induce {v : Fin k | v ≠ z}).toHom :=
        SimpleGraph.Walk.support_map _ p1
      rw [hmap] at hz
      obtain ⟨⟨v, hv⟩, _, hveq⟩ := List.mem_map.mp hz
      exact hv hveq
    have hu_not_p2 : u ∉ p2'.support := by
      intro hu
      have hmap : p2'.support =
          p2.support.map (SimpleGraph.Embedding.induce {v : Fin k | v ≠ u}).toHom :=
        SimpleGraph.Walk.support_map _ p2
      rw [hmap] at hu
      obtain ⟨⟨v, hv⟩, _, hveq⟩ := List.mem_map.mp hu
      exact hv hveq
    have he_not_p1 : s(z, u) ∉ p1'.edges := fun he =>
      hz_not_p1 (p1'.fst_mem_support_of_mem_edges he)
    have he_not_p2 : s(z, u) ∉ p2'.edges := fun he =>
      hu_not_p2 (p2'.snd_mem_support_of_mem_edges he)
    let w : T.Walk z u := p2'.append p1'.reverse
    have hbridge : T.IsBridge s(z, u) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hzu
    have hmem_w : s(z, u) ∈ w.edges :=
      SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp hbridge w
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at hmem_w
    rcases hmem_w with h | h
    · exact he_not_p2 h
    · exact he_not_p1 h
  · ext y
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨p, hp⟩ := (hT.connected z y).exists_isPath
    by_cases hu : u ∈ p.support
    · left
      let q : T.Walk u y := p.dropUntil u hu
      have hz_not_q : z ∉ q.support := by
        intro hz
        have hspec := p.take_spec hu
        have hnodup := hp.support_nodup
        rw [← hspec, SimpleGraph.Walk.support_append] at hnodup
        have hz_left : z ∈ (p.takeUntil u hu).support :=
          SimpleGraph.Walk.start_mem_support _
        have hz_right : z ∈ (p.dropUntil u hu).support.tail := by
          have hcons : q.support = u :: q.support.tail :=
            (SimpleGraph.Walk.cons_tail_support q).symm
          rw [hcons] at hz
          exact (List.mem_cons.mp hz).resolve_left hzu_ne
        exact (List.disjoint_of_nodup_append hnodup) hz_left hz_right
      have hyz : y ≠ z := fun heq => hz_not_q (heq ▸ q.end_mem_support)
      rw [mem_reachAvoid_iff T huz_ne]
      refine ⟨hyz, ⟨q.induce {v : Fin k | v ≠ z} (fun x hx hxz => hz_not_q (hxz ▸ hx))⟩⟩
    · right
      have hyu : y ≠ u := fun heq => hu (heq ▸ p.end_mem_support)
      rw [mem_reachAvoid_iff T hzu_ne]
      refine ⟨hyu, ⟨p.induce {v : Fin k | v ≠ u} (fun x hx hxu => hu (hxu ▸ hx))⟩⟩

/-- Weighted centroid of a finite tree: there exists a vertex `z` such that every branch
of `T - {z}` has `μ`-mass at most `1 / 2`. -/
private theorem tree_exists_centroid {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    (μ : ProbMeasure k) :
    ∃ z : Fin k, ∀ w : Fin k, μ.measure (reachAvoid T z w) ≤ 1 / 2 := by
  classical
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr μ.nonempty
  let maxBranch : Fin k → ℝ :=
    fun z => Finset.univ.sup' huniv_ne (fun w => μ.measure (reachAvoid T z w))
  obtain ⟨z, _, hz_min⟩ := Finset.exists_min_image Finset.univ maxBranch huniv_ne
  refine ⟨z, fun w => ?_⟩
  have hle_max : μ.measure (reachAvoid T z w) ≤ maxBranch z :=
    Finset.le_sup' (fun x => μ.measure (reachAvoid T z x)) (Finset.mem_univ w)
  suffices hmax_le : maxBranch z ≤ 1 / 2 by exact hle_max.trans hmax_le
  by_contra hgt
  push Not at hgt
  obtain ⟨w₀, _, hw₀_eq⟩ := Finset.exists_mem_eq_sup' huniv_ne
    (fun w => μ.measure (reachAvoid T z w))
  have hw₀_gt : 1 / 2 < μ.measure (reachAvoid T z w₀) := by linarith
  have hw₀_ne : w₀ ≠ z := by
    intro heq
    subst heq
    have h0 : μ.measure (reachAvoid T w₀ w₀) = 0 := by simp [reachAvoid, ProbMeasure.measure]
    linarith
  obtain ⟨p, hp⟩ := (hT.connected z w₀).exists_isPath
  cases hp_eq : p with
  | nil => exact absurd rfl hw₀_ne
  | @cons _ u _ hzu tail =>
    have huz_ne : u ≠ z := hzu.ne'
    have hzu_ne : z ≠ u := hzu.ne
    have htail_path : tail.IsPath := by
      rw [hp_eq] at hp
      exact (SimpleGraph.Walk.cons_isPath_iff hzu tail).mp hp |>.1
    have hz_not_tail : z ∉ tail.support := by
      rw [hp_eq] at hp
      exact (SimpleGraph.Walk.cons_isPath_iff hzu tail).mp hp |>.2
    have hw₀_in_u : w₀ ∈ reachAvoid T z u := by
      rw [mem_reachAvoid_iff T huz_ne]
      exact ⟨hw₀_ne, ⟨tail.induce {v : Fin k | v ≠ z} (fun x hx hxz => hz_not_tail (hxz ▸ hx))⟩⟩
    have hbranch_eq : reachAvoid T z w₀ = reachAvoid T z u :=
      reachAvoid_eq_of_mem T huz_ne hw₀_in_u
    have hu_branch_eq : μ.measure (reachAvoid T z u) = maxBranch z := by
      rw [← hbranch_eq, ← hw₀_eq]
    obtain ⟨hdisj, hunion⟩ := tree_edge_partition hT hzu
    have hsum_one : μ.measure (reachAvoid T z u) + μ.measure (reachAvoid T u z) = 1 := by
      unfold ProbMeasure.measure
      rw [← Finset.sum_union hdisj, hunion]
      exact μ.sum_eq_one
    have hlt_all : ∀ x ∈ (Finset.univ : Finset (Fin k)),
        μ.measure (reachAvoid T u x) < maxBranch z := by
      intro x _
      by_cases hxu : x = u
      · subst hxu
        have h0 : μ.measure (reachAvoid T x x) = 0 := by simp [reachAvoid, ProbMeasure.measure]
        linarith
      · by_cases hx_side : x ∈ reachAvoid T u z
        · rw [reachAvoid_eq_of_mem T hzu_ne hx_side]
          linarith
        · have hsub : reachAvoid T u x ⊆ (reachAvoid T z u).erase u := by
            intro y hy
            obtain ⟨hyu, hxy⟩ := (mem_reachAvoid_iff T hxu).mp hy
            have hynot : y ∉ reachAvoid T u z := by
              intro hyz
              obtain ⟨_, hzy⟩ := (mem_reachAvoid_iff T hzu_ne).mp hyz
              exact hx_side ((mem_reachAvoid_iff T hzu_ne).mpr ⟨hxu, hzy.trans hxy.symm⟩)
            have hy_mem : y ∈ reachAvoid T z u ∪ reachAvoid T u z := by
              rw [hunion]; exact Finset.mem_univ y
            have hy_zu : y ∈ reachAvoid T z u :=
              (Finset.mem_union.mp hy_mem).resolve_right hynot
            exact Finset.mem_erase.mpr ⟨hyu, hy_zu⟩
          have hmeas_sub : μ.measure (reachAvoid T u x) ≤
              μ.measure ((reachAvoid T z u).erase u) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (μ.pos v))
          have hu_in : u ∈ reachAvoid T z u := reachAvoid_self_mem T huz_ne
          have herase_eq : μ.measure ((reachAvoid T z u).erase u) + μ u =
              μ.measure (reachAvoid T z u) := by
            unfold ProbMeasure.measure
            rw [add_comm, Finset.add_sum_erase _ _ hu_in]
          linarith [μ.pos u]
    have hmax_u_lt : maxBranch u < maxBranch z :=
      (Finset.sup'_lt_iff huniv_ne).mpr hlt_all
    linarith [hz_min u (Finset.mem_univ u)]

end TreeCentroid

/-- Weighted centroid separator for any finite forest: there exists a single vertex `z`
such that every connected component of `Γ - {z}` has `μ`-mass at most `1 / 2`. -/
theorem forest_exists_centroid_separator {k : ℕ} {Γ : SimpleGraph (Fin k)}
    (hΓ : Γ.IsAcyclic) (μ : ProbMeasure k) :
    ∃ z : Fin k,
      ∀ c : (Γ.induce {v : Fin k | v ∉ ({z} : Finset (Fin k))}).ConnectedComponent,
        μ.measure (compVerts Γ {z} c) ≤ 1 / 2 := by
  classical
  have htop : (⊤ : SimpleGraph (Fin k)).Connected := by
    haveI : Nonempty (Fin k) := μ.nonempty
    exact SimpleGraph.connected_top
  obtain ⟨T, hΓT, _, hT⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hΓ
  obtain ⟨z, hz⟩ := tree_exists_centroid hT μ
  refine ⟨z, fun c => ?_⟩
  by_cases hne : (compVerts Γ {z} c).Nonempty
  · obtain ⟨w, hw⟩ := hne
    obtain ⟨hwZ, hwc⟩ := (Finset.mem_filter.mp hw).2
    have hw_ne : w ≠ z := by simpa using hwZ
    have hsub : compVerts Γ {z} c ⊆ reachAvoid T z w := by
      intro x hx
      obtain ⟨hxZ, hxc⟩ := (Finset.mem_filter.mp hx).2
      have hx_ne : x ≠ z := by simpa using hxZ
      have hreachΓ : (Γ.induce {v : Fin k | v ∉ ({z} : Finset (Fin k))}).Reachable
          ⟨w, hwZ⟩ ⟨x, hxZ⟩ :=
        SimpleGraph.ConnectedComponent.exact (hwc.trans hxc.symm)
      obtain ⟨p⟩ := hreachΓ
      have hle : Γ.induce {v : Fin k | v ≠ z} ≤ T.induce {v : Fin k | v ≠ z} :=
        fun _ _ h => hΓT h
      have hpT : (T.induce {v : Fin k | v ≠ z}).Reachable ⟨w, hw_ne⟩ ⟨x, hx_ne⟩ := by
        let fHom : (Γ.induce {v : Fin k | v ∉ ({z} : Finset (Fin k))}) →g
            (T.induce {v : Fin k | v ≠ z}) :=
          ⟨fun a => ⟨a.1, by simpa using a.2⟩, fun h => hΓT h⟩
        exact ⟨p.map fHom⟩
      exact (mem_reachAvoid_iff T hw_ne).mpr ⟨hx_ne, hpT⟩
    have hle_meas : μ.measure (compVerts Γ {z} c) ≤ μ.measure (reachAvoid T z w) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (μ.pos v))
    exact hle_meas.trans (hz w)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp [ProbMeasure.measure]

/-- Every forest has a `(1, 2/3)`-component separator under any probability measure. -/
theorem forest_hasComponentSeparator {k : ℕ} {Γ : SimpleGraph (Fin k)}
    (hΓ : Γ.IsAcyclic) (μ : ProbMeasure k) :
    HasComponentSeparator Γ μ 1 (2 / 3) := by
  obtain ⟨z, hz⟩ := forest_exists_centroid_separator hΓ μ
  refine ⟨{z}, by simp, fun c => (hz c).trans (by norm_num)⟩

/-- Reweighted eigenvalue bound for any finite forest:
if `∀ v, μ v ≤ M`, then `λ₂*(Γ, μ) ≤ 12 M`. -/
theorem forest_lambda2Star_le {k : ℕ} {Γ : SimpleGraph (Fin k)}
    (hΓ : Γ.IsAcyclic) (μ : ProbMeasure k) {M : ℝ} (hM : ∀ v : Fin k, μ v ≤ M) :
    lambda2Star Γ μ ≤ 12 * M := by
  have h := lambda2Star_le_of_componentSeparator Γ μ zero_le_one
    (forest_hasComponentSeparator hΓ μ) hM
  linarith

/-- Constant ball-entropy profile bound for any forest under uniform measure:
`Ξ_π(Γ) ≤ 1 / 2 + ln 2 + ln 3`. -/
theorem forest_ballEntropy_le {n : ℕ} {π : ProbMeasure n} (hn : 2 ≤ n)
    (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) {Γ : SimpleGraph (Fin n)} (hΓ : Γ.IsAcyclic) :
    ballEntropyProfile π Γ ≤ 1 / 2 + Real.log 2 + Real.log 3 := by
  have hedge : (∑ v : Fin n, (deg Γ v : ℝ)) ≤ 2 * 1 * (n : ℝ) := by
    simpa using forest_sum_deg_le hΓ
  have h := ballEntropyProfile_uniform_le_of_edgeBound hn hπ Γ zero_le_one hedge
  norm_num at h
  exact h

/-- Forest vertex separator guarantee for `DirectedCutInput.accepts`: on a bidirected
forest `Γ` with uniform measure `π`, vertex capacities `c_V = π, c_E = ∞`, and `κ = 5/3`,
any accepted cut `S` is constant-fraction balanced and has directed vertex expansion
`O(1 / √n + δ)` (equivalently out-boundary size `O(√n + n δ)`). -/
theorem accepts_forest_separator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ) (hΓ : Γ.IsAcyclic)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        16 * cutExpansionConst / Real.sqrt (x.1.n : ℝ) + cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        16 * cutExpansionConst * Real.sqrt (x.1.n : ℝ) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := uniform_le_half hn2 hπ
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤ 24 / (x.1.n : ℝ) := by
    intro k ι μ hμ
    have hM : ∀ i : Fin k, μ i ≤ 2 / (x.1.n : ℝ) := by
      intro i
      have hi := hμ i
      rw [hπ (ι i)] at hi
      linarith [show (2 : ℝ) * (1 / (x.1.n : ℝ)) = 2 / (x.1.n : ℝ) by ring]
    have hlam := forest_lambda2Star_le (hΓ.of_comap ι) μ hM
    linarith [show (12 : ℝ) * (2 / (x.1.n : ℝ)) = 24 / (x.1.n : ℝ) by ring]
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ (by positivity) hhered
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤ 8 / 3 := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    have h1 := forest_ballEntropy_le hn2 hπ hΓ
    have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
      calc
        Real.log 3 ≤ Real.log (2 ^ 2 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have hsqrt : Real.sqrt (24 / (x.1.n : ℝ) *
      ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
      8 / Real.sqrt (x.1.n : ℝ) := by
    calc
      Real.sqrt (24 / (x.1.n : ℝ) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
          ≤ Real.sqrt (24 / (x.1.n : ℝ) * (8 / 3 : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hXi_le (by positivity))
      _ = Real.sqrt (64 / (x.1.n : ℝ)) := by congr 1; ring
      _ = 8 / Real.sqrt (x.1.n : ℝ) := by
            rw [Real.sqrt_div (by norm_num),
              show Real.sqrt 64 = 8 by
                rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  have hexp' : directedVertexExpansion G π S ≤
      16 * cutExpansionConst / Real.sqrt (x.1.n : ℝ) + cutExpansionConst * x.1.δ := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * cutExpansionConst)
    linarith [show 2 * cutExpansionConst * (8 / Real.sqrt (x.1.n : ℝ)) =
      16 * cutExpansionConst / Real.sqrt (x.1.n : ℝ) by ring]
  have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) :=
    lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
  have hcard := min_outBoundary_card_le_of_directedVertexExpansion hπ S hexp' hbal_pos
  have hcard_eq : (x.1.n : ℝ) *
      (16 * cutExpansionConst / Real.sqrt (x.1.n : ℝ) + cutExpansionConst * x.1.δ) =
      16 * cutExpansionConst * Real.sqrt (x.1.n : ℝ) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
    have hsn_ne : Real.sqrt (x.1.n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    have hsn_sq : Real.sqrt (x.1.n : ℝ) * Real.sqrt (x.1.n : ℝ) = (x.1.n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    field_simp [hsn_ne]
    nlinarith
  exact ⟨hbal, hexp', hcard.trans_eq hcard_eq⟩

/-! ## Hereditary-Small-Separator Sparse Graphs -/

/-- Balanced vertex separator guarantee for any sparse graph family with hereditary
size-`s` component separators (e.g. bounded-treewidth, outerplanar, series-parallel):
under uniform measure and vertex capacities at `κ = 5/3`, `DirectedCutInput.accepts`
yields a constant-fraction balanced cut with directed vertex expansion
`≤ 14 · cutExpansionConst · √(s · (1 + ln(1 + 2 d)) / n) + cutExpansionConst · δ`. -/
theorem accepts_hereditarySeparator_sparse (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * d * (x.1.n : ℝ))
    (hsep : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      HasComponentSeparator (Γ.comap ι) μ s (2 / 3)) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        14 * cutExpansionConst *
          Real.sqrt (s * (1 + Real.log (1 + 2 * d)) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := uniform_le_half hn2 hπ
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤ 24 * s / (x.1.n : ℝ) := by
    intro k ι μ hμ
    have hM : ∀ i : Fin k, μ i ≤ 2 / (x.1.n : ℝ) := by
      intro i
      have hi := hμ i
      rw [hπ (ι i)] at hi
      linarith [show (2 : ℝ) * (1 / (x.1.n : ℝ)) = 2 / (x.1.n : ℝ) by ring]
    have hlam := lambda2Star_le_of_componentSeparator (Γ.comap ι) μ hs (hsep k ι μ) hM
    linarith [show 12 * s * (2 / (x.1.n : ℝ)) = 24 * s / (x.1.n : ℝ) by ring]
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ (by positivity) hhered
  have hlog_nn : 0 ≤ Real.log (1 + 2 * d) := Real.log_nonneg (by linarith)
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
      2 * (1 + Real.log (1 + 2 * d)) := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    have h1 := ballEntropyProfile_uniform_le_two_add_log hn2 hπ Γ hd hedge
    linarith
  have hprod :
      24 * s / (x.1.n : ℝ) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
        49 * (s * (1 + Real.log (1 + 2 * d)) / (x.1.n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hXi_le (by positivity : 0 ≤ 24 * s / (x.1.n : ℝ))
    have h2 : 24 * s / (x.1.n : ℝ) * (2 * (1 + Real.log (1 + 2 * d))) =
        48 * (s * (1 + Real.log (1 + 2 * d)) / (x.1.n : ℝ)) := by ring
    have hnn : 0 ≤ s * (1 + Real.log (1 + 2 * d)) / (x.1.n : ℝ) := by positivity
    linarith
  have hsqrt :
      Real.sqrt (24 * s / (x.1.n : ℝ) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        7 * Real.sqrt (s * (1 + Real.log (1 + 2 * d)) / (x.1.n : ℝ)) := by
    calc
      Real.sqrt (24 * s / (x.1.n : ℝ) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
          ≤ Real.sqrt (49 * (s * (1 + Real.log (1 + 2 * d)) / (x.1.n : ℝ))) :=
            Real.sqrt_le_sqrt hprod
      _ = 7 * Real.sqrt (s * (1 + Real.log (1 + 2 * d)) / (x.1.n : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 49 = 7 by
                rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  refine ⟨hbal, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * cutExpansionConst)
  linarith

/-! ## Planar and Bounded Orientable Genus `g` Graphs -/

/-- Bounded orientable genus `g` vertex separator guarantee for `DirectedCutInput.accepts`:
combining Euler's edge bound `∑ deg ≤ 6 n + 12 g` (`g ≤ n`) with any hereditary
reweighted-eigenvalue bound `λ₂*(Γ[U], μ) ≤ C_g · g · (2 / n)` yields a constant-fraction
balanced vertex cut with directed vertex expansion `O(√(C_g g / n) + δ)` and boundary size
`O(√(C_g g n) + n δ)` — with no `log n` factor and no genus parameter given to the
algorithm. -/
theorem accepts_boundedGenus_separator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {g C_g : ℝ} (hg1 : 1 ≤ g) (hgn : g ≤ (x.1.n : ℝ)) (hCg : 0 ≤ C_g)
    (heuler : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) + 12 * g)
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤ C_g * g * (2 / (x.1.n : ℝ))) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        7 * cutExpansionConst * Real.sqrt (C_g * g / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        7 * cutExpansionConst * Real.sqrt (C_g * g * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := by omega
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hg_pos : 0 < g := lt_of_lt_of_le zero_lt_one hg1
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := uniform_le_half hn2 hπ
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ (by positivity) hhered
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤ 5 := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    have hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * 9 * (x.1.n : ℝ) := by linarith
    have h1 := ballEntropyProfile_uniform_le_of_edgeBound hn2 hπ Γ (by norm_num) hedge
    norm_num at h1
    have hlog19 : Real.log 19 ≤ 5 * Real.log 2 := by
      calc
        Real.log (19 : ℝ) ≤ Real.log (2 ^ 5 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have hprod :
      C_g * g * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
        (49 / 4 : ℝ) * (C_g * g / (x.1.n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hXi_le (by positivity : 0 ≤ C_g * g * (2 / (x.1.n : ℝ)))
    have h2 : C_g * g * (2 / (x.1.n : ℝ)) * 5 = 10 * (C_g * g / (x.1.n : ℝ)) := by ring
    have hnn : 0 ≤ C_g * g / (x.1.n : ℝ) := by positivity
    linarith
  have hsqrt :
      Real.sqrt (C_g * g * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        (7 / 2 : ℝ) * Real.sqrt (C_g * g / (x.1.n : ℝ)) := by
    calc
      Real.sqrt (C_g * g * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
          ≤ Real.sqrt ((49 / 4 : ℝ) * (C_g * g / (x.1.n : ℝ))) :=
            Real.sqrt_le_sqrt hprod
      _ = (7 / 2 : ℝ) * Real.sqrt (C_g * g / (x.1.n : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt (49 / 4 : ℝ) = 7 / 2 by
                rw [show (49 / 4 : ℝ) = (7 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  have hexp' : directedVertexExpansion G π S ≤
      7 * cutExpansionConst * Real.sqrt (C_g * g / (x.1.n : ℝ)) +
        cutExpansionConst * x.1.δ := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * cutExpansionConst)
    linarith
  have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) :=
    lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
  have hcard := min_outBoundary_card_le_of_directedVertexExpansion hπ S hexp' hbal_pos
  have hmul_sqrt : (x.1.n : ℝ) * Real.sqrt (C_g * g / (x.1.n : ℝ)) =
      Real.sqrt (C_g * g * (x.1.n : ℝ)) := by
    have hsn_ne : Real.sqrt (x.1.n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : 0 ≤ C_g * g)]
    have hsq : Real.sqrt (x.1.n : ℝ) ^ 2 = (x.1.n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
    field_simp [hsn_ne]
    rw [hsq]
    ring
  have hcard_eq : (x.1.n : ℝ) *
      (7 * cutExpansionConst * Real.sqrt (C_g * g / (x.1.n : ℝ)) +
        cutExpansionConst * x.1.δ) =
      7 * cutExpansionConst * Real.sqrt (C_g * g * (x.1.n : ℝ)) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
    calc
      (x.1.n : ℝ) * (7 * cutExpansionConst * Real.sqrt (C_g * g / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ)
          = 7 * cutExpansionConst * ((x.1.n : ℝ) * Real.sqrt (C_g * g / (x.1.n : ℝ))) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by ring
      _ = 7 * cutExpansionConst * Real.sqrt (C_g * g * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by rw [hmul_sqrt]
  exact ⟨hbal, hexp', hcard.trans_eq hcard_eq⟩

/-- Planar graph specialization (`g = 1`, `∑ deg ≤ 6 n`): yields a constant-fraction
balanced vertex separator of size `O(√n + n δ)` with no `log n` loss. -/
theorem accepts_planar_separator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {C_p : ℝ} (hCp : 0 ≤ C_p)
    (heuler : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ))
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤ C_p * (2 / (x.1.n : ℝ))) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        7 * cutExpansionConst * Real.sqrt (C_p / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        7 * cutExpansionConst * Real.sqrt (C_p * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  have h1n : (1 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast (by omega : 1 ≤ x.1.n)
  have h := accepts_boundedGenus_separator x y hacc hn4 hbi hπ hc hk hκ
    (g := 1) (C_g := C_p) le_rfl h1n hCp (by linarith) (by simpa using hhered)
  simpa using h

/-! ## `K_h`-Minor-Free Graphs -/

/-- `K_h`-minor-free vertex separator guarantee for `DirectedCutInput.accepts`: combining
the Kostochka–Thomason edge-density bound `∑ deg ≤ 2 C_e h √(ln h) n` with a hereditary
reweighted-eigenvalue bound `λ₂*(Γ[U], μ) ≤ C_λ h² ln h · (2 / n)` yields a
constant-fraction balanced vertex separator with expansion
`O(√(C_λ (1 + ln(1 + 2 C_e h √(ln h)))) · h √(ln h) / √n + δ)`. -/
theorem accepts_minorFree_separator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {h C_e C_lam : ℝ} (hh3 : 3 ≤ h) (hCe : 0 ≤ C_e) (hClam : 0 ≤ C_lam)
    (hkt : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
      2 * C_e * h * Real.sqrt (Real.log h) * (x.1.n : ℝ))
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤ C_lam * h ^ 2 * Real.log h * (2 / (x.1.n : ℝ))) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        4 * cutExpansionConst *
          Real.sqrt (C_lam * (1 + Real.log (1 + 2 * C_e * h * Real.sqrt (Real.log h)))) *
          (h * Real.sqrt (Real.log h) / Real.sqrt (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := by omega
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hh_pos : 0 < h := by linarith
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hd_nn : 0 ≤ C_e * h * Real.sqrt (Real.log h) := by positivity
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := uniform_le_half hn2 hπ
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ (by positivity) hhered
  set L : ℝ := 1 + Real.log (1 + 2 * C_e * h * Real.sqrt (Real.log h))
  have hlog_nn : 0 ≤ Real.log (1 + 2 * C_e * h * Real.sqrt (Real.log h)) :=
    Real.log_nonneg (by linarith)
  have hL_pos : 0 < L := by linarith
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤ 2 * L := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    have hkt' : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
        2 * (C_e * h * Real.sqrt (Real.log h)) * (x.1.n : ℝ) := by linarith
    have h1 := ballEntropyProfile_uniform_le_two_add_log hn2 hπ Γ hd_nn hkt'
    have harg : 1 + 2 * (C_e * h * Real.sqrt (Real.log h)) =
        1 + 2 * C_e * h * Real.sqrt (Real.log h) := by ring
    rw [harg] at h1
    dsimp only [L]
    linarith
  have hprod :
      C_lam * h ^ 2 * Real.log h * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
        4 * (C_lam * L) * (h ^ 2 * Real.log h / (x.1.n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hXi_le
      (by positivity : 0 ≤ C_lam * h ^ 2 * Real.log h * (2 / (x.1.n : ℝ)))
    have h2 : C_lam * h ^ 2 * Real.log h * (2 / (x.1.n : ℝ)) * (2 * L) =
        4 * (C_lam * L) * (h ^ 2 * Real.log h / (x.1.n : ℝ)) := by ring
    linarith
  have hsqrt_part :
      Real.sqrt (h ^ 2 * Real.log h / (x.1.n : ℝ)) =
        h * Real.sqrt (Real.log h) / Real.sqrt (x.1.n : ℝ) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg h),
      Real.sqrt_sq (le_of_lt hh_pos)]
  have hsqrt :
      Real.sqrt (C_lam * h ^ 2 * Real.log h * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        2 * Real.sqrt (C_lam * L) * (h * Real.sqrt (Real.log h) / Real.sqrt (x.1.n : ℝ)) := by
    calc
      Real.sqrt (C_lam * h ^ 2 * Real.log h * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
          ≤ Real.sqrt (4 * (C_lam * L) * (h ^ 2 * Real.log h / (x.1.n : ℝ))) :=
            Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (4 * (C_lam * L)) * Real.sqrt (h ^ 2 * Real.log h / (x.1.n : ℝ)) :=
            Real.sqrt_mul (by positivity) _
      _ = 2 * Real.sqrt (C_lam * L) * (h * Real.sqrt (Real.log h) / Real.sqrt (x.1.n : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              hsqrt_part]
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  refine ⟨hbal, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * cutExpansionConst)
  linarith

/-- Simplified `K_h`-minor-free vertex separator bound when `1 ≤ C_e` and `3 ≤ h`:
yields directed vertex expansion `O(h log h / √n + δ)` and vertex boundary size
`O(h log h √n + n δ)`. -/
theorem accepts_minorFree_separator_simplified (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {h C_e C_lam : ℝ} (hh3 : 3 ≤ h) (hCe1 : 1 ≤ C_e) (hClam : 0 ≤ C_lam)
    (hkt : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
      2 * C_e * h * Real.sqrt (Real.log h) * (x.1.n : ℝ))
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤ C_lam * h ^ 2 * Real.log h * (2 / (x.1.n : ℝ))) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
          (h * Real.log h / Real.sqrt (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
          (h * Real.log h * Real.sqrt (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hCe_nn : 0 ≤ C_e := by linarith
  obtain ⟨hbal, hexp⟩ := accepts_minorFree_separator x y hacc hn4 hbi hπ hc hk hκ
    hh3 hCe_nn hClam hkt hhered
  have h1_lt_logh : 1 < Real.log h := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlt : Real.exp 1 < h := by linarith
    have := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at this
  have hlogh_le_h : Real.log h ≤ h := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < h)
    linarith
  have hsqrt_logh_le : Real.sqrt (Real.log h) ≤ h := by
    have h1 : Real.sqrt (Real.log h) ≤ Real.log h := by
      have hnn : 0 ≤ Real.sqrt (Real.log h) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (Real.log h) ^ 2 = Real.log h := Real.sq_sqrt (by linarith)
      nlinarith
    linarith
  have harg_le : 1 + 2 * C_e * h * Real.sqrt (Real.log h) ≤ C_e * h ^ 3 := by
    have h1 : 2 * C_e * h * Real.sqrt (Real.log h) ≤ 2 * C_e * h ^ 2 := by
      have hnn : 0 ≤ 2 * C_e * h := by positivity
      have := mul_le_mul_of_nonneg_left hsqrt_logh_le hnn
      linarith [show 2 * C_e * h * h = 2 * C_e * h ^ 2 by ring]
    have h2 : (1 : ℝ) ≤ C_e * h ^ 2 := by nlinarith
    have h3 : 3 * (C_e * h ^ 2) ≤ h * (C_e * h ^ 2) :=
      mul_le_mul_of_nonneg_right hh3 (by positivity)
    linarith [show h * (C_e * h ^ 2) = C_e * h ^ 3 by ring]
  have hlog_bound :
      1 + Real.log (1 + 2 * C_e * h * Real.sqrt (Real.log h)) ≤
        (4 + Real.log C_e) * Real.log h := by
    have hpos_arg : 0 < 1 + 2 * C_e * h * Real.sqrt (Real.log h) := by positivity
    have hlog_le : Real.log (1 + 2 * C_e * h * Real.sqrt (Real.log h)) ≤
        Real.log (C_e * h ^ 3) := Real.log_le_log hpos_arg harg_le
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at hlog_le
    have hlogCe_nn : 0 ≤ Real.log C_e := Real.log_nonneg hCe1
    have hlogCe_mul : Real.log C_e ≤ Real.log C_e * Real.log h := by nlinarith
    push_cast at hlog_le
    linarith
  have hsqrt_le :
      Real.sqrt (C_lam * (1 + Real.log (1 + 2 * C_e * h * Real.sqrt (Real.log h)))) ≤
        Real.sqrt (C_lam * (4 + Real.log C_e)) * Real.sqrt (Real.log h) := by
    calc
      Real.sqrt (C_lam * (1 + Real.log (1 + 2 * C_e * h * Real.sqrt (Real.log h))))
          ≤ Real.sqrt (C_lam * ((4 + Real.log C_e) * Real.log h)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_bound hClam)
      _ = Real.sqrt ((C_lam * (4 + Real.log C_e)) * Real.log h) := by congr 1; ring
      _ = Real.sqrt (C_lam * (4 + Real.log C_e)) * Real.sqrt (Real.log h) :=
            Real.sqrt_mul (mul_nonneg hClam (by linarith [Real.log_nonneg hCe1])) _
  have hfac_nn :
      0 ≤ 4 * cutExpansionConst * (h * Real.sqrt (Real.log h) / Real.sqrt (x.1.n : ℝ)) := by
    have : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
    positivity
  have hterm_le :
      4 * cutExpansionConst *
          Real.sqrt (C_lam * (1 + Real.log (1 + 2 * C_e * h * Real.sqrt (Real.log h)))) *
          (h * Real.sqrt (Real.log h) / Real.sqrt (x.1.n : ℝ)) ≤
        4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
          (h * Real.log h / Real.sqrt (x.1.n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le hfac_nn
    have hsq : Real.sqrt (Real.log h) * Real.sqrt (Real.log h) = Real.log h :=
      Real.mul_self_sqrt (by linarith)
    have hlhs : Real.sqrt (C_lam * (1 + Real.log (1 + 2 * C_e * h * Real.sqrt (Real.log h)))) *
        (4 * cutExpansionConst * (h * Real.sqrt (Real.log h) / Real.sqrt (x.1.n : ℝ))) =
        4 * cutExpansionConst *
          Real.sqrt (C_lam * (1 + Real.log (1 + 2 * C_e * h * Real.sqrt (Real.log h)))) *
          (h * Real.sqrt (Real.log h) / Real.sqrt (x.1.n : ℝ)) := by ring
    have hrhs : Real.sqrt (C_lam * (4 + Real.log C_e)) * Real.sqrt (Real.log h) *
        (4 * cutExpansionConst * (h * Real.sqrt (Real.log h) / Real.sqrt (x.1.n : ℝ))) =
        4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
          (h * Real.log h / Real.sqrt (x.1.n : ℝ)) := by
      calc
        Real.sqrt (C_lam * (4 + Real.log C_e)) * Real.sqrt (Real.log h) *
            (4 * cutExpansionConst * (h * Real.sqrt (Real.log h) / Real.sqrt (x.1.n : ℝ)))
            = 4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
                (h * (Real.sqrt (Real.log h) * Real.sqrt (Real.log h)) /
                  Real.sqrt (x.1.n : ℝ)) := by
              ring
        _ = 4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
              (h * Real.log h / Real.sqrt (x.1.n : ℝ)) := by rw [hsq]
    linarith
  have hexp' : directedVertexExpansion G π S ≤
      4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
        (h * Real.log h / Real.sqrt (x.1.n : ℝ)) +
        cutExpansionConst * x.1.δ := by linarith
  have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) :=
    lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
  have hcard := min_outBoundary_card_le_of_directedVertexExpansion hπ S hexp' hbal_pos
  have hcard_eq : (x.1.n : ℝ) *
      (4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
        (h * Real.log h / Real.sqrt (x.1.n : ℝ)) +
        cutExpansionConst * x.1.δ) =
      4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
        (h * Real.log h * Real.sqrt (x.1.n : ℝ)) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
    have hsn_ne : Real.sqrt (x.1.n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    have hdiv : (x.1.n : ℝ) / Real.sqrt (x.1.n : ℝ) = Real.sqrt (x.1.n : ℝ) := by
      rw [div_eq_iff hsn_ne, Real.mul_self_sqrt (le_of_lt hn_pos)]
    calc
      (x.1.n : ℝ) *
          (4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
            (h * Real.log h / Real.sqrt (x.1.n : ℝ)) +
            cutExpansionConst * x.1.δ)
          = 4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
              (h * Real.log h * ((x.1.n : ℝ) / Real.sqrt (x.1.n : ℝ))) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by ring
      _ = 4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
            (h * Real.log h * Real.sqrt (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by rw [hdiv]
  exact ⟨hbal, hexp', hcard.trans_eq hcard_eq⟩

/-! ## General Uniform-Measure Graphs & Polynomial Ball-Growth Graphs -/

/-- General uniform-measure specialization of `DirectedCutInput.accepts`: replaces the
ball-entropy profile with the explicit `O(log n / log log n)` upper bound, yielding a
`√(log n / log log n)` approximation factor on arbitrary mixed-capacity directed graphs. -/
theorem accepts_uniform_logLog (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let c := x.1.toCapacities x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    1 / (cutBalanceConst * x.1.effKappa) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      expansion G π c S ≤
        cutExpansionConst *
          Real.sqrt (x.1.targetGamma x.2 * capRatioMax G π c *
            (3 * (1 + Real.log (x.1.n : ℝ)) / Real.log (2 + Real.log (x.1.n : ℝ)))) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  obtain ⟨_, hbal, hexp⟩ := hacc
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set c := x.1.toCapacities x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hXi := ballEntropyProfile_uniform_logLog x.2.n_ge_two hπ (shadowGraph G c)
  have hnn : 0 ≤ x.1.targetGamma x.2 * capRatioMax G π c :=
    mul_nonneg x.2.targetGamma_nonneg (capRatioMax_nonneg G π c)
  have hsqrt :
      Real.sqrt (x.1.targetGamma x.2 * capRatioMax G π c *
          ballEntropyProfile π (shadowGraph G c)) ≤
        Real.sqrt (x.1.targetGamma x.2 * capRatioMax G π c *
          (3 * (1 + Real.log (x.1.n : ℝ)) / Real.log (2 + Real.log (x.1.n : ℝ)))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hXi hnn)
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  exact ⟨hbal, by nlinarith⟩

/-- Balanced-expansion form of `accepts_uniform_logLog` at `κ = 1 / α`: competes with
`√(balancedExpansion α · M_{c/π} · (log n / log log n))`. -/
theorem accepts_uniform_logLog_balanced (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    {α : ℝ} (hα : 0 < α) (hk : x.1.kappaNum ≠ 0) (hκα : x.1.κ = 1 / α)
    (hex : ∃ S₀ : Finset (Fin x.1.n),
      α ≤ (x.1.toMeasure x.2).measure S₀ ∧ α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let c := x.1.toCapacities x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    α / cutBalanceConst ≤ min (π.measure S) (π.measure Sᶜ) ∧
      expansion G π c S ≤
        2 * cutExpansionConst *
          Real.sqrt (balancedExpansion α G π c * capRatioMax G π c *
            (3 * (1 + Real.log (x.1.n : ℝ)) / Real.log (2 + Real.log (x.1.n : ℝ)))) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  obtain ⟨hbal, hexp⟩ :=
    DirectedCutInput.accepts_vs_balancedExpansion x y hacc hα hk hκα hex
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set c := x.1.toCapacities x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hbal_nn : 0 ≤ balancedExpansion α G π c := by
    obtain ⟨S₀, hS₀, hS₀c⟩ := hex
    unfold balancedExpansion
    refine le_csInf ⟨expansion G π c S₀, S₀, hS₀, hS₀c, rfl⟩ ?_
    rintro r ⟨S', _, _, rfl⟩
    exact expansion_nonneg G π c S'
  have hXi := ballEntropyProfile_uniform_logLog x.2.n_ge_two hπ (shadowGraph G c)
  have hnn : 0 ≤ balancedExpansion α G π c * capRatioMax G π c :=
    mul_nonneg hbal_nn (capRatioMax_nonneg G π c)
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hXi hnn)
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  exact ⟨hbal, by nlinarith⟩

/-- Polynomial ball-growth specialization of `DirectedCutInput.accepts`: when the shadow
graph `Γ_c` satisfies `π(B_{Γ_c}(v, r)) ≤ C r^D π(v)` for all `r ≥ 1` (`C ≥ 1`, `D ≥ 1`),
the ball-entropy profile is bounded by `ln C + 3 D`, yielding a `√(ln C + 3 D)` factor. -/
theorem accepts_polyBallGrowth (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {C : ℝ} {D : ℕ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hgrow : ∀ r : ℕ, 1 ≤ r → ∀ v : Fin x.1.n,
      (x.1.toMeasure x.2).measure
        (ball (shadowGraph x.1.toDigraph (x.1.toCapacities x.2)) v r) ≤
        C * (r : ℝ) ^ D * (x.1.toMeasure x.2) v) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let c := x.1.toCapacities x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    1 / (cutBalanceConst * x.1.effKappa) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      expansion G π c S ≤
        cutExpansionConst *
          Real.sqrt (x.1.targetGamma x.2 * capRatioMax G π c * (Real.log C + 3 * (D : ℝ))) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  obtain ⟨_, hbal, hexp⟩ := hacc
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set c := x.1.toCapacities x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hXi := ballEntropyProfile_le_of_polyBallGrowth π (shadowGraph G c) hC hD hgrow
  have hnn : 0 ≤ x.1.targetGamma x.2 * capRatioMax G π c :=
    mul_nonneg x.2.targetGamma_nonneg (capRatioMax_nonneg G π c)
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hXi hnn)
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  exact ⟨hbal, by nlinarith⟩

/-- Balanced-expansion form of `accepts_polyBallGrowth` at `κ = 1 / α`: competes with
`√(balancedExpansion α · M_{c/π} · (ln C + 3 D))`. -/
theorem accepts_polyBallGrowth_balanced (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {C : ℝ} {D : ℕ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hgrow : ∀ r : ℕ, 1 ≤ r → ∀ v : Fin x.1.n,
      (x.1.toMeasure x.2).measure
        (ball (shadowGraph x.1.toDigraph (x.1.toCapacities x.2)) v r) ≤
        C * (r : ℝ) ^ D * (x.1.toMeasure x.2) v)
    {α : ℝ} (hα : 0 < α) (hk : x.1.kappaNum ≠ 0) (hκα : x.1.κ = 1 / α)
    (hex : ∃ S₀ : Finset (Fin x.1.n),
      α ≤ (x.1.toMeasure x.2).measure S₀ ∧ α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let c := x.1.toCapacities x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    α / cutBalanceConst ≤ min (π.measure S) (π.measure Sᶜ) ∧
      expansion G π c S ≤
        2 * cutExpansionConst *
          Real.sqrt (balancedExpansion α G π c * capRatioMax G π c *
            (Real.log C + 3 * (D : ℝ))) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  obtain ⟨hbal, hexp⟩ :=
    DirectedCutInput.accepts_vs_balancedExpansion x y hacc hα hk hκα hex
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set c := x.1.toCapacities x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hbal_nn : 0 ≤ balancedExpansion α G π c := by
    obtain ⟨S₀, hS₀, hS₀c⟩ := hex
    unfold balancedExpansion
    refine le_csInf ⟨expansion G π c S₀, S₀, hS₀, hS₀c, rfl⟩ ?_
    rintro r ⟨S', _, _, rfl⟩
    exact expansion_nonneg G π c S'
  have hXi := ballEntropyProfile_le_of_polyBallGrowth π (shadowGraph G c) hC hD hgrow
  have hnn : 0 ≤ balancedExpansion α G π c * capRatioMax G π c :=
    mul_nonneg hbal_nn (capRatioMax_nonneg G π c)
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hXi hnn)
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  exact ⟨hbal, by nlinarith⟩

/-! ## Word-RAM Lifts for `TDirectedSpectralCut` -/

/-- Word-RAM forest separator corollary: any solver for `TDirectedSpectralCut` produces
constant-fraction balanced `O(√n + n δ)` vertex separators on every bidirected forest
under uniform measure and vertex capacities at `κ = 5/3`. -/
theorem tDirectedSpectralCut_forest_separator (a : ℕ) (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → Γ.IsAcyclic →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        3 / (5 * cutBalanceConst) ≤
            min ((x.1.toMeasure x.2).measure (Output.cutSet y))
              ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
          directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
            16 * cutExpansionConst / Real.sqrt (x.1.n : ℝ) + cutExpansionConst * x.1.δ ∧
          min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
              ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
            16 * cutExpansionConst * Real.sqrt (x.1.n : ℝ) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  h.mono (fun x y hacc => ⟨hacc, fun {_Γ} hbi hΓ hπ hc hk hκ =>
    accepts_forest_separator x y hacc hbi hΓ hπ hc hk hκ⟩)

/-- Word-RAM bounded-genus separator corollary: any solver for `TDirectedSpectralCut`
produces constant-fraction balanced `O(√(C_g g n) + n δ)` vertex separators on bidirected
bounded-genus graphs without being given the genus parameter `g`. -/
theorem tDirectedSpectralCut_boundedGenus_separator (a : ℕ) (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {g C_g : ℝ}, 1 ≤ g → g ≤ (x.1.n : ℝ) → 0 ≤ C_g →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) + 12 * g →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
            lambda2Star (Γ.comap ι) μ ≤ C_g * g * (2 / (x.1.n : ℝ))) →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst * Real.sqrt (C_g * g / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst * Real.sqrt (C_g * g * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  h.mono (fun x y hacc => ⟨hacc, fun hn4 {_Γ} hbi hπ hc hk hκ {_g _Cg} hg1 hgn hCg heuler hhered =>
    accepts_boundedGenus_separator x y hacc hn4 hbi hπ hc hk hκ hg1 hgn hCg heuler hhered⟩)

/-- Word-RAM `K_h`-minor-free separator corollary: any solver for `TDirectedSpectralCut`
produces constant-fraction balanced `O(h log h √n + n δ)` vertex separators on bidirected
`K_h`-minor-free graphs. -/
theorem tDirectedSpectralCut_minorFree_separator (a : ℕ) (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h_cl C_e C_lam : ℝ}, 3 ≤ h_cl → 1 ≤ C_e → 0 ≤ C_lam →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
            2 * C_e * h_cl * Real.sqrt (Real.log h_cl) * (x.1.n : ℝ) →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
            lambda2Star (Γ.comap ι) μ ≤ C_lam * h_cl ^ 2 * Real.log h_cl * (2 / (x.1.n : ℝ))) →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
                (h_cl * Real.log h_cl / Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
                (h_cl * Real.log h_cl * Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  h.mono (fun x y hacc => ⟨hacc,
    fun hn4 {_Γ} hbi hπ hc hk hκ {_h _Ce _Clam} hh3 hCe1 hClam hkt hhered =>
      accepts_minorFree_separator_simplified
        x y hacc hn4 hbi hπ hc hk hκ hh3 hCe1 hClam hkt hhered⟩)

end Formalgo.Algorithms.DirectedSpectralCuts.Math

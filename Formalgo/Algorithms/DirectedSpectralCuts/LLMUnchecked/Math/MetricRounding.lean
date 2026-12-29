import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.LineEmbeddingTransfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Rounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec

set_option linter.all false

/-!
# Vertex-Weighted Metric & Unified Rounding Theorems (`MetricRounding.lean`)

Pure-mathematics formalization of vertex-weighted shortest-path metric rounding
and unified separator guarantees for `κ`-balanced embeddings:

1. **Vertex-Weighted Threshold Sweep (`vertexDist_threshold_sweep_exists`)**:
   For any edge-Lipschitz `h` with respect to `ℓ ≥ 0` on `Γ` and any `a < b`, finite
   telescoping over sorted breakpoints produces `θ ∈ (a, b)` whose interval separator
   `S_θ = {v | |h(v) - θ| ≤ ℓ(v) / 2}` separates `{v | h(v) < θ - ℓ(v)/2}` from
   `{v | h(v) > θ + ℓ(v)/2}` and satisfies `|S_θ| ≤ (∑_v ℓ(v)) / (b - a)`.
2. **Heavy-Ball Elimination via Random-Source Dijkstra
   (`heavyBall_singleSource_dijkstra_sep`, `heavyBall_radiusEighth_dijkstra_sep`)**:
   If a subset `K` of `π`-mass at least `1 / 2` has `vertexDist Γ ℓ`-diameter at most
   `1 / 4` (in particular, any radius-`1 / 8` ball of `π`-mass at least `1 / 2`), then
   running single-source shortest paths from ANY `v₀ ∈ K` yields a
   `(1 - 1 / (8 κ))`-component separator of size at most `4 L`.
3. **Quantile-Gap Sweep (`quantileGap_singleSource_dijkstra_sep`, `maxQuantileGap_sep`)**:
   Any `(a, b)` quantile gap at balance `α ∈ (0, 1/2]` from any source `v₀` yields a
   `(1 - α)`-component separator of size at most `L / (b - a)`.
4. **Vertex-Weighted Local-Doubling Ball-Growing
   (`ballGrowing_localDoubling_sep`, `ballGrowing_vertexWeighted_sep`)**:
   If every radius-`1 / 8` ball in `(Γ, vertexDist Γ ℓ)` has `π`-mass `< 1 / 2`, finite
   logarithmic telescoping over absorbed vertex volume produces a `1 / 2`-component
   separator of size at most `16 Λ L` under local doubling `exp Λ`, and unconditionally
   at most `16 log(n + 1) L`.
5. **Padded-Decomposition + Heavy-Ball Bridge (`HasPaddedVertexDecomp`,
   `paddedDecomp_plus_heavyBall_sep`)**:
   Any `(1 / 8, β)`-padded vertex decomposition yields a `(1 - 1 / (8 κ))`-component
   separator of size at most `8 max 1 β L`.
6. **Unified Rounding (`unifiedRoundingParam`, `unified_rounding_exists`,
   `unified_rounding_with_paddedDecomp`)**:
   Unconditionally achieves the explicit minimum of per-vertex degree Rademacher rounding,
   heavy-ball Dijkstra elimination, quantile-gap Dijkstra sweeping, and vertex-weighted
   ball-growing.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Section 1: Vertex-Weighted Threshold Sweep -/

section ThresholdSweep

open Classical in
/-- Left side of the vertex-weighted threshold sweep at `θ`: `{v | h v < θ - ℓ v / 2}`. -/
noncomputable def threshA {n : ℕ} (h ℓ : Fin n → ℝ) (θ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => h v < θ - ℓ v / 2)

open Classical in
/-- Separator of the vertex-weighted threshold sweep at `θ`: `{v | |h v - θ| ≤ ℓ v / 2}`. -/
noncomputable def threshS {n : ℕ} (h ℓ : Fin n → ℝ) (θ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => |h v - θ| ≤ ℓ v / 2)

open Classical in
/-- Right side of the vertex-weighted threshold sweep at `θ`: `{v | θ + ℓ v / 2 < h v}`. -/
noncomputable def threshB {n : ℕ} (h ℓ : Fin n → ℝ) (θ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => θ + ℓ v / 2 < h v)

theorem thresh_partition {n : ℕ} (Γ : SimpleGraph (Fin n)) {h ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (hLip : IsEdgeVertexLip Γ ℓ h) (θ : ℝ) :
    Disjoint (threshA h ℓ θ) (threshS h ℓ θ) ∧
    Disjoint (threshA h ℓ θ) (threshB h ℓ θ) ∧
    Disjoint (threshS h ℓ θ) (threshB h ℓ θ) ∧
    threshA h ℓ θ ∪ threshS h ℓ θ ∪ threshB h ℓ θ = Finset.univ ∧
    ∀ u ∈ threshA h ℓ θ, ∀ v ∈ threshB h ℓ θ, ¬ Γ.Adj u v := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvA hvS
    have h1 := (Finset.mem_filter.mp hvA).2
    have h2 := (abs_le.mp (Finset.mem_filter.mp hvS).2).1
    linarith
  · rw [Finset.disjoint_left]
    intro v hvA hvB
    have h1 := (Finset.mem_filter.mp hvA).2
    have h2 := (Finset.mem_filter.mp hvB).2
    linarith [hℓ v]
  · rw [Finset.disjoint_left]
    intro v hvS hvB
    have h1 := (abs_le.mp (Finset.mem_filter.mp hvS).2).2
    have h2 := (Finset.mem_filter.mp hvB).2
    linarith
  · ext v
    simp only [Finset.mem_union, threshA, threshS, threshB, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true, abs_le]
    by_cases h1 : h v < θ - ℓ v / 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : θ + ℓ v / 2 < h v
      · exact Or.inr h2
      · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  · intro u huA v hvB huv
    have hu := (Finset.mem_filter.mp huA).2
    have hv := (Finset.mem_filter.mp hvB).2
    have hlip := (abs_le.mp (hLip u v huv)).1
    linarith

private theorem pi_measure_mono {n : ℕ} (π : ProbMeasure n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    π.measure S ≤ π.measure T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => le_of_lt (π.pos v))

/-- If `(A, S, B)` partitions `Finset.univ` with no `Γ`-edge between `A` and `B`, then every
connected component of `Γ - S` lies entirely inside `A` or entirely inside `B`. -/
theorem compVerts_subset_left_or_right {n : ℕ} (Γ : SimpleGraph (Fin n))
    {A S B : Finset (Fin n)}
    (_hAS : Disjoint A S) (hAB : Disjoint A B) (_hSB : Disjoint S B)
    (huniv : A ∪ S ∪ B = Finset.univ)
    (hnoEdge : ∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v)
    (c : (Γ.induce {v : Fin n | v ∉ S}).ConnectedComponent) :
    compVerts Γ S c ⊆ A ∨ compVerts Γ S c ⊆ B := by
  classical
  have hmem_AB : ∀ v : Fin n, v ∉ S → v ∈ A ∨ v ∈ B := by
    intro v hvS
    have hv : v ∈ A ∪ S ∪ B := huniv ▸ Finset.mem_univ v
    simp only [Finset.mem_union] at hv
    rcases hv with (hA | hS) | hB
    · exact Or.inl hA
    · exact absurd hS hvS
    · exact Or.inr hB
  have hwalk_stay : ∀ {u v : {x : Fin n // x ∉ S}},
      (Γ.induce {x : Fin n | x ∉ S}).Walk u v → (u.1 ∈ A ↔ v.1 ∈ A) := by
    intro u v p
    induction p with
    | nil => exact Iff.rfl
    | @cons a b _ hadj _ ih =>
      have hadj' : Γ.Adj a.1 b.1 := hadj
      have hstep : a.1 ∈ A ↔ b.1 ∈ A := by
        constructor
        · intro haA
          rcases hmem_AB b.1 b.2 with hbA | hbB
          · exact hbA
          · exact absurd hadj' (hnoEdge a.1 haA b.1 hbB)
        · intro hbA
          rcases hmem_AB a.1 a.2 with haA | haB
          · exact haA
          · exact absurd hadj'.symm (hnoEdge b.1 hbA a.1 haB)
      exact hstep.trans ih
  obtain ⟨⟨w, hwS⟩, hw⟩ := c.exists_rep
  rcases hmem_AB w hwS with hwA | hwB
  · left
    intro v hv
    obtain ⟨hvS, hcv⟩ := (Finset.mem_filter.mp hv).2
    have hreach : (Γ.induce {x : Fin n | x ∉ S}).Reachable ⟨w, hwS⟩ ⟨v, hvS⟩ :=
      SimpleGraph.ConnectedComponent.exact (hw.trans hcv.symm)
    obtain ⟨p⟩ := hreach
    exact (hwalk_stay p).mp hwA
  · right
    intro v hv
    obtain ⟨hvS, hcv⟩ := (Finset.mem_filter.mp hv).2
    have hreach : (Γ.induce {x : Fin n | x ∉ S}).Reachable ⟨w, hwS⟩ ⟨v, hvS⟩ :=
      SimpleGraph.ConnectedComponent.exact (hw.trans hcv.symm)
    obtain ⟨p⟩ := hreach
    have hv_notA : v ∉ A := fun hvA =>
      Finset.disjoint_left.mp hAB ((hwalk_stay p).mpr hvA) hwB
    rcases hmem_AB v hvS with hvA | hvB
    · exact absurd hvA hv_notA
    · exact hvB

/-- Component `π`-mass bound for a threshold separator `threshS h ℓ θ` separating `K` (`h ≤ a`)
from `M` (`b ≤ h`) when `a < θ < b`. -/
theorem threshS_comp_measure_le {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {h ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (hLip : IsEdgeVertexLip Γ ℓ h)
    {a b θ : ℝ} (haθ : a < θ) (hθb : θ < b)
    {K M : Finset (Fin n)} (hK : ∀ v ∈ K, h v ≤ a) (hM : ∀ v ∈ M, b ≤ h v)
    (c : (Γ.induce {v : Fin n | v ∉ threshS h ℓ θ}).ConnectedComponent) :
    π.measure (compVerts Γ (threshS h ℓ θ) c) ≤ 1 - min (π.measure K) (π.measure M) := by
  obtain ⟨hAS, hAB, hSB, huniv, hnoEdge⟩ := thresh_partition Γ hℓ hLip θ
  have hKM_disj_A : Disjoint (threshA h ℓ θ) M := by
    rw [Finset.disjoint_left]
    intro v hvA hvM
    have h1 := (Finset.mem_filter.mp hvA).2
    have h2 := hM v hvM
    linarith [hℓ v]
  have hKM_disj_B : Disjoint (threshB h ℓ θ) K := by
    rw [Finset.disjoint_left]
    intro v hvB hvK
    have h1 := (Finset.mem_filter.mp hvB).2
    have h2 := hK v hvK
    linarith [hℓ v]
  rcases compVerts_subset_left_or_right Γ hAS hAB hSB huniv hnoEdge c with hsubA | hsubB
  · have hsubMc : compVerts Γ (threshS h ℓ θ) c ⊆ Mᶜ :=
      Finset.subset_compl_iff_disjoint_right.mpr (Finset.disjoint_of_subset_left hsubA hKM_disj_A)
    have h1 : π.measure (compVerts Γ (threshS h ℓ θ) c) ≤ π.measure Mᶜ :=
      pi_measure_mono π hsubMc
    rw [π.measure_compl M] at h1
    linarith [min_le_right (π.measure K) (π.measure M)]
  · have hsubKc : compVerts Γ (threshS h ℓ θ) c ⊆ Kᶜ :=
      Finset.subset_compl_iff_disjoint_right.mpr (Finset.disjoint_of_subset_left hsubB hKM_disj_B)
    have h1 : π.measure (compVerts Γ (threshS h ℓ θ) c) ≤ π.measure Kᶜ :=
      pi_measure_mono π hsubKc
    rw [π.measure_compl K] at h1
    linarith [min_le_left (π.measure K) (π.measure M)]

/-- Finite telescoping sum of adjacent differences along `x : Fin M → ℝ`. -/
private theorem fin_telescope_subrange {M : ℕ} (x : Fin M → ℝ)
    {p q : ℕ} (hpq : p ≤ q) (hq : q < M) :
    ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter (fun i => p ≤ i.val ∧ i.val < q),
      (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) =
      x ⟨q, hq⟩ - x ⟨p, by omega⟩ := by
  induction q with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0
    simp
  | succ q ih =>
    rcases eq_or_lt_of_le hpq with heq | hlt
    · subst heq
      have hemp : (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => q + 1 ≤ i.val ∧ i.val < q + 1) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, sub_self]
    · have hpq' : p ≤ q := by omega
      have hq' : q < M := by omega
      let iq : Fin (M - 1) := ⟨q, by omega⟩
      have hsplit : (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => p ≤ i.val ∧ i.val < q + 1) =
          insert iq ((Finset.univ : Finset (Fin (M - 1))).filter
            (fun i => p ≤ i.val ∧ i.val < q)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, iq]
        omega
      have hnot : iq ∉ (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => p ≤ i.val ∧ i.val < q) := by
        simp [iq]
      rw [hsplit, Finset.sum_insert hnot, ih hpq' hq']
      dsimp only [iq]
      ring

/-- Finite telescoping sum of adjacent differences over a sub-interval `[lo, hi]`
whose endpoints belong to the range of `x : Fin M ↪o ℝ`. -/
private theorem fin_telescope_interval {M : ℕ} (x : Fin M ↪o ℝ) {lo hi : ℝ}
    (hlo : ∃ p : Fin M, x p = lo) (hhi : ∃ q : Fin M, x q = hi) (hle : lo ≤ hi) :
    ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
      (fun i => lo ≤ x ⟨i.val, by omega⟩ ∧ x ⟨i.val + 1, by omega⟩ ≤ hi),
      (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) = hi - lo := by
  obtain ⟨p, rfl⟩ := hlo
  obtain ⟨q, rfl⟩ := hhi
  have hpq : p.val ≤ q.val := x.le_iff_le.mp hle
  have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter
      (fun i => x p ≤ x ⟨i.val, by omega⟩ ∧ x ⟨i.val + 1, by omega⟩ ≤ x q) =
      (Finset.univ : Finset (Fin (M - 1))).filter (fun i => p.val ≤ i.val ∧ i.val < q.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x.le_iff_le, Fin.le_def]
    omega
  rw [hfilt]
  exact fin_telescope_subrange x hpq q.isLt

/-- Extract a strictly increasing enumeration `x : Fin M ↪o ℝ` of a finite breakpoint set
`P` containing `a < b` and bounded inside `[a, b]`. -/
private theorem sorted_grid_on_Icc (P : Finset ℝ) {a b : ℝ}
    (haP : a ∈ P) (hbP : b ∈ P) (hab : a < b)
    (hsub : ∀ t ∈ P, a ≤ t ∧ t ≤ b) :
    ∃ (M : ℕ) (hM : 2 ≤ M) (x : Fin M ↪o ℝ),
      x ⟨0, by omega⟩ = a ∧
      x ⟨M - 1, by omega⟩ = b ∧
      (∀ t ∈ P, ∃ j : Fin M, x j = t) ∧
      (∀ j : Fin M, x j ∈ P) ∧
      (∀ (i : Fin (M - 1)) (t : ℝ), t ∈ P →
        x ⟨i.val, by omega⟩ < t → x ⟨i.val + 1, by omega⟩ ≤ t) := by
  classical
  let M := P.card
  let e : Fin M ≃o P := P.orderIsoOfFin rfl
  let x : Fin M ↪o ℝ := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hmem : ∀ t ∈ P, ∃ j : Fin M, x j = t := fun t ht =>
    ⟨e.symm ⟨t, ht⟩, by simp [x]⟩
  have hx_mem : ∀ j : Fin M, x j ∈ P := fun j => (e j).2
  have hM : 2 ≤ M := by
    have hsub2 : ({a, b} : Finset ℝ) ⊆ P := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hcard2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hab)
    calc 2 = ({a, b} : Finset ℝ).card := hcard2.symm
      _ ≤ P.card := Finset.card_le_card hsub2
  have hx0 : x ⟨0, by omega⟩ = a := by
    obtain ⟨j, hj⟩ := hmem a haP
    apply le_antisymm
    · rw [← hj]
      exact x.monotone (show (⟨0, by omega⟩ : Fin M) ≤ j from Nat.zero_le j.val)
    · exact (hsub (x ⟨0, by omega⟩) (hx_mem ⟨0, by omega⟩)).1
  have hxlast : x ⟨M - 1, by omega⟩ = b := by
    obtain ⟨j, hj⟩ := hmem b hbP
    apply le_antisymm
    · exact (hsub (x ⟨M - 1, by omega⟩) (hx_mem ⟨M - 1, by omega⟩)).2
    · rw [← hj]
      exact x.monotone (show j ≤ ⟨M - 1, by omega⟩ by change j.val ≤ M - 1; omega)
  have hstep : ∀ (i : Fin (M - 1)) (t : ℝ), t ∈ P →
      x ⟨i.val, by omega⟩ < t → x ⟨i.val + 1, by omega⟩ ≤ t := by
    intro i t htP hlt
    obtain ⟨j, rfl⟩ := hmem t htP
    have hij : (⟨i.val, by omega⟩ : Fin M) < j := x.lt_iff_lt.mp hlt
    have hij' : (⟨i.val + 1, by omega⟩ : Fin M) ≤ j := by
      change i.val + 1 ≤ j.val
      change i.val < j.val at hij
      omega
    exact x.monotone hij'
  exact ⟨M, hM, x, hx0, hxlast, hmem, hx_mem, hstep⟩

/-- **Vertex-Weighted Threshold Sweep Lemma** (`vertexDist_threshold_sweep_exists`):
for any edge-Lipschitz `h : Fin n → ℝ` with respect to `ℓ ≥ 0` on `Γ` and any `a < b`,
there exists `θ ∈ (a, b)` such that:
1. `(threshA h ℓ θ, threshS h ℓ θ, threshB h ℓ θ)` partitions `Finset.univ` with no
   `Γ`-edge between `threshA` and `threshB`;
2. `((threshS h ℓ θ).card : ℝ) ≤ (∑ v, ℓ v) / (b - a)`;
3. for any `K, M` with `h ≤ a` on `K` and `b ≤ h` on `M` and any probability measure `π`,
   every connected component of `Γ - threshS h ℓ θ` has `π`-mass at most
   `1 - min (π.measure K) (π.measure M)`. -/
theorem vertexDist_threshold_sweep_exists {n : ℕ} (Γ : SimpleGraph (Fin n))
    {h ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (hLip : IsEdgeVertexLip Γ ℓ h)
    {a b : ℝ} (hab : a < b) :
    ∃ θ : ℝ, a < θ ∧ θ < b ∧
      ((threshS h ℓ θ).card : ℝ) ≤ (∑ v : Fin n, ℓ v) / (b - a) ∧
      (∀ (π : ProbMeasure n) (K M : Finset (Fin n)),
        (∀ v ∈ K, h v ≤ a) → (∀ v ∈ M, b ≤ h v) →
        ∀ c : (Γ.induce {v : Fin n | v ∉ threshS h ℓ θ}).ConnectedComponent,
          π.measure (compVerts Γ (threshS h ℓ θ) c) ≤
            1 - min (π.measure K) (π.measure M)) := by
  classical
  let rawP : Finset ℝ :=
    ({a, b} : Finset ℝ) ∪
      Finset.univ.image (fun v : Fin n => h v - ℓ v / 2) ∪
      Finset.univ.image (fun v : Fin n => h v + ℓ v / 2)
  let P : Finset ℝ := rawP.filter (fun t => a ≤ t ∧ t ≤ b)
  have haP : a ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), le_rfl, le_of_lt hab⟩
  have hbP : b ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), le_of_lt hab, le_rfl⟩
  have hsubP : ∀ t ∈ P, a ≤ t ∧ t ≤ b := fun t ht => (Finset.mem_filter.mp ht).2
  obtain ⟨M, hM, x, hx0, hxlast, hmem, hx_mem, hstep⟩ :=
    sorted_grid_on_Icc P haP hbP hab hsubP
  let L_end : Fin (M - 1) → ℝ := fun i => x ⟨i.val, by omega⟩
  let R_end : Fin (M - 1) → ℝ := fun i => x ⟨i.val + 1, by omega⟩
  let mid : Fin (M - 1) → ℝ := fun i => (L_end i + R_end i) / 2
  have hlen_pos : ∀ i : Fin (M - 1), 0 < R_end i - L_end i := by
    intro i
    have hlt : L_end i < R_end i := x.lt_iff_lt.mpr (by change i.val < i.val + 1; omega)
    linarith
  have hmid_in : ∀ i : Fin (M - 1), a < mid i ∧ mid i < b := by
    intro i
    have h1 : a ≤ L_end i := (hsubP _ (hx_mem ⟨i.val, by omega⟩)).1
    have h2 : R_end i ≤ b := (hsubP _ (hx_mem ⟨i.val + 1, by omega⟩)).2
    have h3 := hlen_pos i
    constructor <;> dsimp only [mid] <;> linarith
  -- Key interval containment: if `v ∈ threshS h ℓ (mid i)`, then
  -- `[L_end i, R_end i] ⊆ [h v - ℓ v/2, h v + ℓ v/2]`.
  have hcontain : ∀ (v : Fin n) (i : Fin (M - 1)),
      v ∈ threshS h ℓ (mid i) →
      h v - ℓ v / 2 ≤ L_end i ∧ R_end i ≤ h v + ℓ v / 2 := by
    intro v i hvS
    have habs := abs_le.mp (Finset.mem_filter.mp hvS).2
    have hlo_mid : h v - ℓ v / 2 ≤ mid i := by linarith
    have hhi_mid : mid i ≤ h v + ℓ v / 2 := by linarith
    have hL_ge : a ≤ L_end i := (hsubP _ (hx_mem ⟨i.val, by omega⟩)).1
    have hR_le : R_end i ≤ b := (hsubP _ (hx_mem ⟨i.val + 1, by omega⟩)).2
    have hgap := hlen_pos i
    constructor
    · by_contra hlt
      push Not at hlt
      have hmem_lo : h v - ℓ v / 2 ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ v))),
         by linarith, by dsimp only [mid] at hlo_mid; linarith⟩
      have hge := hstep i (h v - ℓ v / 2) hmem_lo hlt
      dsimp only [mid] at hlo_mid
      linarith
    · by_contra hgt
      push Not at hgt
      have hmem_hi : h v + ℓ v / 2 ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),
         by dsimp only [mid] at hhi_mid; linarith, by linarith⟩
      have hge := hstep i (h v + ℓ v / 2) hmem_hi (by dsimp only [mid] at hhi_mid; linarith)
      linarith
  -- Per-vertex total covered length is at most `ℓ v`.
  have hper_v : ∀ v : Fin n,
      (∑ i : Fin (M - 1), if v ∈ threshS h ℓ (mid i) then R_end i - L_end i else 0) ≤ ℓ v := by
    intro v
    by_cases hex : ∃ i : Fin (M - 1), v ∈ threshS h ℓ (mid i)
    · obtain ⟨i₀, hi₀⟩ := hex
      have hc₀ := hcontain v i₀ hi₀
      have hL₀ := hsubP _ (hx_mem ⟨i₀.val, by omega⟩)
      have hR₀ := hsubP _ (hx_mem ⟨i₀.val + 1, by omega⟩)
      let loV : ℝ := max a (h v - ℓ v / 2)
      let hiV : ℝ := min b (h v + ℓ v / 2)
      have hloV_P : loV ∈ P := by
        dsimp only [loV]
        rcases le_total a (h v - ℓ v / 2) with h1 | h1
        · rw [max_eq_right h1]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ v))), h1, by linarith⟩
        · rw [max_eq_left h1]; exact haP
      have hhiV_P : hiV ∈ P := by
        dsimp only [hiV]
        rcases le_total b (h v + ℓ v / 2) with h1 | h1
        · rw [min_eq_left h1]; exact hbP
        · rw [min_eq_right h1]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),
             by linarith, h1⟩
      have hlo_le_hi : loV ≤ hiV := by
        dsimp only [loV, hiV]
        exact max_le (le_min (le_of_lt hab) (by linarith [hℓ v]))
          (le_min (by linarith [hℓ v]) (by linarith [hℓ v]))
      have hsub_sum :
          (∑ i : Fin (M - 1), if v ∈ threshS h ℓ (mid i) then R_end i - L_end i else 0) ≤
          ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
            (fun i => loV ≤ L_end i ∧ R_end i ≤ hiV), (R_end i - L_end i) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => le_of_lt (hlen_pos i))
        intro i hi
        have hvS := (Finset.mem_filter.mp hi).2
        have hc := hcontain v i hvS
        have hLi := hsubP _ (hx_mem ⟨i.val, by omega⟩)
        have hRi := hsubP _ (hx_mem ⟨i.val + 1, by omega⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          max_le hLi.1 hc.1, le_min hRi.2 hc.2⟩
      have htel : ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter
          (fun i => loV ≤ L_end i ∧ R_end i ≤ hiV), (R_end i - L_end i) = hiV - loV :=
        fin_telescope_interval x (hmem loV hloV_P) (hmem hiV hhiV_P) hlo_le_hi
      have hdiff_le : hiV - loV ≤ ℓ v := by
        dsimp only [loV, hiV]
        have h1 : min b (h v + ℓ v / 2) ≤ h v + ℓ v / 2 := min_le_right _ _
        have h2 : h v - ℓ v / 2 ≤ max a (h v - ℓ v / 2) := le_max_right _ _
        linarith
      linarith
    · push Not at hex
      have hzero :
          (∑ i : Fin (M - 1), if v ∈ threshS h ℓ (mid i) then R_end i - L_end i else 0) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [if_neg (hex i)])
      rw [hzero]
      exact hℓ v
  -- Total weighted sum of `|S(mid i)|` is at most `∑ v, ℓ v`.
  have hsum_total : ∑ i : Fin (M - 1), (R_end i - L_end i) * ((threshS h ℓ (mid i)).card : ℝ) ≤
      ∑ v : Fin n, ℓ v := by
    have heq : ∑ i : Fin (M - 1), (R_end i - L_end i) * ((threshS h ℓ (mid i)).card : ℝ) =
        ∑ v : Fin n, ∑ i : Fin (M - 1),
          if v ∈ threshS h ℓ (mid i) then R_end i - L_end i else 0 := by
      have hrow : ∀ i : Fin (M - 1),
          (R_end i - L_end i) * ((threshS h ℓ (mid i)).card : ℝ) =
            ∑ v : Fin n, if v ∈ threshS h ℓ (mid i) then R_end i - L_end i else 0 := by
        intro i
        have hf : Finset.univ.filter (fun v => v ∈ threshS h ℓ (mid i)) = threshS h ℓ (mid i) := by
          ext v; simp
        rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp_rw [hrow]
      exact Finset.sum_comm
    rw [heq]
    exact Finset.sum_le_sum (fun v _ => hper_v v)
  -- Sum of interval lengths equals `b - a`.
  have hsum_len : ∑ i : Fin (M - 1), (R_end i - L_end i) = b - a := by
    have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter
        (fun i => 0 ≤ i.val ∧ i.val < M - 1) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, i.isLt, and_self]
    have htel := fin_telescope_subrange x (show 0 ≤ M - 1 by omega) (show M - 1 < M by omega)
    rw [hfilt, hx0, hxlast] at htel
    exact htel
  -- Pigeonhole: some `i` achieves `|S(mid i)| ≤ (∑ v, ℓ v) / (b - a)`.
  have hex_i : ∃ i : Fin (M - 1),
      ((threshS h ℓ (mid i)).card : ℝ) ≤ (∑ v : Fin n, ℓ v) / (b - a) := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (Fin (M - 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hstrict : ∑ i : Fin (M - 1), (R_end i - L_end i) * ((∑ v : Fin n, ℓ v) / (b - a)) <
        ∑ i : Fin (M - 1), (R_end i - L_end i) * ((threshS h ℓ (mid i)).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne (fun i _ => mul_lt_mul_of_pos_left (hall i) (hlen_pos i))
    rw [← Finset.sum_mul, hsum_len,
      mul_div_cancel₀ _ (ne_of_gt (by linarith : 0 < b - a))] at hstrict
    linarith
  obtain ⟨i, hi⟩ := hex_i
  exact ⟨mid i, (hmid_in i).1, (hmid_in i).2, hi,
    fun π K M hK hM c => threshS_comp_measure_le Γ π hℓ hLip (hmid_in i).1 (hmid_in i).2 hK hM c⟩

end ThresholdSweep

/-! ## Section 2: Vertex Balls, Truncated Shortest-Path Distance & Euclidean Walk Bound -/

section VertexBalls

open Classical in
/-- Reachable closed ball of radius `r` around `v` in `(Γ, vertexDist Γ ℓ)`. -/
noncomputable def vertexBall {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (v : Fin n) (r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun u => Γ.Reachable v u ∧ vertexDist Γ ℓ v u ≤ r)

theorem mem_vertexBall_self {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (v : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    v ∈ vertexBall Γ ℓ v r := by
  classical
  simp [vertexBall, vertexDist_self Γ hℓ v, hr]

theorem vertexBall_diam_le {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (v₀ : Fin n) (r : ℝ) :
    ∀ u ∈ vertexBall Γ ℓ v₀ r, ∀ w ∈ vertexBall Γ ℓ v₀ r,
      Γ.Reachable u w ∧ vertexDist Γ ℓ u w ≤ 2 * r := by
  classical
  intro u hu w hw
  obtain ⟨hru, hdu⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨hrw, hdw⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨hru.symm.trans hrw, ?_⟩
  have htri := vertexDist_triangle Γ hℓ hru.symm hrw
  rw [vertexDist_symm Γ ℓ u v₀] at htri
  linarith

open Classical in
/-- Single-source shortest-path distance from `v₀` truncated at `R_cap` (with unreachable
vertices mapped to `R_cap`). Always edge-Lipschitz even on disconnected graphs. -/
noncomputable def truncVertexDist {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (v₀ : Fin n) (R_cap : ℝ) (u : Fin n) : ℝ :=
  if Γ.Reachable v₀ u then min R_cap (vertexDist Γ ℓ v₀ u) else R_cap

theorem truncVertexDist_isEdgeVertexLip {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (v₀ : Fin n) (R_cap : ℝ) :
    IsEdgeVertexLip Γ ℓ (truncVertexDist Γ ℓ v₀ R_cap) := by
  classical
  intro u w huw
  by_cases hru : Γ.Reachable v₀ u
  · have hrw : Γ.Reachable v₀ w := hru.trans huw.reachable
    unfold truncVertexDist
    rw [if_pos hru, if_pos hrw]
    have htri1 : vertexDist Γ ℓ v₀ u ≤ vertexDist Γ ℓ v₀ w + (ℓ u + ℓ w) / 2 := by
      have h1 := vertexDist_triangle Γ hℓ hrw huw.symm.reachable
      have h2 := vertexDist_le_adj Γ hℓ huw.symm
      linarith
    have htri2 : vertexDist Γ ℓ v₀ w ≤ vertexDist Γ ℓ v₀ u + (ℓ u + ℓ w) / 2 := by
      have h1 := vertexDist_triangle Γ hℓ hru huw.reachable
      have h2 := vertexDist_le_adj Γ hℓ huw
      linarith
    rw [abs_le]
    constructor
    · have : min R_cap (vertexDist Γ ℓ v₀ w) ≤
          min R_cap (vertexDist Γ ℓ v₀ u) + (ℓ u + ℓ w) / 2 := by
        rcases min_choice R_cap (vertexDist Γ ℓ v₀ u) with h | h <;> rw [h]
        · exact (min_le_left _ _).trans (by linarith [hℓ u, hℓ w])
        · exact (min_le_right _ _).trans htri2
      linarith
    · have : min R_cap (vertexDist Γ ℓ v₀ u) ≤
          min R_cap (vertexDist Γ ℓ v₀ w) + (ℓ u + ℓ w) / 2 := by
        rcases min_choice R_cap (vertexDist Γ ℓ v₀ w) with h | h <;> rw [h]
        · exact (min_le_left _ _).trans (by linarith [hℓ u, hℓ w])
        · exact (min_le_right _ _).trans htri1
      linarith
  · have hrw : ¬ Γ.Reachable v₀ w := fun hr => hru (hr.trans huw.symm.reachable)
    unfold truncVertexDist
    rw [if_neg hru, if_neg hrw, sub_self, abs_zero]
    linarith [hℓ u, hℓ w]

/-- Euclidean triangle inequality for `Real.sqrt (sqDist f u v)`. -/
theorem sqrt_sqDist_triangle {n k : ℕ} (f : Fin n → Fin k → ℝ) (u w v : Fin n) :
    Real.sqrt (sqDist f u v) ≤ Real.sqrt (sqDist f u w) + Real.sqrt (sqDist f w v) := by
  have h1 : 0 ≤ sqDist f u w := sqDist_nonneg f u w
  have h2 : 0 ≤ sqDist f w v := sqDist_nonneg f w v
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun j => f u j - f w j) (fun j => f w j - f v j)
  have hdot_le : ∑ j : Fin k, (f u j - f w j) * (f w j - f v j) ≤
      Real.sqrt (sqDist f u w) * Real.sqrt (sqDist f w v) := by
    have hcs' : (∑ j : Fin k, (f u j - f w j) * (f w j - f v j)) ^ 2 ≤
        sqDist f u w * sqDist f w v := hcs
    have hsq_rhs : (Real.sqrt (sqDist f u w) * Real.sqrt (sqDist f w v)) ^ 2 =
        sqDist f u w * sqDist f w v := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (sqDist f u w)) (Real.sqrt_nonneg (sqDist f w v)),
      hcs', hsq_rhs]
  have hexp : sqDist f u v =
      sqDist f u w + sqDist f w v + 2 * ∑ j : Fin k, (f u j - f w j) * (f w j - f v j) := by
    unfold sqDist
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hsq : sqDist f u v ≤ (Real.sqrt (sqDist f u w) + Real.sqrt (sqDist f w v)) ^ 2 := by
    have hrhs : (Real.sqrt (sqDist f u w) + Real.sqrt (sqDist f w v)) ^ 2 =
        sqDist f u w + sqDist f w v +
          2 * (Real.sqrt (sqDist f u w) * Real.sqrt (sqDist f w v)) := by
      nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt (sqDist f u w) + Real.sqrt (sqDist f w v) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsq⟩

private theorem sqrt_sqDist_le_vertexPathLen {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    {f : Fin n → Fin k → ℝ} {ℓ : Fin n → ℝ}
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    ∀ {u v : Fin n} (p : Γ.Walk u v), Real.sqrt (sqDist f u v) ≤ vertexPathLen ℓ p
  | a, _, .nil => by
    have h0 : sqDist f a a = 0 := by unfold sqDist; simp
    rw [h0, Real.sqrt_zero]; rfl
  | _, _, .cons (u := a) (v := b) (w := c) hab p => by
    unfold vertexPathLen
    exact (sqrt_sqDist_triangle f a b c).trans
      (add_le_add (hf_lip a b hab) (sqrt_sqDist_le_vertexPathLen hf_lip p))

/-- If `‖f(u) - f(v)‖₂ ≤ (ℓ(u) + ℓ(v)) / 2` along edges of `Γ`, then
`‖f(u) - f(v)‖₂ ≤ vertexDist Γ ℓ u v` for all reachable pairs `(u, v)`. -/
theorem sqrt_sqDist_le_vertexDist {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    {f : Fin n → Fin k → ℝ} {ℓ : Fin n → ℝ}
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {u v : Fin n} (huv : Γ.Reachable u v) :
    Real.sqrt (sqDist f u v) ≤ vertexDist Γ ℓ u v := by
  obtain ⟨p₀⟩ := huv
  have hne : { r : ℝ | ∃ p : Γ.Walk u v, r = vertexPathLen ℓ p }.Nonempty :=
    ⟨vertexPathLen ℓ p₀, p₀, rfl⟩
  apply le_csInf hne
  rintro r ⟨p, rfl⟩
  exact sqrt_sqDist_le_vertexPathLen hf_lip p

end VertexBalls

/-! ## Section 3: Heavy-Ball Elimination via Random-Source Dijkstra -/

section HeavyBall

/-- Centred second-moment identity: `∑_u π(u) ‖f(v₀) - f(u)‖₂² = ‖f‖_π² + ‖f(v₀)‖₂²`. -/
theorem sum_sqDist_eq_normSq_add {n k : ℕ} (π : ProbMeasure n)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f) (v₀ : Fin n) :
    ∑ u : Fin n, π u * sqDist f v₀ u = normSq π f + vecNormSq (f v₀) := by
  have hexp : ∀ u : Fin n,
      π u * sqDist f v₀ u =
        π u * vecNormSq (f v₀) + π u * vecNormSq (f u) -
          2 * ∑ j : Fin k, f v₀ j * (π u * f u j) := by
    intro u
    unfold sqDist vecNormSq
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ u : Fin n, π u * vecNormSq (f v₀) = vecNormSq (f v₀) := by
    rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
  have h2 : ∑ u : Fin n, 2 * ∑ j : Fin k, f v₀ j * (π u * f u j) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hzero : ∑ j : Fin k, ∑ u : Fin n, f v₀ j * (π u * f u j) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [← Finset.mul_sum, hcent j, mul_zero]
    rw [hzero, mul_zero]
  rw [h1, h2, sub_zero]
  unfold normSq
  ring

open Classical in
/-- Far-set measure lower bound: for any centred `f` with `3 / 4 ≤ normSq π f` and
`∀ v, vecNormSq (f v) ≤ κ` (`1 ≤ κ`), every vertex `v₀` has at least `1 / (8 κ)` mass
at Euclidean distance `≥ 1 / 2`. -/
theorem farSet_measure_ge {n k : ℕ} (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm : (3 / 4 : ℝ) ≤ normSq π f) (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    (v₀ : Fin n) :
    1 / (8 * κ) ≤
      π.measure (Finset.univ.filter
        (fun u : Fin n => (1 / 2 : ℝ) ≤ Real.sqrt (sqDist f v₀ u))) := by
  let M : Finset (Fin n) :=
    Finset.univ.filter (fun u : Fin n => (1 / 2 : ℝ) ≤ Real.sqrt (sqDist f v₀ u))
  have hsum_ge : (3 / 4 : ℝ) ≤ ∑ u : Fin n, π u * sqDist f v₀ u := by
    rw [sum_sqDist_eq_normSq_add π hcent v₀]
    linarith [vecNormSq_nonneg (f v₀)]
  have hsplit : ∑ u : Fin n, π u * sqDist f v₀ u =
      (∑ u ∈ M, π u * sqDist f v₀ u) + (∑ u ∈ Mᶜ, π u * sqDist f v₀ u) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hM_le : ∑ u ∈ M, π u * sqDist f v₀ u ≤ 4 * κ * π.measure M := by
    calc ∑ u ∈ M, π u * sqDist f v₀ u
        ≤ ∑ u ∈ M, π u * (4 * κ) := by
          apply Finset.sum_le_sum; intro u _
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (π.pos u))
          have hsq : sqDist f v₀ u ≤ 2 * vecNormSq (f v₀) + 2 * vecNormSq (f u) := by
            unfold sqDist vecNormSq
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun j _ => by nlinarith [sq_nonneg (f v₀ j + f u j)])
          linarith [hbound v₀, hbound u]
      _ = 4 * κ * π.measure M := by
          rw [← Finset.sum_mul]; unfold ProbMeasure.measure; ring
  have hMc_le : ∑ u ∈ Mᶜ, π u * sqDist f v₀ u ≤ 1 / 4 := by
    calc ∑ u ∈ Mᶜ, π u * sqDist f v₀ u
        ≤ ∑ u ∈ Mᶜ, π u * (1 / 4 : ℝ) := by
          apply Finset.sum_le_sum; intro u hu
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (π.pos u))
          have hnot : ¬ ((1 / 2 : ℝ) ≤ Real.sqrt (sqDist f v₀ u)) := by
            have h1 := Finset.mem_compl.mp hu
            simpa only [M, Finset.mem_filter, Finset.mem_univ, true_and] using h1
          have hlt : Real.sqrt (sqDist f v₀ u) < 1 / 2 := lt_of_not_ge hnot
          have hsq : Real.sqrt (sqDist f v₀ u) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_lt hlt) 2
          rw [Real.sq_sqrt (sqDist_nonneg f v₀ u)] at hsq
          linarith
      _ = (1 / 4 : ℝ) * π.measure Mᶜ := by
          rw [← Finset.sum_mul]; unfold ProbMeasure.measure; ring
      _ ≤ 1 / 4 := by linarith [π.measure_le_one Mᶜ]
  have hκ_pos : 0 < κ := by linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * κ)]
  linarith

/-- **Heavy-Ball Elimination via Single-Source Dijkstra**:
given a centred embedding `f` with `3 / 4 ≤ normSq π f`, `∀ v, vecNormSq (f v) ≤ κ`
(`1 ≤ κ`), edge-Lipschitz `‖f(u) - f(v)‖₂ ≤ (ℓ(u) + ℓ(v)) / 2`, and a heavy subset `K`
(`1 / 2 ≤ π.measure K`) of `vertexDist Γ ℓ`-diameter at most `1 / 4`, for EVERY source
`v₀ ∈ K` the truncated Dijkstra distance `h := truncVertexDist Γ ℓ v₀ (1 / 2)` yields
`θ ∈ (1 / 4, 1 / 2)` whose separator `S_θ` satisfies `|S_θ| ≤ 4 ∑_v ℓ(v)` and splits
`Γ - S_θ` into components of `π`-mass at most `1 - 1 / (8 κ)`. -/
theorem heavyBall_singleSource_dijkstra_sep {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm : (3 / 4 : ℝ) ≤ normSq π f) (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {K : Finset (Fin n)} (hK_mass : (1 / 2 : ℝ) ≤ π.measure K)
    (hK_diam : ∀ u ∈ K, ∀ v ∈ K, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ 1 / 4)
    {v₀ : Fin n} (hv₀ : v₀ ∈ K) :
    let h := truncVertexDist Γ ℓ v₀ (1 / 2)
    ∃ θ : ℝ, 1 / 4 < θ ∧ θ < 1 / 2 ∧
      ((threshS h ℓ θ).card : ℝ) ≤ 4 * (∑ v : Fin n, ℓ v) ∧
      ∀ c : (Γ.induce {v : Fin n | v ∉ threshS h ℓ θ}).ConnectedComponent,
        π.measure (compVerts Γ (threshS h ℓ θ) c) ≤ 1 - 1 / (8 * κ) := by
  classical
  intro h
  have hLip : IsEdgeVertexLip Γ ℓ h := truncVertexDist_isEdgeVertexLip Γ hℓ v₀ (1 / 2)
  obtain ⟨θ, hθ_lo, hθ_hi, hcard, hcomp⟩ :=
    vertexDist_threshold_sweep_exists Γ hℓ hLip (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  let M : Finset (Fin n) :=
    Finset.univ.filter (fun u : Fin n => (1 / 2 : ℝ) ≤ Real.sqrt (sqDist f v₀ u))
  have hK_le : ∀ u ∈ K, h u ≤ 1 / 4 := by
    intro u hu
    obtain ⟨hru, hdu⟩ := hK_diam v₀ hv₀ u hu
    dsimp only [h, truncVertexDist]
    rw [if_pos hru]
    exact (min_le_right _ _).trans hdu
  have hM_ge : ∀ u ∈ M, (1 / 2 : ℝ) ≤ h u := by
    intro u hu
    have hdist_u : (1 / 2 : ℝ) ≤ Real.sqrt (sqDist f v₀ u) := (Finset.mem_filter.mp hu).2
    dsimp only [h, truncVertexDist]
    split_ifs with hru
    · exact le_min le_rfl (hdist_u.trans (sqrt_sqDist_le_vertexDist hf_lip hru))
    · exact le_rfl
  have hM_mass : 1 / (8 * κ) ≤ π.measure M := farSet_measure_ge π hκ hcent hnorm hbound v₀
  have hmin_ge : 1 / (8 * κ) ≤ min (π.measure K) (π.measure M) :=
    le_min (by
      have h1 : 1 / (8 * κ) ≤ 1 / 8 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith) hM_mass
  refine ⟨θ, hθ_lo, hθ_hi, ?_, fun c => ?_⟩
  · have hdiv : (∑ v : Fin n, ℓ v) / (1 / 2 - 1 / 4 : ℝ) = 4 * (∑ v : Fin n, ℓ v) := by ring
    linarith
  · exact (hcomp π K M hK_le hM_ge c).trans (by linarith)

/-- Corollary for a radius-`1 / 8` heavy ball `vertexBall Γ ℓ v₀ (1 / 8)` of `π`-mass `≥ 1 / 2`. -/
theorem heavyBall_radiusEighth_dijkstra_sep {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm : (3 / 4 : ℝ) ≤ normSq π f) (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {v₀ : Fin n} (hball : (1 / 2 : ℝ) ≤ π.measure (vertexBall Γ ℓ v₀ (1 / 8))) :
    HasComponentSeparator Γ π (4 * ∑ v : Fin n, ℓ v) (1 - 1 / (8 * κ)) := by
  have hdiam : ∀ u ∈ vertexBall Γ ℓ v₀ (1 / 8), ∀ w ∈ vertexBall Γ ℓ v₀ (1 / 8),
      Γ.Reachable u w ∧ vertexDist Γ ℓ u w ≤ 1 / 4 := by
    intro u hu w hw
    have h := vertexBall_diam_le Γ hℓ v₀ (1 / 8) u hu w hw
    exact ⟨h.1, by linarith [h.2]⟩
  obtain ⟨θ, _, _, hcard, hcomp⟩ := heavyBall_singleSource_dijkstra_sep Γ π hκ hcent hnorm hbound
    hℓ hf_lip hball hdiam (mem_vertexBall_self Γ hℓ v₀ (by norm_num))
  exact ⟨threshS (truncVertexDist Γ ℓ v₀ (1 / 2)) ℓ θ, hcard, hcomp⟩

end HeavyBall

/-! ## Section 4: Quantile-Gap Sweep -/

section QuantileGap

open Classical in
/-- **Quantile-Gap Sweep**:
if a source `v₀` has a quantile gap `[a, b]` (`0 ≤ a < b`) at balance `α` — i.e., at least
`α` mass inside `vertexBall Γ ℓ v₀ a` and at least `α` mass at distance `≥ b` (or
unreachable) from `v₀` — then `truncVertexDist Γ ℓ v₀ b` produces `θ ∈ (a, b)` whose
separator `S_θ` has size at most `(∑ v, ℓ v) / (b - a)` and splits `Γ - S_θ` into
components of `π`-mass at most `1 - α`. -/
theorem quantileGap_singleSource_dijkstra_sep {n : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (v₀ : Fin n) {α a b : ℝ} (hab : a < b)
    (hK : α ≤ π.measure (vertexBall Γ ℓ v₀ a))
    (hM : α ≤ π.measure (Finset.univ.filter
      (fun u : Fin n => ¬ Γ.Reachable v₀ u ∨ b ≤ vertexDist Γ ℓ v₀ u))) :
    let h := truncVertexDist Γ ℓ v₀ b
    ∃ θ : ℝ, a < θ ∧ θ < b ∧
      ((threshS h ℓ θ).card : ℝ) ≤ (∑ v : Fin n, ℓ v) / (b - a) ∧
      ∀ c : (Γ.induce {v : Fin n | v ∉ threshS h ℓ θ}).ConnectedComponent,
        π.measure (compVerts Γ (threshS h ℓ θ) c) ≤ 1 - α := by
  intro h
  have hLip : IsEdgeVertexLip Γ ℓ h := truncVertexDist_isEdgeVertexLip Γ hℓ v₀ b
  obtain ⟨θ, hθ_lo, hθ_hi, hcard, hcomp⟩ :=
    vertexDist_threshold_sweep_exists Γ hℓ hLip hab
  let K := vertexBall Γ ℓ v₀ a
  let M := Finset.univ.filter (fun u : Fin n => ¬ Γ.Reachable v₀ u ∨ b ≤ vertexDist Γ ℓ v₀ u)
  have hK_le : ∀ u ∈ K, h u ≤ a := by
    intro u hu
    obtain ⟨hru, hdu⟩ := (Finset.mem_filter.mp hu).2
    dsimp only [h, truncVertexDist]
    rw [if_pos hru]
    exact (min_le_right _ _).trans hdu
  have hM_ge : ∀ u ∈ M, b ≤ h u := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with hnru | hdu
    · dsimp only [h, truncVertexDist]; rw [if_neg hnru]
    · dsimp only [h, truncVertexDist]
      split_ifs with hru
      · exact le_min le_rfl hdu
      · exact le_rfl
  refine ⟨θ, hθ_lo, hθ_hi, hcard, fun c => ?_⟩
  exact (hcomp π K M hK_le hM_ge c).trans (by linarith [le_min hK hM])

open Classical in
/-- Lower `α`-quantile of a function `h : Fin n → ℝ` under `π`. -/
noncomputable def piLowerQuantile {n : ℕ} (π : ProbMeasure n) (h : Fin n → ℝ) (α : ℝ) : ℝ :=
  let vals := Finset.univ.image h
  let S := vals.filter (fun t => α ≤ π.measure (Finset.univ.filter (fun u => h u ≤ t)))
  if hS : S.Nonempty then S.min' hS else 0

open Classical in
/-- Upper `α`-quantile of a function `h : Fin n → ℝ` under `π`. -/
noncomputable def piUpperQuantile {n : ℕ} (π : ProbMeasure n) (h : Fin n → ℝ) (α : ℝ) : ℝ :=
  let vals := Finset.univ.image h
  let S := vals.filter (fun t => α ≤ π.measure (Finset.univ.filter (fun u => t ≤ h u)))
  if hS : S.Nonempty then S.max' hS else 0

private theorem piLowerQuantile_spec {n : ℕ} (π : ProbMeasure n) (h : Fin n → ℝ)
    {α : ℝ} (hα : α ≤ 1) :
    α ≤ π.measure (Finset.univ.filter (fun u => h u ≤ piLowerQuantile π h α)) := by
  classical
  let vals := Finset.univ.image h
  have hvals_ne : vals.Nonempty := (Finset.univ_nonempty_iff.mpr π.nonempty).image h
  let S := vals.filter (fun t => α ≤ π.measure (Finset.univ.filter (fun u => h u ≤ t)))
  have hS_ne : S.Nonempty := by
    refine ⟨vals.max' hvals_ne, Finset.mem_filter.mpr ⟨Finset.max'_mem vals hvals_ne, ?_⟩⟩
    have huniv : Finset.univ.filter (fun u : Fin n => h u ≤ vals.max' hvals_ne) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' vals (h u) (Finset.mem_image_of_mem h (Finset.mem_univ u))
    rw [huniv, π.measure_univ]; exact hα
  unfold piLowerQuantile
  dsimp only
  rw [dif_pos hS_ne]
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2

private theorem piUpperQuantile_spec {n : ℕ} (π : ProbMeasure n) (h : Fin n → ℝ)
    {α : ℝ} (hα : α ≤ 1) :
    α ≤ π.measure (Finset.univ.filter (fun u => piUpperQuantile π h α ≤ h u)) := by
  classical
  let vals := Finset.univ.image h
  have hvals_ne : vals.Nonempty := (Finset.univ_nonempty_iff.mpr π.nonempty).image h
  let S := vals.filter (fun t => α ≤ π.measure (Finset.univ.filter (fun u => t ≤ h u)))
  have hS_ne : S.Nonempty := by
    refine ⟨vals.min' hvals_ne, Finset.mem_filter.mpr ⟨Finset.min'_mem vals hvals_ne, ?_⟩⟩
    have huniv : Finset.univ.filter (fun u : Fin n => vals.min' hvals_ne ≤ h u) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.min'_le vals (h u) (Finset.mem_image_of_mem h (Finset.mem_univ u))
    rw [huniv, π.measure_univ]; exact hα
  unfold piUpperQuantile
  dsimp only
  rw [dif_pos hS_ne]
  exact (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2

open Classical in
/-- Maximum single-source `α`-quantile gap across all vertices `v₀ : Fin n` using the
natural truncation cap `1 + ∑ v, ℓ v`. -/
noncomputable def maxQuantileGap {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (ℓ : Fin n → ℝ) (α : ℝ) : ℝ :=
  let cap := 1 + ∑ v : Fin n, ℓ v
  let gap : Fin n → ℝ := fun v₀ =>
    let h := truncVertexDist Γ ℓ v₀ cap
    max 0 (piUpperQuantile π h α - piLowerQuantile π h α)
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr π.nonempty) gap

theorem maxQuantileGap_nonneg {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (ℓ : Fin n → ℝ) (α : ℝ) :
    0 ≤ maxQuantileGap Γ π ℓ α := by
  classical
  obtain ⟨v₀⟩ := π.nonempty
  exact (le_max_left 0 _).trans (Finset.le_sup' (f := fun v : Fin n =>
    max 0 (piUpperQuantile π (truncVertexDist Γ ℓ v (1 + ∑ w : Fin n, ℓ w)) α -
      piLowerQuantile π (truncVertexDist Γ ℓ v (1 + ∑ w : Fin n, ℓ w)) α))
    (Finset.mem_univ v₀))

/-- Whenever `0 < maxQuantileGap Γ π ℓ α` (`α ≤ 1`), single-source Dijkstra sweeping
produces a `(1 - α)`-component separator of size at most
`(∑ v, ℓ v) / maxQuantileGap Γ π ℓ α`. -/
theorem maxQuantileGap_sep {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {α : ℝ} (hα : α ≤ 1)
    (hgap : 0 < maxQuantileGap Γ π ℓ α) :
    HasComponentSeparator Γ π ((∑ v : Fin n, ℓ v) / maxQuantileGap Γ π ℓ α) (1 - α) := by
  classical
  let cap := 1 + ∑ v : Fin n, ℓ v
  let gap : Fin n → ℝ := fun v₀ =>
    let h := truncVertexDist Γ ℓ v₀ cap
    max 0 (piUpperQuantile π h α - piLowerQuantile π h α)
  obtain ⟨v₀, _, hv₀_eq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr π.nonempty) gap
  have hv₀_gap : gap v₀ = maxQuantileGap Γ π ℓ α := hv₀_eq.symm
  let h := truncVertexDist Γ ℓ v₀ cap
  let a := piLowerQuantile π h α
  let b := piUpperQuantile π h α
  have hpos_diff : 0 < b - a := by
    have h1 : 0 < max 0 (b - a) := by
      change 0 < gap v₀
      rw [hv₀_gap]
      exact hgap
    rcases le_total 0 (b - a) with hle | hlt
    · rw [max_eq_right hle] at h1; exact h1
    · rw [max_eq_left hlt] at h1; exact absurd h1 (lt_irrefl 0)
  have hgap_eq : b - a = maxQuantileGap Γ π ℓ α := by
    have h1 : max 0 (b - a) = maxQuantileGap Γ π ℓ α := hv₀_gap
    rwa [max_eq_right (le_of_lt hpos_diff)] at h1
  have hab : a < b := by linarith
  have hLip : IsEdgeVertexLip Γ ℓ h := truncVertexDist_isEdgeVertexLip Γ hℓ v₀ cap
  obtain ⟨θ, hθ_lo, hθ_hi, hcard, hcomp⟩ :=
    vertexDist_threshold_sweep_exists Γ hℓ hLip hab
  let K := Finset.univ.filter (fun u : Fin n => h u ≤ a)
  let M := Finset.univ.filter (fun u : Fin n => b ≤ h u)
  have hK : α ≤ π.measure K := piLowerQuantile_spec π h hα
  have hM : α ≤ π.measure M := piUpperQuantile_spec π h hα
  rw [hgap_eq] at hcard
  refine ⟨threshS h ℓ θ, hcard, fun c => ?_⟩
  exact (hcomp π K M (fun u hu => (Finset.mem_filter.mp hu).2)
    (fun u hu => (Finset.mem_filter.mp hu).2) c).trans (by linarith [le_min hK hM])

end QuantileGap

/-! ## Section 5: Vertex-Weighted Local-Doubling Ball-Growing -/

section BallGrowing

/-- Vertex-weighted walk length inside an induced subgraph `Γ.induce (H : Set (Fin n))`. -/
noncomputable def subPathLen {n : ℕ} {Γ : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (ℓ : Fin n → ℝ) :
    ∀ {u v : {x : Fin n // x ∈ H}}, (Γ.induce (H : Set (Fin n))).Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := a) (v := b) _ p => (ℓ a.1 + ℓ b.1) / 2 + subPathLen ℓ p

private theorem subPathLen_nonneg {n : ℕ} {Γ : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∀ {u v : {x : Fin n // x ∈ H}} (p : (Γ.induce (H : Set (Fin n))).Walk u v),
      0 ≤ subPathLen ℓ p
  | _, _, .nil => le_rfl
  | _, _, .cons (u := a) (v := b) _ p => by
    unfold subPathLen
    linarith [hℓ a.1, hℓ b.1, subPathLen_nonneg hℓ p]

private theorem subPathLen_append {n : ℕ} {Γ : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (ℓ : Fin n → ℝ) :
    ∀ {u v w : {x : Fin n // x ∈ H}}
      (p : (Γ.induce (H : Set (Fin n))).Walk u v)
      (q : (Γ.induce (H : Set (Fin n))).Walk v w),
      subPathLen ℓ (p.append q) = subPathLen ℓ p + subPathLen ℓ q
  | _, _, _, .nil, q => by simp [subPathLen]
  | _, _, _, .cons _ p, q => by
    simp only [SimpleGraph.Walk.cons_append, subPathLen]
    rw [subPathLen_append ℓ p q]; ring

private theorem subPathLen_map_eq {n : ℕ} {Γ : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (ℓ : Fin n → ℝ) :
    ∀ {u v : {x : Fin n // x ∈ H}} (p : (Γ.induce (H : Set (Fin n))).Walk u v),
      vertexPathLen ℓ (p.map (SimpleGraph.Embedding.induce (H : Set (Fin n))).toHom) =
        subPathLen ℓ p
  | _, _, .nil => rfl
  | _, _, .cons _ p => by
    simp only [SimpleGraph.Walk.map_cons, vertexPathLen, subPathLen]
    rw [subPathLen_map_eq ℓ p]
    rfl

/-- Shortest-path distance inside `Γ.induce (H : Set (Fin n))` weighted by `(ℓ u + ℓ v) / 2`. -/
noncomputable def subVertexDist {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (ℓ : Fin n → ℝ) (u v : {x : Fin n // x ∈ H}) : ℝ :=
  sInf { r : ℝ | ∃ p : (Γ.induce (H : Set (Fin n))).Walk u v, r = subPathLen ℓ p }

private theorem subVertexDist_bddBelow {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (u v : {x : Fin n // x ∈ H}) :
    BddBelow { r : ℝ | ∃ p : (Γ.induce (H : Set (Fin n))).Walk u v, r = subPathLen ℓ p } :=
  ⟨0, fun _ ⟨p, hp⟩ => hp ▸ subPathLen_nonneg hℓ p⟩

private theorem subVertexDist_nonneg {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (u v : {x : Fin n // x ∈ H}) :
    0 ≤ subVertexDist Γ H ℓ u v := by
  unfold subVertexDist
  by_cases hne :
      { r : ℝ | ∃ p : (Γ.induce (H : Set (Fin n))).Walk u v, r = subPathLen ℓ p }.Nonempty
  · exact le_csInf hne (fun _ ⟨p, hp⟩ => hp ▸ subPathLen_nonneg hℓ p)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private theorem subVertexDist_le_walkLen {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {u v : {x : Fin n // x ∈ H}}
    (p : (Γ.induce (H : Set (Fin n))).Walk u v) :
    subVertexDist Γ H ℓ u v ≤ subPathLen ℓ p :=
  csInf_le (subVertexDist_bddBelow Γ H hℓ u v) ⟨p, rfl⟩

private theorem subVertexDist_self {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (u : {x : Fin n // x ∈ H}) :
    subVertexDist Γ H ℓ u u = 0 :=
  le_antisymm (subVertexDist_le_walkLen Γ H hℓ SimpleGraph.Walk.nil)
    (subVertexDist_nonneg Γ H hℓ u u)

private theorem subVertexDist_le_adj {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {u v : {x : Fin n // x ∈ H}}
    (huv : (Γ.induce (H : Set (Fin n))).Adj u v) :
    subVertexDist Γ H ℓ u v ≤ (ℓ u.1 + ℓ v.1) / 2 := by
  have h := subVertexDist_le_walkLen Γ H hℓ (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)
  simpa [subPathLen] using h

private theorem subVertexDist_triangle {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {u w v : {x : Fin n // x ∈ H}}
    (huw : (Γ.induce (H : Set (Fin n))).Reachable u w)
    (hwv : (Γ.induce (H : Set (Fin n))).Reachable w v) :
    subVertexDist Γ H ℓ u v ≤ subVertexDist Γ H ℓ u w + subVertexDist Γ H ℓ w v := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p₀⟩ := huw
  obtain ⟨q₀⟩ := hwv
  have hne1 :
      { r : ℝ | ∃ p : (Γ.induce (H : Set (Fin n))).Walk u w, r = subPathLen ℓ p }.Nonempty :=
    ⟨subPathLen ℓ p₀, p₀, rfl⟩
  have hne2 :
      { r : ℝ | ∃ q : (Γ.induce (H : Set (Fin n))).Walk w v, r = subPathLen ℓ q }.Nonempty :=
    ⟨subPathLen ℓ q₀, q₀, rfl⟩
  obtain ⟨r₁, ⟨p, rfl⟩, hr₁⟩ := exists_lt_of_csInf_lt hne1
    (show subVertexDist Γ H ℓ u w < subVertexDist Γ H ℓ u w + ε / 2 by linarith)
  obtain ⟨r₂, ⟨q, rfl⟩, hr₂⟩ := exists_lt_of_csInf_lt hne2
    (show subVertexDist Γ H ℓ w v < subVertexDist Γ H ℓ w v + ε / 2 by linarith)
  have happ := subVertexDist_le_walkLen Γ H hℓ (p.append q)
  rw [subPathLen_append] at happ
  linarith

/-- Induced-subgraph shortest-path distances dominate ambient shortest-path distances. -/
private theorem vertexDist_le_subVertexDist {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {u v : {x : Fin n // x ∈ H}}
    (huv : (Γ.induce (H : Set (Fin n))).Reachable u v) :
    Γ.Reachable u.1 v.1 ∧ vertexDist Γ ℓ u.1 v.1 ≤ subVertexDist Γ H ℓ u v := by
  obtain ⟨p₀⟩ := huv
  have hreach : Γ.Reachable u.1 v.1 :=
    ⟨p₀.map (SimpleGraph.Embedding.induce (H : Set (Fin n))).toHom⟩
  refine ⟨hreach, ?_⟩
  have hne : { r : ℝ | ∃ p : (Γ.induce (H : Set (Fin n))).Walk u v, r = subPathLen ℓ p }.Nonempty :=
    ⟨subPathLen ℓ p₀, p₀, rfl⟩
  apply le_csInf hne
  rintro r ⟨p, rfl⟩
  rw [← subPathLen_map_eq ℓ p]
  exact vertexDist_le_walkLen Γ hℓ _

open Classical in
/-- Connected component of `v₀ ∈ H` inside `Γ.induce H`, as a `Finset (Fin n)`. -/
noncomputable def inducedComp {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (v₀ : Fin n) (hv₀ : v₀ ∈ H) : Finset (Fin n) :=
  H.filter (fun u => ∃ hu : u ∈ H, (Γ.induce (H : Set (Fin n))).Reachable ⟨v₀, hv₀⟩ ⟨u, hu⟩)

open Classical in
/-- Induced single-source distance extended by `0` outside `H`. -/
noncomputable def inducedDistFrom {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (ℓ : Fin n → ℝ) (v₀ : Fin n) (hv₀ : v₀ ∈ H) (u : Fin n) : ℝ :=
  if hu : u ∈ H then subVertexDist Γ H ℓ ⟨v₀, hv₀⟩ ⟨u, hu⟩ else 0

/-- Piecewise-linear absorbed vertex volume
`V(θ) = σ + ∑_{u ∈ C} min (ℓ u) (max 0 (θ - (h u - ℓ u / 2)))`. -/
noncomputable def absorbedVol {n : ℕ} (C : Finset (Fin n)) (h ℓ : Fin n → ℝ) (σ θ : ℝ) : ℝ :=
  σ + ∑ u ∈ C, min (ℓ u) (max 0 (θ - (h u - ℓ u / 2)))

/-- Induced-component absorbed volume for local-doubling statements. -/
noncomputable def inducedAbsorbedVol {n : ℕ} (Γ : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (ℓ : Fin n → ℝ) (v₀ : Fin n) (hv₀ : v₀ ∈ H) (θ : ℝ) : ℝ :=
  absorbedVol (inducedComp Γ H v₀ hv₀) (inducedDistFrom Γ H ℓ v₀ hv₀) ℓ
    ((∑ u : Fin n, ℓ u) / (n : ℝ)) θ

private theorem absorbedVol_pos {n : ℕ} (C : Finset (Fin n)) (h : Fin n → ℝ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    0 < absorbedVol C h ℓ σ θ := by
  unfold absorbedVol
  have hsum : 0 ≤ ∑ u ∈ C, min (ℓ u) (max 0 (θ - (h u - ℓ u / 2))) :=
    Finset.sum_nonneg (fun u _ => le_min (hℓ u) (le_max_left 0 _))
  linarith

private theorem absorbedVol_mono {n : ℕ} (C : Finset (Fin n)) (h ℓ : Fin n → ℝ) (σ : ℝ)
    {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂) :
    absorbedVol C h ℓ σ θ₁ ≤ absorbedVol C h ℓ σ θ₂ := by
  unfold absorbedVol
  have hsum : ∑ u ∈ C, min (ℓ u) (max 0 (θ₁ - (h u - ℓ u / 2))) ≤
      ∑ u ∈ C, min (ℓ u) (max 0 (θ₂ - (h u - ℓ u / 2))) :=
    Finset.sum_le_sum (fun u _ =>
      min_le_min_left (ℓ u) (max_le_max_left 0 (by linarith)))
  linarith

private theorem absorbedVol_ratio_le_n_add_one {n : ℕ} (hn : 0 < n)
    (C : Finset (Fin n)) (h : Fin n → ℝ) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hL : 0 < ∑ v : Fin n, ℓ v) (θ : ℝ) :
    let σ := (∑ v : Fin n, ℓ v) / (n : ℝ)
    absorbedVol C h ℓ σ θ / absorbedVol C h ℓ σ 0 ≤ (n : ℝ) + 1 := by
  intro σ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < σ := div_pos hL hn_pos
  have hV0_ge : σ ≤ absorbedVol C h ℓ σ 0 := by
    unfold absorbedVol
    have hsum : 0 ≤ ∑ u ∈ C, min (ℓ u) (max 0 (0 - (h u - ℓ u / 2))) :=
      Finset.sum_nonneg (fun u _ => le_min (hℓ u) (le_max_left 0 _))
    linarith
  have hVθ_le : absorbedVol C h ℓ σ θ ≤ ((n : ℝ) + 1) * σ := by
    unfold absorbedVol
    have hsum_le : ∑ u ∈ C, min (ℓ u) (max 0 (θ - (h u - ℓ u / 2))) ≤ ∑ v : Fin n, ℓ v := by
      calc ∑ u ∈ C, min (ℓ u) (max 0 (θ - (h u - ℓ u / 2)))
          ≤ ∑ u ∈ C, ℓ u := Finset.sum_le_sum (fun u _ => min_le_left _ _)
        _ ≤ ∑ v : Fin n, ℓ v :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) (fun v _ _ => hℓ v)
    have hns : (n : ℝ) * σ = ∑ v : Fin n, ℓ v := mul_div_cancel₀ _ (ne_of_gt hn_pos)
    linarith
  rw [div_le_iff₀ (absorbedVol_pos C h hℓ hσ_pos 0)]
  nlinarith

/-- Elementary log-increment bound: `(b - a) / b ≤ Real.log (b / a)` for `0 < a ≤ b`. -/
private theorem sub_div_le_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : 1 + Real.log (a / b) ≤ Real.exp (Real.log (a / b)) := by
    linarith [Real.add_one_le_exp (Real.log (a / b))]
  rw [Real.exp_log (div_pos ha hb)] at h1
  have hlog_neg : Real.log (a / b) = -Real.log (b / a) := by
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
    ring
  rw [hlog_neg] at h1
  have hsub : (b - a) / b = 1 - a / b := by field_simp [ne_of_gt hb]
  linarith

/-- Finite telescoping sum of `log(V(x_{i+1}) / V(x_i))` equals `log(V(x_{M-1}) / V(x_0))`. -/
private theorem fin_telescope_log {M : ℕ} (V : Fin M → ℝ) (hV : ∀ j, 0 < V j) :
    ∀ {q : ℕ} (hq : q < M),
      ∑ i ∈ (Finset.univ : Finset (Fin (M - 1))).filter (fun i => i.val < q),
        Real.log (V ⟨i.val + 1, by omega⟩ / V ⟨i.val, by omega⟩) =
        Real.log (V ⟨q, hq⟩ / V ⟨0, by omega⟩) := by
  intro q
  induction q with
  | zero =>
    intro hq
    have hemp : (Finset.univ : Finset (Fin (M - 1))).filter (fun i => i.val < 0) = ∅ := by
      ext i; simp
    rw [hemp, Finset.sum_empty, div_self (ne_of_gt (hV ⟨0, hq⟩)), Real.log_one]
  | succ q ih =>
    intro hq
    have hq' : q < M := by omega
    let iq : Fin (M - 1) := ⟨q, by omega⟩
    have hsplit : (Finset.univ : Finset (Fin (M - 1))).filter (fun i => i.val < q + 1) =
        insert iq ((Finset.univ : Finset (Fin (M - 1))).filter (fun i => i.val < q)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, iq]
      omega
    have hnot : iq ∉ (Finset.univ : Finset (Fin (M - 1))).filter (fun i => i.val < q) := by
      simp [iq]
    rw [hsplit, Finset.sum_insert hnot, ih hq']
    dsimp only [iq]
    rw [← Real.log_mul (ne_of_gt (div_pos (hV ⟨q + 1, hq⟩) (hV ⟨q, hq'⟩)))
      (ne_of_gt (div_pos (hV ⟨q, hq'⟩) (hV ⟨0, by omega⟩)))]
    congr 1
    field_simp [ne_of_gt (hV ⟨q, hq'⟩)]

/-- Finite logarithmic ball-growing sweep on `[0, 1 / 8]`:
finds `θ ∈ (0, 1 / 8)` such that the separator `S_θ ⊆ C` satisfies
`|S_θ| ≤ 8 * Real.log (V(1 / 8) / V(0)) * (σ + ∑_{u ∈ A_θ ∪ S_θ} ℓ u)`. -/
private theorem absorbedVol_log_sweep_exists {n : ℕ} (C : Finset (Fin n))
    (h : Fin n → ℝ) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {σ : ℝ} (hσ : 0 < σ) :
    let V := absorbedVol C h ℓ σ
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 8 ∧
      let S := C.filter (fun u => |h u - θ| ≤ ℓ u / 2)
      let AS := C.filter (fun u => h u ≤ θ + ℓ u / 2)
      (S.card : ℝ) ≤ 8 * Real.log (V (1 / 8) / V 0) * (σ + ∑ u ∈ AS, ℓ u) := by
  classical
  intro V
  let rawP : Finset ℝ :=
    ({0, (1 / 8 : ℝ)} : Finset ℝ) ∪
      C.image (fun u => h u - ℓ u / 2) ∪
      C.image (fun u => h u + ℓ u / 2)
  let P : Finset ℝ := rawP.filter (fun t => 0 ≤ t ∧ t ≤ 1 / 8)
  have h0P : (0 : ℝ) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), le_rfl, by norm_num⟩
  have h8P : (1 / 8 : ℝ) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), by norm_num, le_rfl⟩
  have hsubP : ∀ t ∈ P, 0 ≤ t ∧ t ≤ 1 / 8 := fun t ht => (Finset.mem_filter.mp ht).2
  obtain ⟨M, hM, x, hx0, hxlast, hmem, hx_mem, hstep⟩ :=
    sorted_grid_on_Icc P h0P h8P (by norm_num : (0 : ℝ) < 1 / 8) hsubP
  let L_end : Fin (M - 1) → ℝ := fun i => x ⟨i.val, by omega⟩
  let R_end : Fin (M - 1) → ℝ := fun i => x ⟨i.val + 1, by omega⟩
  let mid : Fin (M - 1) → ℝ := fun i => (L_end i + R_end i) / 2
  have hlen_pos : ∀ i : Fin (M - 1), 0 < R_end i - L_end i := fun i => by
    have hlt : L_end i < R_end i := x.lt_iff_lt.mpr (by change i.val < i.val + 1; omega)
    linarith
  have hmid_in : ∀ i : Fin (M - 1), 0 < mid i ∧ mid i < 1 / 8 := fun i => by
    have h1 := (hsubP _ (hx_mem ⟨i.val, by omega⟩)).1
    have h2 := (hsubP _ (hx_mem ⟨i.val + 1, by omega⟩)).2
    have h3 := hlen_pos i
    constructor <;> dsimp only [mid] <;> linarith
  -- Per-vertex classification on breakpoint-free interval `(L_end i, R_end i)`.
  have hno_inner : ∀ (i : Fin (M - 1)) (t : ℝ), t ∈ P → ¬ (L_end i < t ∧ t < R_end i) := by
    intro i t htP ⟨h1, h2⟩
    linarith [hstep i t htP h1]
  have hdiff_V : ∀ i : Fin (M - 1),
      V (R_end i) - V (L_end i) =
        (R_end i - L_end i) * ((C.filter (fun u => |h u - mid i| ≤ ℓ u / 2)).card : ℝ) := by
    intro i
    have hLi := hsubP _ (hx_mem ⟨i.val, by omega⟩)
    have hRi := hsubP _ (hx_mem ⟨i.val + 1, by omega⟩)
    have hgap := hlen_pos i
    let f : Fin n → ℝ → ℝ := fun u θ => min (ℓ u) (max 0 (θ - (h u - ℓ u / 2)))
    have hterm : ∀ u ∈ C,
        f u (R_end i) - f u (L_end i) =
          if |h u - mid i| ≤ ℓ u / 2 then R_end i - L_end i else 0 := by
      intro u huC
      have hlo_raw : h u - ℓ u / 2 ∈ rawP :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ huC))
      have hhi_raw : h u + ℓ u / 2 ∈ rawP :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ huC)
      by_cases hS : |h u - mid i| ≤ ℓ u / 2
      · rw [if_pos hS]
        have habs := abs_le.mp hS
        have hlo_le : h u - ℓ u / 2 ≤ L_end i := by
          by_contra hlt; push Not at hlt
          exact hno_inner i (h u - ℓ u / 2)
            (Finset.mem_filter.mpr ⟨hlo_raw, by linarith, by dsimp only [mid] at habs; linarith⟩)
            ⟨hlt, by dsimp only [mid] at habs; linarith⟩
        have hhi_ge : R_end i ≤ h u + ℓ u / 2 := by
          by_contra hgt; push Not at hgt
          exact hno_inner i (h u + ℓ u / 2)
            (Finset.mem_filter.mpr ⟨hhi_raw, by dsimp only [mid] at habs; linarith, by linarith⟩)
            ⟨by dsimp only [mid] at habs; linarith, hgt⟩
        have hfR : f u (R_end i) = R_end i - (h u - ℓ u / 2) := by
          dsimp only [f]
          rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        have hfL : f u (L_end i) = L_end i - (h u - ℓ u / 2) := by
          dsimp only [f]
          rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        rw [hfR, hfL]; ring
      · rw [if_neg hS]
        have hnot := not_and_or.mp (mt abs_le.mpr hS)
        rcases hnot with h1 | h1
        · -- `h u + ℓ u / 2 < mid i`, so `h u + ℓ u / 2 ≤ L_end i`
          push Not at h1
          have hhi_le : h u + ℓ u / 2 ≤ L_end i := by
            by_contra hgt; push Not at hgt
            exact hno_inner i (h u + ℓ u / 2)
              (Finset.mem_filter.mpr ⟨hhi_raw, by linarith, by dsimp only [mid] at h1; linarith⟩)
              ⟨hgt, by dsimp only [mid] at h1; linarith⟩
          have hfR : f u (R_end i) = ℓ u := by
            dsimp only [f]; rw [max_eq_right (by linarith [hℓ u]), min_eq_left (by linarith)]
          have hfL : f u (L_end i) = ℓ u := by
            dsimp only [f]; rw [max_eq_right (by linarith [hℓ u]), min_eq_left (by linarith)]
          rw [hfR, hfL, sub_self]
        · -- `mid i < h u - ℓ u / 2`, so `R_end i ≤ h u - ℓ u / 2`
          push Not at h1
          have hlo_ge : R_end i ≤ h u - ℓ u / 2 := by
            by_contra hlt; push Not at hlt
            exact hno_inner i (h u - ℓ u / 2)
              (Finset.mem_filter.mpr ⟨hlo_raw, by dsimp only [mid] at h1; linarith, by linarith⟩)
              ⟨by dsimp only [mid] at h1; linarith, hlt⟩
          have hfR : f u (R_end i) = 0 := by
            dsimp only [f]; rw [max_eq_left (by linarith), min_eq_right (hℓ u)]
          have hfL : f u (L_end i) = 0 := by
            dsimp only [f]; rw [max_eq_left (by linarith), min_eq_right (hℓ u)]
          rw [hfR, hfL, sub_self]
    have hVsub : V (R_end i) - V (L_end i) = ∑ u ∈ C, (f u (R_end i) - f u (L_end i)) := by
      dsimp only [V, absorbedVol, f]
      rw [Finset.sum_sub_distrib]
      ring
    rw [hVsub, Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  -- `V(R_end i) ≤ σ + ∑_{u ∈ AS_i} ℓ u` because vertices with `h u > mid i + ℓ u / 2`
  -- have `f u (R_end i) = 0`.
  have hVR_le : ∀ i : Fin (M - 1),
      V (R_end i) ≤ σ + ∑ u ∈ C.filter (fun u => h u ≤ mid i + ℓ u / 2), ℓ u := by
    intro i
    have hLi := hsubP _ (hx_mem ⟨i.val, by omega⟩)
    have hRi := hsubP _ (hx_mem ⟨i.val + 1, by omega⟩)
    have hgap := hlen_pos i
    dsimp only [V, absorbedVol]
    have hsum : ∑ u ∈ C, min (ℓ u) (max 0 (R_end i - (h u - ℓ u / 2))) ≤
        ∑ u ∈ C, if h u ≤ mid i + ℓ u / 2 then ℓ u else 0 := by
      apply Finset.sum_le_sum; intro u huC
      by_cases hle : h u ≤ mid i + ℓ u / 2
      · rw [if_pos hle]; exact min_le_left _ _
      · rw [if_neg hle]; push Not at hle
        have hlo_raw : h u - ℓ u / 2 ∈ rawP :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ huC))
        have hlo_ge : R_end i ≤ h u - ℓ u / 2 := by
          by_contra hlt; push Not at hlt
          exact hno_inner i (h u - ℓ u / 2)
            (Finset.mem_filter.mpr ⟨hlo_raw, by dsimp only [mid] at hle; linarith, by linarith⟩)
            ⟨by dsimp only [mid] at hle; linarith, hlt⟩
        rw [max_eq_left (by linarith), min_eq_right (hℓ u)]
    rw [← Finset.sum_filter] at hsum
    linarith
  -- Sum `(R_end i - L_end i) * (|S_i| / V(R_end i)) ≤ log(V(1/8) / V(0))`.
  have hsum_log : ∑ i : Fin (M - 1),
      (R_end i - L_end i) *
        (((C.filter (fun u => |h u - mid i| ≤ ℓ u / 2)).card : ℝ) / V (R_end i)) ≤
      Real.log (V (1 / 8) / V 0) := by
    have hterm_le : ∀ i : Fin (M - 1),
        (R_end i - L_end i) *
          (((C.filter (fun u => |h u - mid i| ≤ ℓ u / 2)).card : ℝ) / V (R_end i)) ≤
          Real.log (V (R_end i) / V (L_end i)) := by
      intro i
      rw [mul_div_assoc', ← hdiff_V i]
      exact sub_div_le_log_div (absorbedVol_pos C h hℓ hσ (L_end i))
        (absorbedVol_mono C h ℓ σ (le_of_lt (by linarith [hlen_pos i])))
    have htel := fin_telescope_log (fun j : Fin M => V (x j))
      (fun j => absorbedVol_pos C h hℓ hσ (x j)) (show M - 1 < M by omega)
    have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter (fun i => i.val < M - 1) =
        Finset.univ := by
      ext i; simp
    rw [hfilt, hx0, hxlast] at htel
    exact (Finset.sum_le_sum (fun i _ => hterm_le i)).trans_eq htel
  -- Sum of interval lengths equals `1 / 8`.
  have hsum_len : ∑ i : Fin (M - 1), (R_end i - L_end i) = 1 / 8 := by
    have hfilt : (Finset.univ : Finset (Fin (M - 1))).filter
        (fun i => 0 ≤ i.val ∧ i.val < M - 1) = Finset.univ := by
      ext i; simp
    have htel := fin_telescope_subrange x (show 0 ≤ M - 1 by omega) (show M - 1 < M by omega)
    rw [hfilt, hx0, hxlast, sub_zero] at htel
    exact htel
  -- Pigeonhole over `i : Fin (M - 1)`.
  have hex_i : ∃ i : Fin (M - 1),
      ((C.filter (fun u => |h u - mid i| ≤ ℓ u / 2)).card : ℝ) / V (R_end i) ≤
        8 * Real.log (V (1 / 8) / V 0) := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (Fin (M - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hstrict := Finset.sum_lt_sum_of_nonempty hne
      (fun i _ => mul_lt_mul_of_pos_left (hall i) (hlen_pos i))
    rw [← Finset.sum_mul, hsum_len] at hstrict
    linarith
  obtain ⟨i, hi⟩ := hex_i
  have hVR_pos : 0 < V (R_end i) := absorbedVol_pos C h hℓ hσ (R_end i)
  have hlog_nn : 0 ≤ Real.log (V (1 / 8) / V 0) :=
    Real.log_nonneg ((one_le_div (absorbedVol_pos C h hℓ hσ 0)).mpr
      (absorbedVol_mono C h ℓ σ (by norm_num)))
  have hS_le : ((C.filter (fun u => |h u - mid i| ≤ ℓ u / 2)).card : ℝ) ≤
      8 * Real.log (V (1 / 8) / V 0) * V (R_end i) := (div_le_iff₀ hVR_pos).mp hi
  exact ⟨mid i, (hmid_in i).1, (hmid_in i).2,
    hS_le.trans (mul_le_mul_of_nonneg_left (hVR_le i) (by positivity))⟩

private theorem induce_reachable_of_support_mem {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {S T : Set (Fin n)} :
    ∀ {a b : S} (q : (Γ.induce S).Walk a b),
      (∀ u ∈ q.support, u.1 ∈ T) →
      ∀ (ha : a.1 ∈ T) (hb : b.1 ∈ T),
        (Γ.induce T).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩
  | _, _, .nil, _, _, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons (u := x) (v := y) hadj q', hsup, hx, hz =>
    have hy : y.1 ∈ T :=
      hsup y (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support q'))
    have hstep : (Γ.induce T).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hadj
    hstep.reachable.trans (induce_reachable_of_support_mem q'
      (fun u hu => hsup u (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem x hu)) hy hz)

private theorem vertexPathLen_eq_zero_of_zero {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ0 : ∀ v, ℓ v = 0) : ∀ {u v : Fin n} (q : Γ.Walk u v), vertexPathLen ℓ q = 0
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [vertexPathLen, hℓ0, vertexPathLen_eq_zero_of_zero hℓ0 q]

open Classical in
/-- Inductive ball-growing core on an induced vertex set `H : Finset (Fin n)`. -/
private theorem ballGrowing_ind {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hnoHeavy : ∀ v : Fin n, π.measure (vertexBall Γ ℓ v (1 / 8)) < 1 / 2)
    {σ Λ : ℝ} (hσ : 0 < σ) (hΛ : 0 ≤ Λ)
    (hdoub : ∀ (H : Finset (Fin n)) (v₀ : Fin n) (hv₀ : v₀ ∈ H),
      absorbedVol (inducedComp Γ H v₀ hv₀) (inducedDistFrom Γ H ℓ v₀ hv₀) ℓ σ (1 / 8) /
        absorbedVol (inducedComp Γ H v₀ hv₀) (inducedDistFrom Γ H ℓ v₀ hv₀) ℓ σ 0 ≤
        Real.exp Λ) :
    ∀ (m : ℕ) (H : Finset (Fin n)), H.card ≤ m →
      ∃ Z : Finset (Fin n), Z ⊆ H ∧
        (Z.card : ℝ) ≤ 8 * Λ * ((H.card : ℝ) * σ + ∑ u ∈ H, ℓ u) ∧
        ∀ c : (Γ.induce {v : Fin n | v ∈ H \ Z}).ConnectedComponent,
          π.measure (Finset.univ.filter (fun v =>
            ∃ hv : v ∈ H \ Z,
              (Γ.induce {x : Fin n | x ∈ H \ Z}).connectedComponentMk ⟨v, hv⟩ = c)) < 1 / 2 := by
  classical
  intro m
  induction m with
  | zero =>
    intro H hH
    have hH0 : H = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hH)
    subst hH0
    refine ⟨∅, Finset.Subset.refl _, by simp, fun c => ?_⟩
    obtain ⟨⟨v, hv⟩, _⟩ := c.exists_rep
    simp at hv
  | succ m ih =>
    intro H hH
    by_cases hHne : H.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hHne
      let C := inducedComp Γ H v₀ hv₀
      have hC_sub : C ⊆ H := Finset.filter_subset _ H
      have hv₀_C : v₀ ∈ C := Finset.mem_filter.mpr ⟨hv₀, hv₀, SimpleGraph.Reachable.refl _⟩
      have hnoEdge_C : ∀ u ∈ C, ∀ w ∈ H \ C, ¬ Γ.Adj u w := by
        intro u huC w hwHC huw
        obtain ⟨huH, hru⟩ := (Finset.mem_filter.mp huC).2
        have hwH : w ∈ H := (Finset.mem_sdiff.mp hwHC).1
        have hw_notC : w ∉ C := (Finset.mem_sdiff.mp hwHC).2
        have hadjH : (Γ.induce (H : Set (Fin n))).Adj ⟨u, huH⟩ ⟨w, hwH⟩ := huw
        exact hw_notC (Finset.mem_filter.mpr ⟨hwH, hwH, hru.trans hadjH.reachable⟩)
      by_cases hC_small : π.measure C < 1 / 2
      · -- `C` is already a small component; carve `C` with `Z_step = ∅` and recurse on `H \ C`.
        let H' := H \ C
        have hH'_lt : H'.card ≤ m := by
          have hcard : H'.card + C.card = H.card := Finset.card_sdiff_add_card_eq_card hC_sub
          have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨v₀, hv₀_C⟩
          omega
        obtain ⟨Z', hZ'_sub, hZ'_card, hZ'_comp⟩ := ih H' hH'_lt
        have hZ'_H : Z' ⊆ H := hZ'_sub.trans Finset.sdiff_subset
        refine ⟨Z', hZ'_H, ?_, ?_⟩
        · have hcard_le : (H'.card : ℝ) ≤ (H.card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
          have hsum_le : ∑ u ∈ H', ℓ u ≤ ∑ u ∈ H, ℓ u :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun u _ _ => hℓ u)
          exact hZ'_card.trans (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hcard_le (le_of_lt hσ)) hsum_le)
            (by positivity))
        · intro c
          obtain ⟨⟨w, hw⟩, hw_rep⟩ := c.exists_rep
          have hwH : w ∈ H := (Finset.mem_sdiff.mp hw).1
          have hwZ : w ∉ Z' := (Finset.mem_sdiff.mp hw).2
          have hwalk_C : ∀ {a b : {x : Fin n // x ∈ H \ Z'}},
              (Γ.induce {x : Fin n | x ∈ H \ Z'}).Walk a b → (a.1 ∈ C ↔ b.1 ∈ C) := by
            intro a b p
            induction p with
            | nil => exact Iff.rfl
            | @cons x y _ hadj _ ihp =>
              have hadj' : Γ.Adj x.1 y.1 := hadj
              have hxH : x.1 ∈ H := (Finset.mem_sdiff.mp x.2).1
              have hyH : y.1 ∈ H := (Finset.mem_sdiff.mp y.2).1
              have hstep : x.1 ∈ C ↔ y.1 ∈ C := by
                constructor
                · intro hxC
                  by_contra hy_notC
                  exact hnoEdge_C x.1 hxC y.1 (Finset.mem_sdiff.mpr ⟨hyH, hy_notC⟩) hadj'
                · intro hyC
                  by_contra hx_notC
                  exact hnoEdge_C y.1 hyC x.1 (Finset.mem_sdiff.mpr ⟨hxH, hx_notC⟩) hadj'.symm
              exact hstep.trans ihp
          by_cases hwC : w ∈ C
          · have hsubC : Finset.univ.filter (fun v =>
                ∃ hv : v ∈ H \ Z',
                  (Γ.induce {x : Fin n | x ∈ H \ Z'}).connectedComponentMk ⟨v, hv⟩ = c) ⊆ C := by
              intro v hv
              obtain ⟨hvHZ, hcv⟩ := (Finset.mem_filter.mp hv).2
              obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
              exact (hwalk_C p).mp hwC
            exact lt_of_le_of_lt (pi_measure_mono π hsubC) hC_small
          · have hwH' : w ∈ H' \ Z' :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwH, hwC⟩, hwZ⟩
            let c' := (Γ.induce {x : Fin n | x ∈ H' \ Z'}).connectedComponentMk ⟨w, hwH'⟩
            have hsub_c' : Finset.univ.filter (fun v =>
                ∃ hv : v ∈ H \ Z',
                  (Γ.induce {x : Fin n | x ∈ H \ Z'}).connectedComponentMk ⟨v, hv⟩ = c) ⊆
                Finset.univ.filter (fun v =>
                  ∃ hv : v ∈ H' \ Z',
                    (Γ.induce {x : Fin n | x ∈ H' \ Z'}).connectedComponentMk ⟨v, hv⟩ = c') := by
              intro v hv
              obtain ⟨hvHZ, hcv⟩ := (Finset.mem_filter.mp hv).2
              obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
              have hstay : ∀ u ∈ p.support, u.1 ∈ H' \ Z' := by
                intro u hu
                have hreach_wu : (Γ.induce {x : Fin n | x ∈ H \ Z'}).Reachable ⟨w, hw⟩ u :=
                  ⟨p.takeUntil u hu⟩
                obtain ⟨q⟩ := hreach_wu
                have hu_notC : u.1 ∉ C := fun huC => hwC ((hwalk_C q).mpr huC)
                exact Finset.mem_sdiff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp u.2).1, hu_notC⟩,
                   (Finset.mem_sdiff.mp u.2).2⟩
              have hvH' : v ∈ H' \ Z' := hstay ⟨v, hvHZ⟩ (SimpleGraph.Walk.end_mem_support p)
              have hreach' : (Γ.induce {x : Fin n | x ∈ H' \ Z'}).Reachable ⟨w, hwH'⟩ ⟨v, hvH'⟩ :=
                induce_reachable_of_support_mem p hstay hwH' hvH'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvH',
                (SimpleGraph.ConnectedComponent.sound hreach').symm⟩
            exact lt_of_le_of_lt (pi_measure_mono π hsub_c') (hZ'_comp c')
      · -- `1 / 2 ≤ π.measure C`: sweep `absorbedVol` on `C` and carve `A ∪ S`.
        let h := inducedDistFrom Γ H ℓ v₀ hv₀
        obtain ⟨θ, hθ_pos, hθ_lt, hS_card_raw⟩ := absorbedVol_log_sweep_exists C h hℓ hσ
        let A := C.filter (fun u => h u < θ - ℓ u / 2)
        let S := C.filter (fun u => |h u - θ| ≤ ℓ u / 2)
        let AS := C.filter (fun u => h u ≤ θ + ℓ u / 2)
        have hAS_eq : AS = A ∪ S := by
          ext u
          simp only [AS, A, S, Finset.mem_union, Finset.mem_filter, abs_le]
          constructor
          · rintro ⟨huC, hle⟩
            by_cases hlt : h u < θ - ℓ u / 2
            · exact Or.inl ⟨huC, hlt⟩
            · exact Or.inr ⟨huC, by linarith, by linarith⟩
          · rintro (⟨huC, hlt⟩ | ⟨huC, _, hle⟩)
            · exact ⟨huC, by linarith [hℓ u]⟩
            · exact ⟨huC, by linarith⟩
        have hS_sub_AS : S ⊆ AS := by rw [hAS_eq]; exact Finset.subset_union_right
        have hAS_sub_C : AS ⊆ C := Finset.filter_subset _ C
        have hAS_sub_H : AS ⊆ H := hAS_sub_C.trans hC_sub
        have hv₀_AS : v₀ ∈ AS := by
          refine Finset.mem_filter.mpr ⟨hv₀_C, ?_⟩
          have hv₀_zero : h v₀ = 0 := by
            dsimp only [h, inducedDistFrom]; rw [dif_pos hv₀]; exact subVertexDist_self Γ H hℓ _
          linarith [hℓ v₀]
        have hAS_pos : 1 ≤ AS.card := Finset.card_pos.mpr ⟨v₀, hv₀_AS⟩
        have hlog_le : Real.log (absorbedVol C h ℓ σ (1 / 8) / absorbedVol C h ℓ σ 0) ≤ Λ := by
          have hpos : 0 < absorbedVol C h ℓ σ (1 / 8) / absorbedVol C h ℓ σ 0 :=
            div_pos (absorbedVol_pos C h hℓ hσ (1 / 8)) (absorbedVol_pos C h hℓ hσ 0)
          exact (Real.log_le_log hpos (hdoub H v₀ hv₀)).trans_eq (Real.log_exp Λ)
        have hS_card : (S.card : ℝ) ≤ 8 * Λ * ((AS.card : ℝ) * σ + ∑ u ∈ AS, ℓ u) := by
          have hvol_nn : 0 ≤ σ + ∑ u ∈ AS, ℓ u :=
            add_nonneg (le_of_lt hσ) (Finset.sum_nonneg (fun u _ => hℓ u))
          have h1 : (S.card : ℝ) ≤ 8 * Λ * (σ + ∑ u ∈ AS, ℓ u) :=
            hS_card_raw.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) hvol_nn)
          have h2 : σ ≤ (AS.card : ℝ) * σ := by
            have h1R : (1 : ℝ) ≤ (AS.card : ℝ) := by exact_mod_cast hAS_pos
            nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        -- Recurse on `H' := H \ AS`.
        let H' := H \ AS
        have hH'_lt : H'.card ≤ m := by
          have hcard : H'.card + AS.card = H.card := Finset.card_sdiff_add_card_eq_card hAS_sub_H
          omega
        obtain ⟨Z', hZ'_sub, hZ'_card, hZ'_comp⟩ := ih H' hH'_lt
        let Z := S ∪ Z'
        have hSZ'_disj : Disjoint S Z' :=
          Finset.disjoint_of_subset_left hS_sub_AS
            (Finset.disjoint_of_subset_right hZ'_sub Finset.disjoint_sdiff)
        have hZ_sub_H : Z ⊆ H := Finset.union_subset (hS_sub_AS.trans hAS_sub_H)
          (hZ'_sub.trans Finset.sdiff_subset)
        -- Key: no edge of `Γ` connects `A` to `H'`.
        have hnoEdge_A_H' : ∀ u ∈ A, ∀ w ∈ H', ¬ Γ.Adj u w := by
          intro u huA w hwH' huw
          have huC : u ∈ C := (Finset.mem_filter.mp huA).1
          have hwH : w ∈ H := (Finset.mem_sdiff.mp hwH').1
          have hw_notAS : w ∉ AS := (Finset.mem_sdiff.mp hwH').2
          by_cases hwC : w ∈ C
          · have hlt_u : h u < θ - ℓ u / 2 := (Finset.mem_filter.mp huA).2
            have hgt_w : θ + ℓ w / 2 < h w := by
              by_contra hle; push Not at hle
              exact hw_notAS (Finset.mem_filter.mpr ⟨hwC, hle⟩)
            have huH : u ∈ H := hC_sub huC
            obtain ⟨_, hru⟩ := (Finset.mem_filter.mp huC).2
            have hadjH : (Γ.induce (H : Set (Fin n))).Adj ⟨u, huH⟩ ⟨w, hwH⟩ := huw
            have htri : subVertexDist Γ H ℓ ⟨v₀, hv₀⟩ ⟨w, hwH⟩ ≤
                subVertexDist Γ H ℓ ⟨v₀, hv₀⟩ ⟨u, huH⟩ + (ℓ u + ℓ w) / 2 := by
              have h1 := subVertexDist_triangle Γ H hℓ hru hadjH.reachable
              have h2 := subVertexDist_le_adj Γ H hℓ hadjH
              linarith
            have hhu : h u = subVertexDist Γ H ℓ ⟨v₀, hv₀⟩ ⟨u, huH⟩ := by
              dsimp only [h, inducedDistFrom]; rw [dif_pos huH]
            have hhw : h w = subVertexDist Γ H ℓ ⟨v₀, hv₀⟩ ⟨w, hwH⟩ := by
              dsimp only [h, inducedDistFrom]; rw [dif_pos hwH]
            linarith
          · exact hnoEdge_C u huC w (Finset.mem_sdiff.mpr ⟨hwH, hwC⟩) huw
        -- Key: `A ⊆ vertexBall Γ ℓ v₀ (1 / 8)`, hence `π.measure A < 1 / 2`.
        have hA_mass : π.measure A < 1 / 2 := by
          have hA_ball : A ⊆ vertexBall Γ ℓ v₀ (1 / 8) := by
            intro u huA
            have huC : u ∈ C := (Finset.mem_filter.mp huA).1
            have hu_lt : h u < θ - ℓ u / 2 := (Finset.mem_filter.mp huA).2
            obtain ⟨huH, hru⟩ := (Finset.mem_filter.mp huC).2
            have hmono := vertexDist_le_subVertexDist Γ H hℓ hru
            have hhu : h u = subVertexDist Γ H ℓ ⟨v₀, hv₀⟩ ⟨u, huH⟩ := by
              dsimp only [h, inducedDistFrom]; rw [dif_pos huH]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmono.1,
              hmono.2.trans (by linarith [hℓ u])⟩
          exact lt_of_le_of_lt (pi_measure_mono π hA_ball) (hnoHeavy v₀)
        -- Exact partition `H \ Z = A ∪ (H' \ Z')`.
        have hHZ_eq : H \ Z = A ∪ (H' \ Z') := by
          ext u
          simp only [Z, H', Finset.mem_sdiff, Finset.mem_union, not_or]
          constructor
          · rintro ⟨huH, huS, huZ'⟩
            by_cases huAS : u ∈ AS
            · rw [hAS_eq, Finset.mem_union] at huAS
              rcases huAS with huA | huS'
              · exact Or.inl huA
              · exact absurd huS' huS
            · exact Or.inr ⟨⟨huH, huAS⟩, huZ'⟩
          · rintro (huA | ⟨⟨huH, huAS⟩, huZ'⟩)
            · have huC : u ∈ C := (Finset.mem_filter.mp huA).1
              have hu_lt : h u < θ - ℓ u / 2 := (Finset.mem_filter.mp huA).2
              have huAS : u ∈ AS := by rw [hAS_eq]; exact Finset.mem_union_left S huA
              have hu_notS : u ∉ S := fun huS => by
                linarith [(abs_le.mp (Finset.mem_filter.mp huS).2).1]
              have hu_notZ' : u ∉ Z' := fun huZ' =>
                (Finset.mem_sdiff.mp (hZ'_sub huZ')).2 huAS
              exact ⟨hC_sub huC, hu_notS, hu_notZ'⟩
            · exact ⟨huH, fun huS => huAS (hS_sub_AS huS), huZ'⟩
        refine ⟨Z, hZ_sub_H, ?_, ?_⟩
        · -- Size bound: `|Z| = |S| + |Z'| ≤ 8 Λ (|H| σ + ∑_{u ∈ H} ℓ u)`.
          have hcard_Z : (Z.card : ℝ) = (S.card : ℝ) + (Z'.card : ℝ) := by
            exact_mod_cast Finset.card_union_of_disjoint hSZ'_disj
          have hcard_H : (AS.card : ℝ) + (H'.card : ℝ) = (H.card : ℝ) := by
            have hnat : H'.card + AS.card = H.card := Finset.card_sdiff_add_card_eq_card hAS_sub_H
            have hnat' : AS.card + H'.card = H.card := by omega
            exact_mod_cast hnat'
          have hsum_H : (∑ u ∈ AS, ℓ u) + (∑ u ∈ H', ℓ u) = ∑ u ∈ H, ℓ u := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAS_sub_H]
          have hcomb : 8 * Λ * ((AS.card : ℝ) * σ + ∑ u ∈ AS, ℓ u) +
              8 * Λ * ((H'.card : ℝ) * σ + ∑ u ∈ H', ℓ u) =
              8 * Λ * ((H.card : ℝ) * σ + ∑ u ∈ H, ℓ u) := by
            rw [← hcard_H, ← hsum_H]; ring
          rw [hcard_Z]
          linarith [hS_card, hZ'_card, hcomb]
        · -- Every component of `H \ Z` lies in `A` or in `H' \ Z'`.
          intro c
          obtain ⟨⟨w, hw⟩, hw_rep⟩ := c.exists_rep
          have hwalk_A : ∀ {a b : {x : Fin n // x ∈ H \ Z}},
              (Γ.induce {x : Fin n | x ∈ H \ Z}).Walk a b → (a.1 ∈ A ↔ b.1 ∈ A) := by
            intro a b p
            induction p with
            | nil => exact Iff.rfl
            | @cons x y _ hadj _ ihp =>
              have hadj' : Γ.Adj x.1 y.1 := hadj
              have hx_disj : x.1 ∈ A ∨ x.1 ∈ H' \ Z' :=
                Finset.mem_union.mp (by rw [← hHZ_eq]; exact x.2)
              have hy_disj : y.1 ∈ A ∨ y.1 ∈ H' \ Z' :=
                Finset.mem_union.mp (by rw [← hHZ_eq]; exact y.2)
              have hstep : x.1 ∈ A ↔ y.1 ∈ A := by
                constructor
                · intro hxA
                  rcases hy_disj with hyA | hyH'
                  · exact hyA
                  · exact absurd hadj' (hnoEdge_A_H' x.1 hxA y.1 (Finset.mem_sdiff.mp hyH').1)
                · intro hyA
                  rcases hx_disj with hxA | hxH'
                  · exact hxA
                  · exact absurd hadj'.symm (hnoEdge_A_H' y.1 hyA x.1 (Finset.mem_sdiff.mp hxH').1)
              exact hstep.trans ihp
          rcases Finset.mem_union.mp
            (by rw [← hHZ_eq]; exact hw : w ∈ A ∪ (H' \ Z')) with hwA | hwH'
          · have hsubA : Finset.univ.filter (fun v =>
                ∃ hv : v ∈ H \ Z,
                  (Γ.induce {x : Fin n | x ∈ H \ Z}).connectedComponentMk ⟨v, hv⟩ = c) ⊆ A := by
              intro v hv
              obtain ⟨hvHZ, hcv⟩ := (Finset.mem_filter.mp hv).2
              obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
              exact (hwalk_A p).mp hwA
            exact lt_of_le_of_lt (pi_measure_mono π hsubA) hA_mass
          · have hw_notA : w ∉ A := fun hwA =>
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwH').1).2
                (by rw [hAS_eq]; exact Finset.mem_union_left S hwA)
            let c' := (Γ.induce {x : Fin n | x ∈ H' \ Z'}).connectedComponentMk ⟨w, hwH'⟩
            have hsub_c' : Finset.univ.filter (fun v =>
                ∃ hv : v ∈ H \ Z,
                  (Γ.induce {x : Fin n | x ∈ H \ Z}).connectedComponentMk ⟨v, hv⟩ = c) ⊆
                Finset.univ.filter (fun v =>
                  ∃ hv : v ∈ H' \ Z',
                    (Γ.induce {x : Fin n | x ∈ H' \ Z'}).connectedComponentMk ⟨v, hv⟩ = c') := by
              intro v hv
              obtain ⟨hvHZ, hcv⟩ := (Finset.mem_filter.mp hv).2
              obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
              have hstay : ∀ u ∈ p.support, u.1 ∈ H' \ Z' := by
                intro u hu
                obtain ⟨q⟩ : (Γ.induce {x : Fin n | x ∈ H \ Z}).Reachable ⟨w, hw⟩ u :=
                  ⟨p.takeUntil u hu⟩
                have hu_notA : u.1 ∉ A := fun huA => hw_notA ((hwalk_A q).mpr huA)
                have hu_mem : u.1 ∈ A ∪ (H' \ Z') := by rw [← hHZ_eq]; exact u.2
                rcases Finset.mem_union.mp hu_mem with huA | huH'
                · exact absurd huA hu_notA
                · exact huH'
              have hvH' : v ∈ H' \ Z' := hstay ⟨v, hvHZ⟩ (SimpleGraph.Walk.end_mem_support p)
              have hreach' : (Γ.induce {x : Fin n | x ∈ H' \ Z'}).Reachable ⟨w, hwH'⟩ ⟨v, hvH'⟩ :=
                induce_reachable_of_support_mem p hstay hwH' hvH'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvH',
                (SimpleGraph.ConnectedComponent.sound hreach').symm⟩
            exact lt_of_le_of_lt (pi_measure_mono π hsub_c') (hZ'_comp c')
    · rw [Finset.not_nonempty_iff_eq_empty] at hHne
      subst hHne
      refine ⟨∅, Finset.Subset.refl _, by simp, fun c => ?_⟩
      obtain ⟨⟨v, hv⟩, _⟩ := c.exists_rep
      simp at hv

open Classical in
/-- Convert a component bound on `Finset.univ \ Z` into `HasComponentSeparator Γ π`. -/
private theorem compVerts_of_univ_sdiff {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (Z : Finset (Fin n)) {θ : ℝ}
    (hcomp : ∀ c : (Γ.induce {v : Fin n | v ∈ Finset.univ \ Z}).ConnectedComponent,
      π.measure (Finset.univ.filter (fun v =>
        ∃ hv : v ∈ Finset.univ \ Z,
          (Γ.induce {x : Fin n | x ∈ Finset.univ \ Z}).connectedComponentMk ⟨v, hv⟩ = c)) ≤ θ) :
    ∀ c : (Γ.induce {v : Fin n | v ∉ Z}).ConnectedComponent,
      π.measure (compVerts Γ Z c) ≤ θ := by
  classical
  intro c
  obtain ⟨⟨w, hw⟩, hw_rep⟩ := c.exists_rep
  have hw' : w ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
  let c' := (Γ.induce {v : Fin n | v ∈ Finset.univ \ Z}).connectedComponentMk ⟨w, hw'⟩
  have hsub : compVerts Γ Z c =
      Finset.univ.filter (fun v =>
        ∃ hv : v ∈ Finset.univ \ Z,
          (Γ.induce {x : Fin n | x ∈ Finset.univ \ Z}).connectedComponentMk ⟨v, hv⟩ = c') := by
    ext v
    simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvZ, hcv⟩
      have hv' : v ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvZ⟩
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
      have hreach' : (Γ.induce {x : Fin n | x ∈ Finset.univ \ Z}).Reachable ⟨w, hw'⟩ ⟨v, hv'⟩ := by
        have hlift : ∀ {a b : {x : Fin n // x ∉ Z}}
            (q : (Γ.induce {x : Fin n | x ∉ Z}).Walk a b),
            (Γ.induce {x : Fin n | x ∈ Finset.univ \ Z}).Reachable
              ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a.1, a.2⟩⟩
              ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b.1, b.2⟩⟩ := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y _ hadj _ ihq =>
            have hstep : (Γ.induce {x : Fin n | x ∈ Finset.univ \ Z}).Adj
                ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
                ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩ := hadj
            exact hstep.reachable.trans ihq
        exact hlift p
      exact ⟨hv', (SimpleGraph.ConnectedComponent.sound hreach').symm⟩
    · rintro ⟨hv', hcv'⟩
      have hvZ : v ∉ Z := (Finset.mem_sdiff.mp hv').2
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hcv'.symm
      have hreach : (Γ.induce {x : Fin n | x ∉ Z}).Reachable ⟨w, hw⟩ ⟨v, hvZ⟩ := by
        have hlift : ∀ {a b : {x : Fin n // x ∈ Finset.univ \ Z}}
            (q : (Γ.induce {x : Fin n | x ∈ Finset.univ \ Z}).Walk a b),
            (Γ.induce {x : Fin n | x ∉ Z}).Reachable
              ⟨a.1, (Finset.mem_sdiff.mp a.2).2⟩
              ⟨b.1, (Finset.mem_sdiff.mp b.2).2⟩ := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y _ hadj _ ihq =>
            have hstep : (Γ.induce {x : Fin n | x ∉ Z}).Adj
                ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
                ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩ := hadj
            exact hstep.reachable.trans ihq
        exact hlift p
      exact ⟨hvZ, (SimpleGraph.ConnectedComponent.sound hreach).symm.trans hw_rep⟩
  rw [hsub]
  exact hcomp c'

/-- **Local-Doubling Vertex-Weighted Ball-Growing**:
if every radius-`1 / 8` ball in `(Γ, vertexDist Γ ℓ)` has `π`-mass `< 1 / 2`, `0 < ∑ v, ℓ v`,
and every induced component satisfies the local-doubling bound
`inducedAbsorbedVol Γ H ℓ v₀ hv₀ (1 / 8) / inducedAbsorbedVol Γ H ℓ v₀ hv₀ 0 ≤ Real.exp Λ`
(`0 ≤ Λ`), then `(Γ, π)` has a `1 / 2`-component separator of size at most `16 Λ ∑ v, ℓ v`. -/
theorem ballGrowing_localDoubling_sep {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (hL : 0 < ∑ v : Fin n, ℓ v)
    (hnoHeavy : ∀ v : Fin n, π.measure (vertexBall Γ ℓ v (1 / 8)) < 1 / 2)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hdoub : ∀ (H : Finset (Fin n)) (v₀ : Fin n) (hv₀ : v₀ ∈ H),
      inducedAbsorbedVol Γ H ℓ v₀ hv₀ (1 / 8) / inducedAbsorbedVol Γ H ℓ v₀ hv₀ 0 ≤ Real.exp Λ) :
    HasComponentSeparator Γ π (16 * Λ * ∑ v : Fin n, ℓ v) (1 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr π.pos_n
  set σ : ℝ := (∑ v : Fin n, ℓ v) / (n : ℝ)
  have hσ : 0 < σ := div_pos hL hn_pos
  obtain ⟨Z, _, hZcard, hZcomp⟩ :=
    ballGrowing_ind Γ π hℓ hnoHeavy hσ hΛ hdoub n Finset.univ (by simp)
  have hcard_eq : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  rw [hcard_eq] at hZcard
  have hns : (n : ℝ) * σ = ∑ v : Fin n, ℓ v := mul_div_cancel₀ _ (ne_of_gt hn_pos)
  rw [hns] at hZcard
  refine ⟨Z, by linarith, compVerts_of_univ_sdiff Γ π Z (fun c => le_of_lt (hZcomp c))⟩

/-- **Unconditional Vertex-Weighted Ball-Growing**:
if every radius-`1 / 8` ball in `(Γ, vertexDist Γ ℓ)` has `π`-mass `< 1 / 2`, then
`(Γ, π)` has a `1 / 2`-component separator of size at most `16 * Real.log (n + 1) * ∑ v, ℓ v`. -/
theorem ballGrowing_vertexWeighted_sep {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hnoHeavy : ∀ v : Fin n, π.measure (vertexBall Γ ℓ v (1 / 8)) < 1 / 2) :
    HasComponentSeparator Γ π (16 * Real.log ((n : ℝ) + 1) * ∑ v : Fin n, ℓ v) (1 / 2) := by
  classical
  have hL_nn : 0 ≤ ∑ v : Fin n, ℓ v := Finset.sum_nonneg (fun v _ => hℓ v)
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · -- Degenerate case `∑ v, ℓ v = 0`: every connected component lies in `vertexBall Γ ℓ v (1/8)`,
    -- so `Z = ∅` already has every component of `π`-mass `< 1 / 2`.
    have hℓ0 : ∀ v : Fin n, ℓ v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hℓ w)).mp hL0.symm v (Finset.mem_univ v)
    refine ⟨∅, by simp [← hL0], fun c => ?_⟩
    obtain ⟨⟨w, _⟩, hw_rep⟩ := c.exists_rep
    have hsub : compVerts Γ ∅ c ⊆ vertexBall Γ ℓ w (1 / 8) := by
      intro u hu
      obtain ⟨hu0, hcu⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcu.symm)
      have hreach : Γ.Reachable w u :=
        ⟨p.map (SimpleGraph.Embedding.induce {v : Fin n | v ∉ (∅ : Finset (Fin n))}).toHom⟩
      have hd0 : vertexDist Γ ℓ w u = 0 := by
        obtain ⟨q⟩ := hreach
        exact le_antisymm
          ((vertexDist_le_walkLen Γ hℓ q).trans_eq (vertexPathLen_eq_zero_of_zero hℓ0 q))
          (vertexDist_nonneg Γ hℓ w u)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hreach, by linarith⟩
    exact le_of_lt (lt_of_le_of_lt (pi_measure_mono π hsub) (hnoHeavy w))
  · have hn_pos : 0 < n := π.pos_n
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hΛ : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    refine ballGrowing_localDoubling_sep Γ π hℓ hL_pos hnoHeavy hΛ ?_
    intro H v₀ hv₀
    rw [Real.exp_log (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
    exact absorbedVol_ratio_le_n_add_one hn_pos _ _ hℓ hL_pos (1 / 8)

end BallGrowing

/-! ## Section 6: Padded-Decomposition + Heavy-Ball Bridge -/

section PaddedDecomp

/-- A `(R, β)`-padded vertex decomposition of `(Γ, ℓ)`: a boundary set `Z` of size at most
`β * (∑ v, ℓ v) / R` such that every connected component of `Γ - Z` has
`vertexDist Γ ℓ`-diameter at most `R`. -/
def HasPaddedVertexDecomp {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (R β : ℝ) : Prop :=
  ∃ Z : Finset (Fin n),
    (Z.card : ℝ) ≤ β * (∑ v : Fin n, ℓ v) / R ∧
    ∀ c : (Γ.induce {v : Fin n | v ∉ Z}).ConnectedComponent,
      ∀ u ∈ compVerts Γ Z c, ∀ v ∈ compVerts Γ Z c,
        Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ R

/-- **Padded-Decomposition + Heavy-Ball Bridge**:
given a centred embedding `f` with `3 / 4 ≤ normSq π f`, `∀ v, vecNormSq (f v) ≤ κ`
(`1 ≤ κ`), edge-Lipschitz `‖f(u) - f(v)‖₂ ≤ (ℓ(u) + ℓ(v)) / 2`, and ANY
`(1 / 8, β)`-padded vertex decomposition (`0 ≤ β`), `(Γ, π)` admits a
`(1 - 1 / (8 κ))`-component separator of size at most `8 * max 1 β * ∑ v, ℓ v`. -/
theorem paddedDecomp_plus_heavyBall_sep {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm : (3 / 4 : ℝ) ≤ normSq π f) (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {β : ℝ} (hpad : HasPaddedVertexDecomp Γ ℓ (1 / 8) β) :
    HasComponentSeparator Γ π (8 * max 1 β * ∑ v : Fin n, ℓ v) (1 - 1 / (8 * κ)) := by
  obtain ⟨Z, hZcard, hdiam⟩ := hpad
  have hL_nn : 0 ≤ ∑ v : Fin n, ℓ v := Finset.sum_nonneg (fun v _ => hℓ v)
  by_cases hheavy : ∃ c : (Γ.induce {v : Fin n | v ∉ Z}).ConnectedComponent,
      (1 / 2 : ℝ) ≤ π.measure (compVerts Γ Z c)
  · obtain ⟨c, hc_mass⟩ := hheavy
    let K := compVerts Γ Z c
    have hK_ne : K.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : π.measure K = 0 := by rw [hemp]; simp [ProbMeasure.measure]
      linarith
    obtain ⟨v₀, hv₀⟩ := hK_ne
    have hK_diam : ∀ u ∈ K, ∀ v ∈ K, Γ.Reachable u v ∧ vertexDist Γ ℓ u v ≤ 1 / 4 := by
      intro u hu v hv
      have h := hdiam c u hu v hv
      exact ⟨h.1, by linarith [h.2]⟩
    obtain ⟨θ, _, _, hcard, hcomp⟩ :=
      heavyBall_singleSource_dijkstra_sep Γ π hκ hcent hnorm hbound hℓ hf_lip hc_mass hK_diam hv₀
    have h4_le : 4 * ∑ v : Fin n, ℓ v ≤ 8 * max 1 β * ∑ v : Fin n, ℓ v := by
      have h1 : (4 : ℝ) ≤ 8 * max 1 β := by linarith [le_max_left (1 : ℝ) β]
      exact mul_le_mul_of_nonneg_right h1 hL_nn
    exact ⟨threshS (truncVertexDist Γ ℓ v₀ (1 / 2)) ℓ θ, hcard.trans h4_le, hcomp⟩
  · push Not at hheavy
    have hZ_le : (Z.card : ℝ) ≤ 8 * max 1 β * ∑ v : Fin n, ℓ v := by
      have h1 : β * (∑ v : Fin n, ℓ v) / (1 / 8 : ℝ) = 8 * β * ∑ v : Fin n, ℓ v := by ring
      have h2 : 8 * β * ∑ v : Fin n, ℓ v ≤ 8 * max 1 β * ∑ v : Fin n, ℓ v :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) β) (by norm_num)) hL_nn
      linarith
    have hhalf_le : (1 / 2 : ℝ) ≤ 1 - 1 / (8 * κ) := by
      have h1 : 1 / (8 * κ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    exact ⟨Z, hZ_le, fun c => (le_of_lt (hheavy c)).trans hhalf_le⟩

end PaddedDecomp

/-! ## Section 7: Unified Rounding Parameter & Theorem -/

section UnifiedRounding

open Classical in
/-- Convert `vertexLength_rademacher_rounding_exists` (from `LineEmbeddingTransfer.lean`)
into a `HasComponentSeparator` bound at component threshold `1 - 1 / (33554432 * κ)`. -/
theorem rademacher_componentSeparator_exists {n m k : ℕ}
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hf : IsBalanced π κ f)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    let L_rad := (∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
      Real.sqrt κ * ∑ u : Fin n, ℓ u
    HasComponentSeparator Γ π (196608 * L_rad) (1 - 1 / (33554432 * κ)) := by
  intro L_rad
  obtain ⟨S, hbal, hcard, _⟩ := vertexLength_rademacher_rounding_exists hbi π hκ hf hℓ hf_lip
  let Z : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)
  let B : Finset (Fin n) := Sᶜ \ Z
  have hSZ : Disjoint S Z := by
    rw [Finset.disjoint_left]
    intro v hvS hvZ
    exact Finset.mem_compl.mp (Finset.mem_filter.mp hvZ).2.1 hvS
  have hSB : Disjoint S B :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_compl_right
  have hZB : Disjoint Z B := Finset.disjoint_sdiff
  have huniv : S ∪ Z ∪ B = Finset.univ := by
    ext v
    simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_univ, iff_true]
    by_cases hvS : v ∈ S
    · exact Or.inl (Or.inl hvS)
    · by_cases hvZ : v ∈ Z
      · exact Or.inl (Or.inr hvZ)
      · exact Or.inr ⟨hvS, hvZ⟩
  have hnoEdge : ∀ u ∈ S, ∀ v ∈ B, ¬ Γ.Adj u v := by
    intro u huS v hvB huv
    have hvSc : v ∈ Sᶜ := (Finset.mem_sdiff.mp hvB).1
    have hv_notZ : v ∉ Z := (Finset.mem_sdiff.mp hvB).2
    exact hv_notZ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvSc, u, huS, huv⟩)
  refine ⟨Z, hcard, fun c => ?_⟩
  rcases compVerts_subset_left_or_right Γ hSZ hSB hZB huniv hnoEdge c with hsubS | hsubB
  · have h1 : π.measure (compVerts Γ Z c) ≤ π.measure S := pi_measure_mono π hsubS
    have h2 : π.measure S = 1 - π.measure Sᶜ := by linarith [π.measure_add_compl S]
    linarith [min_le_right (π.measure S) (π.measure Sᶜ)]
  · have h1 : π.measure (compVerts Γ Z c) ≤ π.measure Sᶜ :=
      pi_measure_mono π (hsubB.trans Finset.sdiff_subset)
    rw [π.measure_compl S] at h1
    linarith [min_le_left (π.measure S) (π.measure Sᶜ)]

open Classical in
/-- Explicit unified rounding parameter combining all four rounding mechanisms with
zero hidden constants:
1. Per-vertex degree Rademacher rounding (`196608 * (∑ ℓ_u √log(2 + deg u) + √κ L)`),
2. Vertex-weighted ball-growing (`16 * log(n + 1) * L`),
3. Maximum single-source Dijkstra quantile-gap sweep (`L / maxQuantileGap`), and
4. Heavy-ball single-source Dijkstra elimination (`4 * L` when a heavy radius-`1/8` ball exists). -/
noncomputable def unifiedRoundingParam {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (ℓ : Fin n → ℝ) (κ : ℝ) : ℝ :=
  let L := ∑ v : Fin n, ℓ v
  let radBound :=
    196608 * ((∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) + Real.sqrt κ * L)
  let bgBound := 16 * Real.log ((n : ℝ) + 1) * L
  let gap := maxQuantileGap Γ π ℓ (1 / (33554432 * κ))
  let gapBound := if 0 < gap then L / gap else bgBound
  let heavyBound :=
    if ∃ v₀ : Fin n, (1 / 2 : ℝ) ≤ π.measure (vertexBall Γ ℓ v₀ (1 / 8)) then 4 * L else bgBound
  min (min radBound bgBound) (min gapBound heavyBound)

/-- **Unified Rounding Theorem** (`unified_rounding_exists`):
for any bidirected graph `(G, Γ)`, probability measure `π`, `κ`-balanced embedding `f`
(`1 ≤ κ`), and edge-Lipschitz vertex lengths `ℓ ≥ 0`, `(Γ, π)` admits a
`(1 - 1 / (33554432 * κ))`-component separator of size at most
`unifiedRoundingParam Γ π ℓ κ`. -/
theorem unified_rounding_exists {n m k : ℕ}
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hf : IsBalanced π κ f)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ) (1 - 1 / (33554432 * κ)) := by
  classical
  let L := ∑ v : Fin n, ℓ v
  have hL_nn : 0 ≤ L := Finset.sum_nonneg (fun v _ => hℓ v)
  have hnorm : (3 / 4 : ℝ) ≤ normSq π f := by linarith [hf.1.2]
  have hθ_heavy : (1 - 1 / (8 * κ) : ℝ) ≤ 1 - 1 / (33554432 * κ) := by
    have h1 : 1 / (33554432 * κ) ≤ 1 / (8 * κ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hθ_half : (1 / 2 : ℝ) ≤ 1 - 1 / (33554432 * κ) := by
    have h1 : 1 / (33554432 * κ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hα_le1 : (1 / (33554432 * κ) : ℝ) ≤ 1 := by
    exact (div_le_one (by positivity)).mpr (by linarith)
  have h4_le_bg : 4 * L ≤ 16 * Real.log ((n : ℝ) + 1) * L := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast π.pos_n
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) hL_nn
  -- 1. Rademacher bound
  have hRad : HasComponentSeparator Γ π
      (196608 * ((∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) + Real.sqrt κ * L))
      (1 - 1 / (33554432 * κ)) :=
    rademacher_componentSeparator_exists hbi π hκ hf hℓ hf_lip
  -- 2. Heavy-ball or ball-growing dichotomy (gives both `heavyBound` and `bgBound`)
  have hHeavy : HasComponentSeparator Γ π
      (if ∃ v₀ : Fin n, (1 / 2 : ℝ) ≤ π.measure (vertexBall Γ ℓ v₀ (1 / 8))
       then 4 * L else 16 * Real.log ((n : ℝ) + 1) * L)
      (1 - 1 / (33554432 * κ)) := by
    by_cases hex : ∃ v₀ : Fin n, (1 / 2 : ℝ) ≤ π.measure (vertexBall Γ ℓ v₀ (1 / 8))
    · rw [if_pos hex]
      obtain ⟨v₀, hv₀⟩ := hex
      obtain ⟨Z, hZc, hZcomp⟩ :=
        heavyBall_radiusEighth_dijkstra_sep Γ π hκ hf.1.1 hnorm hf.2 hℓ hf_lip hv₀
      exact ⟨Z, hZc, fun c => (hZcomp c).trans hθ_heavy⟩
    · rw [if_neg hex]
      push Not at hex
      obtain ⟨Z, hZc, hZcomp⟩ := ballGrowing_vertexWeighted_sep Γ π hℓ hex
      exact ⟨Z, hZc, fun c => (hZcomp c).trans hθ_half⟩
  have hBG : HasComponentSeparator Γ π (16 * Real.log ((n : ℝ) + 1) * L)
      (1 - 1 / (33554432 * κ)) := by
    obtain ⟨Z, hZc, hZcomp⟩ := hHeavy
    refine ⟨Z, hZc.trans ?_, hZcomp⟩
    split_ifs
    · exact h4_le_bg
    · exact le_rfl
  -- 3. Quantile-gap bound
  have hGap : HasComponentSeparator Γ π
      (if 0 < maxQuantileGap Γ π ℓ (1 / (33554432 * κ))
       then L / maxQuantileGap Γ π ℓ (1 / (33554432 * κ))
       else 16 * Real.log ((n : ℝ) + 1) * L)
      (1 - 1 / (33554432 * κ)) := by
    by_cases hg : 0 < maxQuantileGap Γ π ℓ (1 / (33554432 * κ))
    · rw [if_pos hg]
      exact maxQuantileGap_sep Γ π hℓ hα_le1 hg
    · rw [if_neg hg]; exact hBG
  -- Combine all four via `min`.
  have hmin_sep : ∀ {s₁ s₂ θ : ℝ},
      HasComponentSeparator Γ π s₁ θ → HasComponentSeparator Γ π s₂ θ →
      HasComponentSeparator Γ π (min s₁ s₂) θ := by
    intro s₁ s₂ θ h₁ h₂
    rcases le_total s₁ s₂ with hle | hle
    · rw [min_eq_left hle]; exact h₁
    · rw [min_eq_right hle]; exact h₂
  unfold unifiedRoundingParam
  exact hmin_sep (hmin_sep hRad hBG) (hmin_sep hGap hHeavy)

/-- **Unified Rounding with Padded Decomposition**:
combining `unified_rounding_exists` with `paddedDecomp_plus_heavyBall_sep`
achieves `min (unifiedRoundingParam Γ π ℓ κ) (8 * max 1 β * ∑ v, ℓ v)`. -/
theorem unified_rounding_with_paddedDecomp {n m k : ℕ}
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hf : IsBalanced π κ f)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2)
    {β : ℝ} (hpad : HasPaddedVertexDecomp Γ ℓ (1 / 8) β) :
    HasComponentSeparator Γ π
      (min (unifiedRoundingParam Γ π ℓ κ) (8 * max 1 β * ∑ v : Fin n, ℓ v))
      (1 - 1 / (33554432 * κ)) := by
  have h1 := unified_rounding_exists hbi π hκ hf hℓ hf_lip
  have h2 : HasComponentSeparator Γ π (8 * max 1 β * ∑ v : Fin n, ℓ v)
      (1 - 1 / (33554432 * κ)) := by
    obtain ⟨Z, hZc, hZcomp⟩ :=
      paddedDecomp_plus_heavyBall_sep Γ π hκ hf.1.1 (by linarith [hf.1.2]) hf.2 hℓ hf_lip hpad
    have hθ : (1 - 1 / (8 * κ) : ℝ) ≤ 1 - 1 / (33554432 * κ) := by
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 8 * κ)
        (by linarith : 8 * κ ≤ 33554432 * κ)
      linarith
    exact ⟨Z, hZc, fun c => (hZcomp c).trans hθ⟩
  rcases le_total (unifiedRoundingParam Γ π ℓ κ) (8 * max 1 β * ∑ v : Fin n, ℓ v) with hle | hle
  · rw [min_eq_left hle]; exact h1
  · rw [min_eq_right hle]; exact h2

end UnifiedRounding

end Formalgo.Algorithms.DirectedSpectralCuts.Math

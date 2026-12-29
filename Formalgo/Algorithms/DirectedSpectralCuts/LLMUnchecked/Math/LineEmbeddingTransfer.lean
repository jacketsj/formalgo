import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Transfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Rounding

set_option linter.all false

/-!
# Average-Distortion Line-Embedding Transfer & Per-Vertex Degree Rounding

Pure-mathematics formalization of two positive structural theorems connecting
vertex-weighted shortest-path metrics, low-average-distortion line embeddings,
balanced spectral expansion `γ_{5/3}`, and per-vertex-degree Rademacher rounding:

1. **Vertex-weighted edge-Lipschitzness & shortest-path distance**
   (`IsEdgeVertexLip`, `vertexPathLen`, `vertexDist`, `vertexDistSet`,
   `avgVertexDist`, `lineSpread`), including symmetry, triangle inequality,
   and exact characterization of edge-Lipschitz maps.
2. **Exact Line-Spread vs. Median-Set Distance Equivalence (constant 4)**
   (`lineSpread_ge_medianDist`, `lineSpread_le_four_medianDist`).
3. **Theorem A.1 — Hereditary Average-Distortion Line-Embedding Transfer**
   (`gamma_balanced_le_of_lineAvgDistortion` giving `≤ 4 D² / Δ₀²` and
   companion median-set form `gamma_balanced_le_of_medianDist` giving
   `≤ 2 / δ₀²`), proved via `gamma_balanced_le_two_of_hereditary_gammaInfty`
   and `embedCost_le_two_dualPair` (weak duality only — zero strong LP duality).
4. **Sharpened Per-Vertex Degree Lemma 13.2**
   (`vertexLength_rademacher_rounding_exists`): given a `κ`-balanced embedding
   satisfying `‖f(u) - f(v)‖₂ ≤ (ℓ(u) + ℓ(v)) / 2` along edges of `Γ`, there is
   an `Ω(1 / κ)`-balanced cut whose unit-capacity vertex boundary has size at
   most `O(∑_u ℓ(u) √(log(2 + deg_Γ(u))) + √κ ∑_u ℓ(u))`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Section 1: Vertex-Weighted Edge-Lipschitzness and Shortest-Path Distance -/

/-- A 1D map `g : Fin n → ℝ` is edge-Lipschitz with respect to vertex lengths
`ℓ : Fin n → ℝ` on `Γ` if `|g(u) - g(v)| ≤ (ℓ(u) + ℓ(v)) / 2` on every edge. -/
def IsEdgeVertexLip {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (g : Fin n → ℝ) : Prop :=
  ∀ u v : Fin n, Γ.Adj u v → |g u - g v| ≤ (ℓ u + ℓ v) / 2

/-- Vertex-weighted length of a walk `p : Γ.Walk u v`, summing `(ℓ(a) + ℓ(b)) / 2`
along every edge `{a, b}` of `p`. -/
noncomputable def vertexPathLen {n : ℕ} {Γ : SimpleGraph (Fin n)} (ℓ : Fin n → ℝ) :
    ∀ {u v : Fin n}, Γ.Walk u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons (u := a) (v := b) _ p => (ℓ a + ℓ b) / 2 + vertexPathLen ℓ p

theorem vertexPathLen_nonneg {n : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) :
    ∀ {u v : Fin n} (p : Γ.Walk u v), 0 ≤ vertexPathLen ℓ p
  | _, _, .nil => le_rfl
  | _, _, .cons (u := a) (v := b) _ p => by
    unfold vertexPathLen
    linarith [hℓ a, hℓ b, vertexPathLen_nonneg hℓ p]

theorem vertexPathLen_append {n : ℕ} {Γ : SimpleGraph (Fin n)} (ℓ : Fin n → ℝ) :
    ∀ {u v w : Fin n} (p : Γ.Walk u v) (q : Γ.Walk v w),
      vertexPathLen ℓ (p.append q) = vertexPathLen ℓ p + vertexPathLen ℓ q
  | _, _, _, .nil, q => by simp [vertexPathLen]
  | _, _, _, .cons _ p, q => by
    simp only [SimpleGraph.Walk.cons_append, vertexPathLen]
    rw [vertexPathLen_append ℓ p q]
    ring

private theorem vertexPathLen_reverseAux {n : ℕ} {Γ : SimpleGraph (Fin n)} (ℓ : Fin n → ℝ) :
    ∀ {u v w : Fin n} (p : Γ.Walk u v) (q : Γ.Walk u w),
      vertexPathLen ℓ (p.reverseAux q) = vertexPathLen ℓ p + vertexPathLen ℓ q
  | _, _, _, .nil, q => by simp [SimpleGraph.Walk.reverseAux, vertexPathLen]
  | _, _, _, .cons h p, q => by
    simp only [SimpleGraph.Walk.reverseAux, vertexPathLen]
    rw [vertexPathLen_reverseAux ℓ p (SimpleGraph.Walk.cons h.symm q), vertexPathLen]
    ring

theorem vertexPathLen_reverse {n : ℕ} {Γ : SimpleGraph (Fin n)} (ℓ : Fin n → ℝ)
    {u v : Fin n} (p : Γ.Walk u v) :
    vertexPathLen ℓ p.reverse = vertexPathLen ℓ p := by
  rw [SimpleGraph.Walk.reverse, vertexPathLen_reverseAux, vertexPathLen, add_zero]

theorem abs_sub_le_vertexPathLen {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ g : Fin n → ℝ} (hLip : IsEdgeVertexLip Γ ℓ g) :
    ∀ {u v : Fin n} (p : Γ.Walk u v), |g u - g v| ≤ vertexPathLen ℓ p
  | _, _, .nil => by simp [vertexPathLen]
  | _, _, .cons (u := a) (v := b) (w := c) hab p => by
    unfold vertexPathLen
    have hstep := hLip a b hab
    have htail := abs_sub_le_vertexPathLen hLip p
    have htri : |g a - g c| ≤ |g a - g b| + |g b - g c| := abs_sub_le (g a) (g b) (g c)
    linarith

/-- Shortest-path distance `d_ℓ(u, v)` induced by edge weights `(ℓ(a) + ℓ(b)) / 2`
(equal to `0` when `u` and `v` are in different connected components). -/
noncomputable def vertexDist {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (u v : Fin n) : ℝ :=
  sInf { r : ℝ | ∃ p : Γ.Walk u v, r = vertexPathLen ℓ p }

theorem vertexDist_bddBelow {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (u v : Fin n) :
    BddBelow { r : ℝ | ∃ p : Γ.Walk u v, r = vertexPathLen ℓ p } := by
  refine ⟨0, ?_⟩
  rintro r ⟨p, rfl⟩
  exact vertexPathLen_nonneg hℓ p

theorem vertexDist_nonneg {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (u v : Fin n) :
    0 ≤ vertexDist Γ ℓ u v := by
  unfold vertexDist
  by_cases hne : { r : ℝ | ∃ p : Γ.Walk u v, r = vertexPathLen ℓ p }.Nonempty
  · exact le_csInf hne (fun r ⟨p, hp⟩ => hp ▸ vertexPathLen_nonneg hℓ p)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem vertexDist_le_walkLen {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {u v : Fin n} (p : Γ.Walk u v) :
    vertexDist Γ ℓ u v ≤ vertexPathLen ℓ p :=
  csInf_le (vertexDist_bddBelow Γ hℓ u v) ⟨p, rfl⟩

theorem vertexDist_self {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (u : Fin n) :
    vertexDist Γ ℓ u u = 0 := by
  apply le_antisymm
  · exact (vertexDist_le_walkLen Γ hℓ (SimpleGraph.Walk.nil : Γ.Walk u u)).trans_eq rfl
  · exact vertexDist_nonneg Γ hℓ u u

theorem vertexDist_le_adj {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {u v : Fin n} (huv : Γ.Adj u v) :
    vertexDist Γ ℓ u v ≤ (ℓ u + ℓ v) / 2 := by
  have h := vertexDist_le_walkLen Γ hℓ (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)
  simpa [vertexPathLen] using h

theorem vertexDist_symm {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (u v : Fin n) :
    vertexDist Γ ℓ u v = vertexDist Γ ℓ v u := by
  unfold vertexDist
  congr 1
  ext r
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.reverse, (vertexPathLen_reverse ℓ p).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.reverse, (vertexPathLen_reverse ℓ p).symm⟩

theorem vertexDist_triangle {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {u w v : Fin n}
    (huw : Γ.Reachable u w) (hwv : Γ.Reachable w v) :
    vertexDist Γ ℓ u v ≤ vertexDist Γ ℓ u w + vertexDist Γ ℓ w v := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p₀⟩ := huw
  obtain ⟨q₀⟩ := hwv
  have hne1 : { r : ℝ | ∃ p : Γ.Walk u w, r = vertexPathLen ℓ p }.Nonempty :=
    ⟨vertexPathLen ℓ p₀, p₀, rfl⟩
  have hne2 : { r : ℝ | ∃ q : Γ.Walk w v, r = vertexPathLen ℓ q }.Nonempty :=
    ⟨vertexPathLen ℓ q₀, q₀, rfl⟩
  obtain ⟨r₁, ⟨p, rfl⟩, hr₁⟩ := exists_lt_of_csInf_lt hne1
    (show vertexDist Γ ℓ u w < vertexDist Γ ℓ u w + ε / 2 by linarith)
  obtain ⟨r₂, ⟨q, rfl⟩, hr₂⟩ := exists_lt_of_csInf_lt hne2
    (show vertexDist Γ ℓ w v < vertexDist Γ ℓ w v + ε / 2 by linarith)
  have happ := vertexDist_le_walkLen Γ hℓ (p.append q)
  rw [vertexPathLen_append] at happ
  linarith

theorem isEdgeVertexLip_iff_dist {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (g : Fin n → ℝ) :
    IsEdgeVertexLip Γ ℓ g ↔
      ∀ u v : Fin n, Γ.Reachable u v → |g u - g v| ≤ vertexDist Γ ℓ u v := by
  constructor
  · intro hLip u v huv
    obtain ⟨p₀⟩ := huv
    have hne : { r : ℝ | ∃ p : Γ.Walk u v, r = vertexPathLen ℓ p }.Nonempty :=
      ⟨vertexPathLen ℓ p₀, p₀, rfl⟩
    apply le_csInf hne
    rintro r ⟨p, rfl⟩
    exact abs_sub_le_vertexPathLen hLip p
  · intro hdist u v huv
    exact (hdist u v huv.reachable).trans (vertexDist_le_adj Γ hℓ huv)

/-- Shortest-path distance from vertex `u` to a subset `Z : Finset (Fin n)`. -/
noncomputable def vertexDistSet {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (u : Fin n) (Z : Finset (Fin n)) : ℝ :=
  if hZ : Z.Nonempty then Z.inf' hZ (fun z => vertexDist Γ ℓ u z) else 0

theorem vertexDistSet_nonneg {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) (u : Fin n) (Z : Finset (Fin n)) :
    0 ≤ vertexDistSet Γ ℓ u Z := by
  unfold vertexDistSet
  split_ifs with hZ
  · exact Finset.le_inf' hZ _ (fun z _ => vertexDist_nonneg Γ hℓ u z)
  · exact le_rfl

theorem vertexDistSet_le {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (u : Fin n) {Z : Finset (Fin n)} {z : Fin n} (hz : z ∈ Z) :
    vertexDistSet Γ ℓ u Z ≤ vertexDist Γ ℓ u z := by
  have hZ : Z.Nonempty := ⟨z, hz⟩
  unfold vertexDistSet
  rw [dif_pos hZ]
  exact Finset.inf'_le (fun w => vertexDist Γ ℓ u w) hz

theorem vertexDistSet_eq_zero_of_mem {n : ℕ} (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {Z : Finset (Fin n)} {z : Fin n} (hz : z ∈ Z) :
    vertexDistSet Γ ℓ z Z = 0 := by
  apply le_antisymm
  · exact (vertexDistSet_le Γ ℓ z hz).trans_eq (vertexDist_self Γ hℓ z)
  · exact vertexDistSet_nonneg Γ hℓ z Z

theorem vertexDistSet_isEdgeVertexLip {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (Z : Finset (Fin n)) :
    IsEdgeVertexLip Γ ℓ (fun u => vertexDistSet Γ ℓ u Z) := by
  intro u v huv
  by_cases hZ : Z.Nonempty
  · have hone : ∀ a b : Fin n, Γ.Adj a b →
        vertexDistSet Γ ℓ a Z - vertexDistSet Γ ℓ b Z ≤ (ℓ a + ℓ b) / 2 := by
      intro a b hab
      have hle : vertexDistSet Γ ℓ a Z - (ℓ a + ℓ b) / 2 ≤ vertexDistSet Γ ℓ b Z := by
        unfold vertexDistSet
        rw [dif_pos hZ, dif_pos hZ]
        apply Finset.le_inf' hZ
        intro z hz
        have h1 : Z.inf' hZ (fun w => vertexDist Γ ℓ a w) ≤ vertexDist Γ ℓ a z :=
          Finset.inf'_le (fun w => vertexDist Γ ℓ a w) hz
        have h2 : vertexDist Γ ℓ a z ≤ vertexDist Γ ℓ a b + vertexDist Γ ℓ b z :=
          vertexDist_triangle Γ hℓ (hconn a b) (hconn b z)
        have h3 : vertexDist Γ ℓ a b ≤ (ℓ a + ℓ b) / 2 := vertexDist_le_adj Γ hℓ hab
        linarith
      linarith
    have h1 := hone u v huv
    have h2 := hone v u huv.symm
    rw [abs_le]
    constructor <;> linarith
  · unfold vertexDistSet
    simp only [dif_neg hZ, sub_self, abs_zero]
    linarith [hℓ u, hℓ v]

/-- `π`-average vertex-weighted shortest-path distance. -/
noncomputable def avgVertexDist {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    (ℓ : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, π u * π v * vertexDist Γ ℓ u v

/-- `π`-average 1D spread `∑_{u, v} π(u) π(v) |g(u) - g(v)|`. -/
def lineSpread {n : ℕ} (π : ProbMeasure n) (g : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, π u * π v * |g u - g v|

theorem avgVertexDist_nonneg {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : ProbMeasure n)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) :
    0 ≤ avgVertexDist Γ π ℓ :=
  Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
    mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) (le_of_lt (π.pos v)))
      (vertexDist_nonneg Γ hℓ u v)))

theorem lineSpread_nonneg {n : ℕ} (π : ProbMeasure n) (g : Fin n → ℝ) :
    0 ≤ lineSpread π g :=
  Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
    mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) (le_of_lt (π.pos v))) (abs_nonneg _)))

/-! ## Section 2: Exact Line-Spread vs. Median-Set Distance Equivalence (Constant 4) -/

/-- For any set `Z` of measure at least `1 / 2` in a connected graph `Γ`,
the distance function `g_Z(u) = d_ℓ(u, Z)` is edge-Lipschitz and satisfies
`∑_u π(u) d_ℓ(u, Z) ≤ lineSpread π g_Z`. -/
theorem lineSpread_ge_medianDist {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) (π : ProbMeasure n) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {Z : Finset (Fin n)} (hZ : (1 / 2 : ℝ) ≤ π.measure Z) :
    let gZ : Fin n → ℝ := fun u => vertexDistSet Γ ℓ u Z
    IsEdgeVertexLip Γ ℓ gZ ∧
      ∑ u : Fin n, π u * vertexDistSet Γ ℓ u Z ≤ lineSpread π gZ := by
  intro gZ
  refine ⟨vertexDistSet_isEdgeVertexLip hconn hℓ Z, ?_⟩
  have hzero : ∀ z ∈ Z, gZ z = 0 := fun z hz => vertexDistSet_eq_zero_of_mem Γ hℓ hz
  have hnn : ∀ u : Fin n, 0 ≤ gZ u := fun u => vertexDistSet_nonneg Γ hℓ u Z
  have hsum_compl : ∑ u ∈ Zᶜ, π u * gZ u = ∑ u : Fin n, π u * gZ u := by
    have hsplit : ∑ u : Fin n, π u * gZ u =
        (∑ u ∈ Z, π u * gZ u) + (∑ u ∈ Zᶜ, π u * gZ u) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hZ0 : ∑ u ∈ Z, π u * gZ u = 0 :=
      Finset.sum_eq_zero (fun z hz => by rw [hzero z hz, mul_zero])
    linarith
  have hsplit_u : lineSpread π gZ =
      (∑ u ∈ Z, ∑ v : Fin n, π u * π v * |gZ u - gZ v|) +
      (∑ u ∈ Zᶜ, ∑ v : Fin n, π u * π v * |gZ u - gZ v|) := by
    unfold lineSpread
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hpart1 : π.measure Z * (∑ v : Fin n, π v * gZ v) ≤
      ∑ u ∈ Z, ∑ v : Fin n, π u * π v * |gZ u - gZ v| := by
    have hsub : ∑ u ∈ Z, ∑ v ∈ Zᶜ, π u * π v * |gZ u - gZ v| ≤
        ∑ u ∈ Z, ∑ v : Fin n, π u * π v * |gZ u - gZ v| :=
      Finset.sum_le_sum (fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
          mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) (le_of_lt (π.pos v))) (abs_nonneg _)))
    have heq : ∑ u ∈ Z, ∑ v ∈ Zᶜ, π u * π v * |gZ u - gZ v| =
        π.measure Z * (∑ v ∈ Zᶜ, π v * gZ v) := by
      unfold ProbMeasure.measure
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [hzero u hu, zero_sub, abs_neg, abs_of_nonneg (hnn v)]
      ring
    rw [heq, hsum_compl] at hsub
    exact hsub
  have hpart2 : π.measure Z * (∑ u : Fin n, π u * gZ u) ≤
      ∑ u ∈ Zᶜ, ∑ v : Fin n, π u * π v * |gZ u - gZ v| := by
    have hsub : ∑ u ∈ Zᶜ, ∑ v ∈ Z, π u * π v * |gZ u - gZ v| ≤
        ∑ u ∈ Zᶜ, ∑ v : Fin n, π u * π v * |gZ u - gZ v| :=
      Finset.sum_le_sum (fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
          mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) (le_of_lt (π.pos v))) (abs_nonneg _)))
    have heq : ∑ u ∈ Zᶜ, ∑ v ∈ Z, π u * π v * |gZ u - gZ v| =
        π.measure Z * (∑ u ∈ Zᶜ, π u * gZ u) := by
      rw [Finset.sum_comm]
      unfold ProbMeasure.measure
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [hzero v hv, sub_zero, abs_of_nonneg (hnn u)]
      ring
    rw [heq, hsum_compl] at hsub
    exact hsub
  have hS_nn : 0 ≤ ∑ u : Fin n, π u * gZ u :=
    Finset.sum_nonneg (fun u _ => mul_nonneg (le_of_lt (π.pos u)) (hnn u))
  have hmul : 1 * (∑ u : Fin n, π u * gZ u) ≤ (2 * π.measure Z) * (∑ u : Fin n, π u * gZ u) :=
    mul_le_mul_of_nonneg_right (by linarith) hS_nn
  linarith

/-- Helper: existence of a `π`-median `m` for any function `g : Fin n → ℝ`,
with both `{v | g v ≤ m}` and `{v | m ≤ g v}` having `π`-measure at least `1 / 2`. -/
private theorem exists_pi_median {n : ℕ} (π : ProbMeasure n) (g : Fin n → ℝ) :
    ∃ m : ℝ,
      (1 / 2 : ℝ) ≤ π.measure (Finset.univ.filter (fun v => g v ≤ m)) ∧
      (1 / 2 : ℝ) ≤ π.measure (Finset.univ.filter (fun v => m ≤ g v)) := by
  classical
  let vals : Finset ℝ := Finset.univ.image g
  have hvals_ne : vals.Nonempty := (Finset.univ_nonempty_iff.mpr π.nonempty).image g
  let Smed : Finset ℝ :=
    vals.filter (fun t => (1 / 2 : ℝ) ≤ π.measure (Finset.univ.filter (fun v => g v ≤ t)))
  have hSmed_ne : Smed.Nonempty := by
    let vmax := vals.max' hvals_ne
    refine ⟨vmax, Finset.mem_filter.mpr ⟨Finset.max'_mem vals hvals_ne, ?_⟩⟩
    have huniv : Finset.univ.filter (fun v : Fin n => g v ≤ vmax) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' vals (g v) (Finset.mem_image_of_mem g (Finset.mem_univ v))
    rw [huniv, π.measure_univ]
    norm_num
  let m : ℝ := Smed.min' hSmed_ne
  have hm_mem : m ∈ Smed := Finset.min'_mem Smed hSmed_ne
  have hm_le : (1 / 2 : ℝ) ≤ π.measure (Finset.univ.filter (fun v => g v ≤ m)) :=
    (Finset.mem_filter.mp hm_mem).2
  have hlt_half : π.measure (Finset.univ.filter (fun v => g v < m)) < 1 / 2 := by
    let L : Finset (Fin n) := Finset.univ.filter (fun v => g v < m)
    by_cases hL : L.Nonempty
    · let Lv : Finset ℝ := L.image g
      have hLv_ne : Lv.Nonempty := hL.image g
      let m' : ℝ := Lv.max' hLv_ne
      have hm'_mem : m' ∈ Lv := Finset.max'_mem Lv hLv_ne
      obtain ⟨v₀, hv₀L, hv₀eq⟩ := Finset.mem_image.mp hm'_mem
      have hm'_lt : m' < m := by
        rw [← hv₀eq]
        exact (Finset.mem_filter.mp hv₀L).2
      have hm'_vals : m' ∈ vals := by
        rw [← hv₀eq]
        exact Finset.mem_image_of_mem g (Finset.mem_univ v₀)
      have hm'_not : m' ∉ Smed := fun h => not_lt.mpr (Finset.min'_le Smed m' h) hm'_lt
      have hsub : L = Finset.univ.filter (fun v => g v ≤ m') := by
        ext v
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv
          exact Finset.le_max' Lv (g v)
            (Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))
        · intro hv
          exact lt_of_le_of_lt hv hm'_lt
      rw [show Finset.univ.filter (fun v => g v < m) = L from rfl, hsub]
      by_contra hge
      push Not at hge
      exact hm'_not (Finset.mem_filter.mpr ⟨hm'_vals, hge⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      have : Finset.univ.filter (fun v => g v < m) = ∅ := hL
      rw [this]
      unfold ProbMeasure.measure
      norm_num
  have hcompl : (Finset.univ.filter (fun v : Fin n => g v < m))ᶜ =
      Finset.univ.filter (fun v : Fin n => m ≤ g v) := by
    ext v
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  have hm_ge : (1 / 2 : ℝ) ≤ π.measure (Finset.univ.filter (fun v => m ≤ g v)) := by
    rw [← hcompl]
    linarith [π.measure_add_compl (Finset.univ.filter (fun v : Fin n => g v < m))]
  exact ⟨m, hm_le, hm_ge⟩

/-- For every edge-Lipschitz function `g` on a connected graph `Γ`, there exists a
subset `Z` of `π`-measure at least `1 / 2` such that
`lineSpread π g ≤ 4 * ∑_u π(u) d_ℓ(u, Z)`. -/
theorem lineSpread_le_four_medianDist {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) (π : ProbMeasure n) {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {g : Fin n → ℝ} (hLip : IsEdgeVertexLip Γ ℓ g) :
    ∃ Z : Finset (Fin n),
      (1 / 2 : ℝ) ≤ π.measure Z ∧
      lineSpread π g ≤ 4 * ∑ u : Fin n, π u * vertexDistSet Γ ℓ u Z := by
  classical
  obtain ⟨m, hm_le, hm_ge⟩ := exists_pi_median π g
  let Zm : Finset (Fin n) := Finset.univ.filter (fun v => g v ≤ m)
  let Zp : Finset (Fin n) := Finset.univ.filter (fun v => m ≤ g v)
  have hZm_ne : Zm.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : π.measure Zm = 0 := by rw [h]; simp [ProbMeasure.measure]
    linarith
  have hZp_ne : Zp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : π.measure Zp = 0 := by rw [h]; simp [ProbMeasure.measure]
    linarith
  have hdist := (isEdgeVertexLip_iff_dist Γ hℓ g).mp hLip
  -- Bound `lineSpread π g ≤ 2 * ∑_u π(u) |g(u) - m|`.
  have hspread_le : lineSpread π g ≤ 2 * ∑ u : Fin n, π u * |g u - m| := by
    have h1 : lineSpread π g ≤
        ∑ u : Fin n, ∑ v : Fin n, π u * π v * (|g u - m| + |g v - m|) := by
      unfold lineSpread
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt (π.pos u)) (le_of_lt (π.pos v)))
      have htri := abs_sub_le (g u) m (g v)
      rw [abs_sub_comm m (g v)] at htri
      exact htri
    have h2 : ∑ u : Fin n, ∑ v : Fin n, π u * π v * (|g u - m| + |g v - m|) =
        2 * ∑ u : Fin n, π u * |g u - m| := by
      have hsplit : ∀ u v : Fin n,
          π u * π v * (|g u - m| + |g v - m|) =
            (π u * |g u - m|) * π v + π u * (π v * |g v - m|) := fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hA : ∑ u : Fin n, ∑ v : Fin n, (π u * |g u - m|) * π v =
          ∑ u : Fin n, π u * |g u - m| := by
        apply Finset.sum_congr rfl; intro u _
        rw [← Finset.mul_sum, π.sum_eq_one, mul_one]
      have hB : ∑ u : Fin n, ∑ v : Fin n, π u * (π v * |g v - m|) =
          ∑ v : Fin n, π v * |g v - m| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
      rw [hA, hB]; ring
    linarith
  -- Pointwise: `|g u - m| ≤ vertexDistSet Γ ℓ u Zm + vertexDistSet Γ ℓ u Zp`.
  have hpt : ∀ u : Fin n,
      |g u - m| ≤ vertexDistSet Γ ℓ u Zm + vertexDistSet Γ ℓ u Zp := by
    intro u
    rcases le_total m (g u) with hge | hle
    · have hbound : |g u - m| ≤ vertexDistSet Γ ℓ u Zm := by
        unfold vertexDistSet
        rw [dif_pos hZm_ne]
        apply Finset.le_inf' hZm_ne
        intro z hz
        have hgz : g z ≤ m := (Finset.mem_filter.mp hz).2
        have h1 : |g u - m| ≤ |g u - g z| := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        exact h1.trans (hdist u z (hconn u z))
      linarith [vertexDistSet_nonneg Γ hℓ u Zp]
    · have hbound : |g u - m| ≤ vertexDistSet Γ ℓ u Zp := by
        unfold vertexDistSet
        rw [dif_pos hZp_ne]
        apply Finset.le_inf' hZp_ne
        intro z hz
        have hgz : m ≤ g z := (Finset.mem_filter.mp hz).2
        have h1 : |g u - m| ≤ |g u - g z| := by
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        exact h1.trans (hdist u z (hconn u z))
      linarith [vertexDistSet_nonneg Γ hℓ u Zm]
  have hsum_le : ∑ u : Fin n, π u * |g u - m| ≤
      (∑ u : Fin n, π u * vertexDistSet Γ ℓ u Zm) +
      (∑ u : Fin n, π u * vertexDistSet Γ ℓ u Zp) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro u _
    have hmul := mul_le_mul_of_nonneg_left (hpt u) (le_of_lt (π.pos u))
    linarith
  rcases le_total (∑ u : Fin n, π u * vertexDistSet Γ ℓ u Zm)
      (∑ u : Fin n, π u * vertexDistSet Γ ℓ u Zp) with hle | hge
  · exact ⟨Zp, hm_ge, by linarith⟩
  · exact ⟨Zm, hm_le, by linarith⟩

/-! ## Section 3: Theorem A.1 — Hereditary Line-Embedding Transfer to `γ_{5/3}` -/

/-- Variance identity for a centred 1D function:
`(lineSpread μ g)² ≤ 2 * ∑_i μ(i) (g(i) - ḡ)²`. -/
private theorem lineSpread_sq_le_two_variance {k : ℕ} (μ : ProbMeasure k) (g : Fin k → ℝ) :
    let gBar := ∑ i : Fin k, μ i * g i
    (lineSpread μ g) ^ 2 ≤ 2 * ∑ i : Fin k, μ i * (g i - gBar) ^ 2 := by
  intro gBar
  let g0 : Fin k → ℝ := fun i => g i - gBar
  have hg0_cent : ∑ i : Fin k, μ i * g0 i = 0 := by
    have h1 : ∑ i : Fin k, μ i * (g i - gBar) =
        (∑ i : Fin k, μ i * g i) - (∑ i : Fin k, μ i) * gBar := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    dsimp only [g0]
    rw [h1, μ.sum_eq_one, one_mul, sub_self]
  have hdiff : ∀ i j : Fin k, g i - g j = g0 i - g0 j := fun i j => by dsimp only [g0]; ring
  have hcs : (lineSpread μ g) ^ 2 ≤
      (∑ p : Fin k × Fin k, μ p.1 * μ p.2) *
      (∑ p : Fin k × Fin k, μ p.1 * μ p.2 * (g0 p.1 - g0 p.2) ^ 2) := by
    have hrew : lineSpread μ g =
        ∑ p : Fin k × Fin k,
          Real.sqrt (μ p.1 * μ p.2) * (Real.sqrt (μ p.1 * μ p.2) * |g0 p.1 - g0 p.2|) := by
      unfold lineSpread
      rw [← Fintype.sum_prod_type']
      apply Finset.sum_congr rfl
      intro p _
      rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (le_of_lt (μ.pos p.1)) (le_of_lt (μ.pos p.2))),
        hdiff p.1 p.2]
    rw [hrew]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
      (fun p => Real.sqrt (μ p.1 * μ p.2))
      (fun p => Real.sqrt (μ p.1 * μ p.2) * |g0 p.1 - g0 p.2|)
    have hL : ∑ p : Fin k × Fin k, Real.sqrt (μ p.1 * μ p.2) ^ 2 =
        ∑ p : Fin k × Fin k, μ p.1 * μ p.2 :=
      Finset.sum_congr rfl (fun p _ =>
        Real.sq_sqrt (mul_nonneg (le_of_lt (μ.pos p.1)) (le_of_lt (μ.pos p.2))))
    have hR : ∑ p : Fin k × Fin k, (Real.sqrt (μ p.1 * μ p.2) * |g0 p.1 - g0 p.2|) ^ 2 =
        ∑ p : Fin k × Fin k, μ p.1 * μ p.2 * (g0 p.1 - g0 p.2) ^ 2 :=
      Finset.sum_congr rfl (fun p _ => by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt (μ.pos p.1)) (le_of_lt (μ.pos p.2))),
          sq_abs])
    rwa [hL, hR] at h
  have hmass : ∑ p : Fin k × Fin k, μ p.1 * μ p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ u : Fin k, ∑ v : Fin k, μ u * μ v = μ u := fun u => by
      rw [← Finset.mul_sum, μ.sum_eq_one, mul_one]
    simp_rw [h1]
    exact μ.sum_eq_one
  have hpair : ∑ p : Fin k × Fin k, μ p.1 * μ p.2 * (g0 p.1 - g0 p.2) ^ 2 =
      2 * ∑ i : Fin k, μ i * (g0 i) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hexp : ∀ u v : Fin k,
        μ u * μ v * (g0 u - g0 v) ^ 2 =
          (μ u * (g0 u) ^ 2) * μ v + μ u * (μ v * (g0 v) ^ 2) -
            2 * ((μ u * g0 u) * (μ v * g0 v)) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ u : Fin k, ∑ v : Fin k, (μ u * (g0 u) ^ 2) * μ v =
        ∑ u : Fin k, μ u * (g0 u) ^ 2 := by
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.mul_sum, μ.sum_eq_one, mul_one]
    have hB : ∑ u : Fin k, ∑ v : Fin k, μ u * (μ v * (g0 v) ^ 2) =
        ∑ v : Fin k, μ v * (g0 v) ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
    have hC : ∑ u : Fin k, ∑ v : Fin k, 2 * ((μ u * g0 u) * (μ v * g0 v)) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      rw [← Finset.mul_sum, ← Finset.mul_sum, hg0_cent, mul_zero, mul_zero]
    rw [hA, hB, hC]; ring
  rw [hmass, one_mul, hpair] at hcs
  exact hcs

/-- On any disconnected graph (or `k = 1`), `γ_∞(bidirectedDigraph Γ, μ, c) ≤ 0`. -/
private theorem gammaInfty_le_zero_of_not_connected {k : ℕ}
    (Γ : SimpleGraph (Fin k)) (μ : ProbMeasure k)
    (c : Capacities (bidirectedDigraph Γ)) (hdisc : ¬ Γ.Connected) :
    gammaInfty (bidirectedDigraph Γ) μ c ≤ 0 := by
  classical
  haveI : Nonempty (Fin k) := μ.nonempty
  have hnot_pre : ¬ Γ.Preconnected := fun hpre => hdisc ⟨hpre⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u, v, huv⟩ := hnot_pre
  let S : Finset (Fin k) := Finset.univ.filter (fun w => Γ.Reachable u w)
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
  have hvSc : v ∈ Sᶜ := by
    rw [Finset.mem_compl]
    intro hvS
    exact huv (Finset.mem_filter.mp hvS).2
  have hp : 0 < μ.measure S := μ.measure_pos_of_nonempty ⟨u, huS⟩
  have hq : 0 < μ.measure Sᶜ := μ.measure_pos_of_nonempty ⟨v, hvSc⟩
  let f : Fin k → Fin k → ℝ := cutIndicator μ S
  have hf_unit : IsUnitEmbedding μ f := by
    refine ⟨isCentred_embed1D μ _ (cutIndicator1D_centred μ S hp hq), ?_⟩
    dsimp only [f, cutIndicator]
    rw [normSq_embed1D]
    exact cutIndicator1D_normSq μ S hp hq
  have hcost0 : embedCost (bidirectedDigraph Γ) c f ≤ 0 := by
    apply embedCost_le
    intro x _
    have hzero : ∀ e, sqDist f ((bidirectedDigraph Γ).tail e) ((bidirectedDigraph Γ).head e) = 0 := by
      intro e
      have hadj := (isBidirectedOf_bidirectedDigraph Γ).adj_of_arc e
      have hiff : (bidirectedDigraph Γ).tail e ∈ S ↔ (bidirectedDigraph Γ).head e ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
      have hfeq : f ((bidirectedDigraph Γ).tail e) = f ((bidirectedDigraph Γ).head e) := by
        funext j
        simp only [f, cutIndicator, embed1D, cutIndicator1D, hiff]
      unfold sqDist
      simp [hfeq]
    simp [hzero]
  exact (gammaInfty_le_of_unit (bidirectedDigraph Γ) μ c hf_unit).trans hcost0

/-- On any graph `Γ` with vertex costs `w`, an edge-Lipschitz function `g` with
variance `V > 0` and `∑ w_i ℓ_i² ≤ 1` certifies `γ_∞(bidirectedDigraph Γ, μ, w) ≤ 1 / V`. -/
theorem gammaInfty_le_inv_variance_of_edgeVertexLip {k : ℕ}
    (Γ : SimpleGraph (Fin k)) (μ : ProbMeasure k)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i)
    {ℓ g : Fin k → ℝ}
    (hbudget : ∑ i : Fin k, w i * (ℓ i) ^ 2 ≤ 1)
    (hLip : IsEdgeVertexLip Γ ℓ g)
    {V : ℝ} (hV_pos : 0 < V)
    (hV_eq : V = ∑ i : Fin k, μ i * (g i - ∑ j : Fin k, μ j * g j) ^ 2) :
    gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤ 1 / V := by
  let gBar : ℝ := ∑ j : Fin k, μ j * g j
  let h : Fin k → ℝ := fun i => (g i - gBar) / Real.sqrt V
  let f : Fin k → Fin k → ℝ := embed1D h
  have hsV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  have hf_unit : IsUnitEmbedding μ f := by
    refine ⟨isCentred_embed1D μ h ?_, ?_⟩
    · have h1 : ∑ i : Fin k, μ i * h i =
          ((∑ i : Fin k, μ i * g i) - (∑ i : Fin k, μ i) * gBar) / Real.sqrt V := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => by dsimp only [h]; ring)
      rw [h1, μ.sum_eq_one, one_mul, sub_self, zero_div]
    · rw [normSq_embed1D]
      have h1 : ∑ i : Fin k, μ i * (h i) ^ 2 =
          (∑ i : Fin k, μ i * (g i - gBar) ^ 2) / V := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [h]
        rw [div_pow, Real.sq_sqrt (le_of_lt hV_pos)]
        ring
      rw [h1, ← hV_eq, div_self (ne_of_gt hV_pos)]
  let y : Fin k → ℝ := fun i => (ℓ i) ^ 2 / (2 * V)
  have hy_feas : IsFeasibleDualPair Γ f y := by
    refine ⟨fun i => div_nonneg (sq_nonneg (ℓ i)) (by positivity), ?_⟩
    intro u v huv
    rw [sqDist_embed1D μ.pos_n]
    have hdiff : h u - h v = (g u - g v) / Real.sqrt V := by dsimp only [h]; ring
    rw [hdiff, div_pow, Real.sq_sqrt (le_of_lt hV_pos)]
    have hsq_le : (g u - g v) ^ 2 ≤ ((ℓ u + ℓ v) / 2) ^ 2 := by
      rw [← sq_abs (g u - g v)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hLip u v huv) 2
    have ham : ((ℓ u + ℓ v) / 2) ^ 2 ≤ ((ℓ u) ^ 2 + (ℓ v) ^ 2) / 2 := by
      nlinarith [sq_nonneg (ℓ u - ℓ v)]
    have hdiv := div_le_div_of_nonneg_right (hsq_le.trans ham) (le_of_lt hV_pos)
    have hrhs : ((ℓ u) ^ 2 + (ℓ v) ^ 2) / 2 / V = y u + y v := by
      dsimp only [y]; ring
    linarith
  have hcost := embedCost_le_two_dualPair (isBidirectedOf_bidirectedDigraph Γ).adj_of_arc hw hy_feas
  have hobj : 2 * ∑ i : Fin k, w i * y i = (∑ i : Fin k, w i * (ℓ i) ^ 2) / V := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [y]
    ring
  rw [hobj] at hcost
  have hle : (∑ i : Fin k, w i * (ℓ i) ^ 2) / V ≤ 1 / V :=
    div_le_div_of_nonneg_right hbudget (le_of_lt hV_pos)
  exact (gammaInfty_le_of_unit (bidirectedDigraph Γ) μ _ hf_unit).trans (hcost.trans hle)

/-- **Theorem A.1 (Hereditary Average-Distortion Line-Embedding Transfer)**:
if every connected induced subgraph `Γ.comap ι` with measure `μ ≤ 2π` and reweighted
vertex costs `c'(i) = cV(ι i) μ(i) / π(ι i)` admits a unit-budget vertex metric `ℓ`
with average distance `≥ Δ₀` and an edge-Lipschitz line embedding `g` of average
distortion at most `D`, then `γ_{5/3}(G, π, cV) ≤ 4 D² / Δ₀²`. -/
theorem gamma_balanced_le_of_lineAvgDistortion {n m : ℕ}
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) (hpi : ∀ v : Fin n, π v ≤ 1 / 2)
    {cV : Fin n → ℝ} (hcV : ∀ v, 0 < cV v)
    {Δ₀ D : ℝ} (hΔ₀ : 0 < Δ₀) (hD : 0 < D)
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      (Γ.comap ι).Connected →
      let c' : Fin k → ℝ := fun i => cV (ι i) * μ i / π (ι i)
      ∃ (ℓ g : Fin k → ℝ),
        (∀ i : Fin k, 0 ≤ ℓ i) ∧
        ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧
        Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ ∧
        IsEdgeVertexLip (Γ.comap ι) ℓ g ∧
        avgVertexDist (Γ.comap ι) μ ℓ / D ≤ lineSpread μ g) :
    gammaKappa G π (vertexCostCapacities G cV hcV) (5 / 3) ≤ 4 * D ^ 2 / Δ₀ ^ 2 := by
  have hlam_nn : 0 ≤ 2 * D ^ 2 / Δ₀ ^ 2 := by positivity
  have htransfer := gamma_balanced_le_two_of_hereditary_gammaInfty hbi π hpi hcV hlam_nn
    (fun k ι μ hμ => by
      let c' : Fin k → ℝ := fun i => cV (ι i) * μ i / π (ι i)
      have hc' : ∀ i : Fin k, 0 < c' i := fun i =>
        div_pos (mul_pos (hcV (ι i)) (μ.pos i)) (π.pos (ι i))
      by_cases hconn : (Γ.comap ι).Connected
      · obtain ⟨ℓ, g, _, hbud, havg, hLip, hdist⟩ := hhered k ι μ hμ hconn
        let V : ℝ := ∑ i : Fin k, μ i * (g i - ∑ j : Fin k, μ j * g j) ^ 2
        have hspr_lo : Δ₀ / D ≤ lineSpread μ g :=
          (div_le_div_of_nonneg_right havg (le_of_lt hD)).trans hdist
        have hvar_ge : (Δ₀ / D) ^ 2 ≤ 2 * V := by
          have h1 : (Δ₀ / D) ^ 2 ≤ (lineSpread μ g) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hspr_lo 2
          exact h1.trans (lineSpread_sq_le_two_variance μ g)
        have hV_pos : 0 < V := by
          have hpos : 0 < (Δ₀ / D) ^ 2 := sq_pos_of_pos (div_pos hΔ₀ hD)
          linarith
        have hgam := gammaInfty_le_inv_variance_of_edgeVertexLip (Γ.comap ι) μ hc' hbud hLip
          hV_pos rfl
        have hinv_le : 1 / V ≤ 2 * D ^ 2 / Δ₀ ^ 2 := by
          rw [div_le_div_iff₀ hV_pos (sq_pos_of_pos hΔ₀)]
          rw [div_pow] at hvar_ge
          have hmul := (div_le_iff₀ (sq_pos_of_pos hD)).mp hvar_ge
          linarith
        exact hgam.trans hinv_le
      · exact (gammaInfty_le_zero_of_not_connected (Γ.comap ι) μ _ hconn).trans hlam_nn)
  exact htransfer.trans_eq (by ring)

/-- Variance lower bound for a nonnegative function vanishing on a set `Z` of
measure at least `1 / 2`: `(∑_i μ(i) g(i))² ≤ ∑_i μ(i) (g(i) - ḡ)²`. -/
private theorem variance_ge_mean_sq_of_zero_on_half {k : ℕ} (μ : ProbMeasure k)
    {Z : Finset (Fin k)} (hZ : (1 / 2 : ℝ) ≤ μ.measure Z)
    {g : Fin k → ℝ} (hzero : ∀ z ∈ Z, g z = 0) :
    let gBar := ∑ i : Fin k, μ i * g i
    gBar ^ 2 ≤ ∑ i : Fin k, μ i * (g i - gBar) ^ 2 := by
  intro gBar
  have hvar_id : ∑ i : Fin k, μ i * (g i - gBar) ^ 2 =
      (∑ i : Fin k, μ i * (g i) ^ 2) - gBar ^ 2 := by
    have hexp : ∀ i : Fin k, μ i * (g i - gBar) ^ 2 =
        μ i * (g i) ^ 2 - 2 * gBar * (μ i * g i) + gBar ^ 2 * μ i := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [μ.sum_eq_one]
    change (∑ i : Fin k, μ i * (g i) ^ 2) - 2 * gBar * gBar + gBar ^ 2 * 1 = _
    ring
  rw [hvar_id]
  have hsum_compl : gBar = ∑ i ∈ Zᶜ, μ i * g i := by
    dsimp only [gBar]
    have hsplit : ∑ i : Fin k, μ i * g i =
        (∑ i ∈ Z, μ i * g i) + (∑ i ∈ Zᶜ, μ i * g i) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hZ0 : ∑ i ∈ Z, μ i * g i = 0 :=
      Finset.sum_eq_zero (fun z hz => by rw [hzero z hz, mul_zero])
    linarith
  have hcs : gBar ^ 2 ≤ μ.measure Zᶜ * ∑ i ∈ Zᶜ, μ i * (g i) ^ 2 := by
    have hrew : gBar = ∑ i ∈ Zᶜ, Real.sqrt (μ i) * (Real.sqrt (μ i) * g i) := by
      rw [hsum_compl]
      apply Finset.sum_congr rfl; intro i _
      rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (μ.pos i))]
    rw [hrew]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Zᶜ
      (fun i => Real.sqrt (μ i)) (fun i => Real.sqrt (μ i) * g i)
    have hL : ∑ i ∈ Zᶜ, Real.sqrt (μ i) ^ 2 = μ.measure Zᶜ := by
      unfold ProbMeasure.measure
      exact Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (le_of_lt (μ.pos i)))
    have hR : ∑ i ∈ Zᶜ, (Real.sqrt (μ i) * g i) ^ 2 = ∑ i ∈ Zᶜ, μ i * (g i) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [mul_pow, Real.sq_sqrt (le_of_lt (μ.pos i))])
    rwa [hL, hR] at h
  have hsub_sq : ∑ i ∈ Zᶜ, μ i * (g i) ^ 2 ≤ ∑ i : Fin k, μ i * (g i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => mul_nonneg (le_of_lt (μ.pos i)) (sq_nonneg _))
  have hq_le : μ.measure Zᶜ ≤ 1 / 2 := by linarith [μ.measure_add_compl Z]
  have hsum_nn : 0 ≤ ∑ i : Fin k, μ i * (g i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (μ.pos i)) (sq_nonneg _))
  have h1 : gBar ^ 2 ≤ (1 / 2 : ℝ) * ∑ i : Fin k, μ i * (g i) ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left hsub_sq (μ.measure_nonneg Zᶜ)
    have hm2 := mul_le_mul_of_nonneg_right hq_le hsum_nn
    linarith
  linarith

/-- **Companion Theorem A.1 (`Z`-distance form)**:
if every connected induced subgraph `Γ.comap ι` with measure `μ ≤ 2π` and reweighted
vertex costs `c'(i) = cV(ι i) μ(i) / π(ι i)` admits a unit-budget vertex metric `ℓ`
and a subset `Z` of measure at least `1 / 2` with `∑_i μ(i) d_ℓ(i, Z) ≥ δ₀`, then
`γ_{5/3}(G, π, cV) ≤ 2 / δ₀²`. -/
theorem gamma_balanced_le_of_medianDist {n m : ℕ}
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) (hpi : ∀ v : Fin n, π v ≤ 1 / 2)
    {cV : Fin n → ℝ} (hcV : ∀ v, 0 < cV v)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      (Γ.comap ι).Connected →
      let c' : Fin k → ℝ := fun i => cV (ι i) * μ i / π (ι i)
      ∃ (ℓ : Fin k → ℝ) (Z : Finset (Fin k)),
        (∀ i : Fin k, 0 ≤ ℓ i) ∧
        ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧
        (1 / 2 : ℝ) ≤ μ.measure Z ∧
        δ₀ ≤ ∑ i : Fin k, μ i * vertexDistSet (Γ.comap ι) ℓ i Z) :
    gammaKappa G π (vertexCostCapacities G cV hcV) (5 / 3) ≤ 2 / δ₀ ^ 2 := by
  have hlam_nn : 0 ≤ 1 / δ₀ ^ 2 := by positivity
  have htransfer := gamma_balanced_le_two_of_hereditary_gammaInfty hbi π hpi hcV hlam_nn
    (fun k ι μ hμ => by
      let c' : Fin k → ℝ := fun i => cV (ι i) * μ i / π (ι i)
      have hc' : ∀ i : Fin k, 0 < c' i := fun i =>
        div_pos (mul_pos (hcV (ι i)) (μ.pos i)) (π.pos (ι i))
      by_cases hconn : (Γ.comap ι).Connected
      · obtain ⟨ℓ, Z, hℓ, hbud, hZ, hdist⟩ := hhered k ι μ hμ hconn
        let g : Fin k → ℝ := fun i => vertexDistSet (Γ.comap ι) ℓ i Z
        have hLip : IsEdgeVertexLip (Γ.comap ι) ℓ g :=
          vertexDistSet_isEdgeVertexLip hconn hℓ Z
        have hzero : ∀ z ∈ Z, g z = 0 := fun z hz =>
          vertexDistSet_eq_zero_of_mem (Γ.comap ι) hℓ hz
        let V : ℝ := ∑ i : Fin k, μ i * (g i - ∑ j : Fin k, μ j * g j) ^ 2
        have hvar_ge : δ₀ ^ 2 ≤ V := by
          have h1 : δ₀ ^ 2 ≤ (∑ i : Fin k, μ i * g i) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hδ₀) hdist 2
          exact h1.trans (variance_ge_mean_sq_of_zero_on_half μ hZ hzero)
        have hV_pos : 0 < V := lt_of_lt_of_le (sq_pos_of_pos hδ₀) hvar_ge
        have hgam := gammaInfty_le_inv_variance_of_edgeVertexLip (Γ.comap ι) μ hc' hbud hLip
          hV_pos rfl
        have hinv_le : 1 / V ≤ 1 / δ₀ ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hδ₀) hvar_ge
        exact hgam.trans hinv_le
      · exact (gammaInfty_le_zero_of_not_connected (Γ.comap ι) μ _ hconn).trans hlam_nn)
  exact htransfer.trans_eq (by ring)

/-! ## Section 4: Sharpened Per-Vertex Degree Lemma 13.2 -/

open Classical in
/-- Unit-capacity vertex cut cost equals the cardinality of the undirected
vertex boundary `{v ∈ Sᶜ : ∃ u ∈ S, Γ.Adj u v}`. -/
theorem cutCost_unitVertexCap_eq_card {n m : ℕ} {Γ : SimpleGraph (Fin n)}
    {G : Digraph n m} (hbi : IsBidirectedOf G Γ) (S : Finset (Fin n)) :
    cutCost G (vertexCostCapacities G (fun _ => 1) (fun _ => one_pos)) S =
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) := by
  let c := vertexCostCapacities G (fun _ => 1) (fun _ => one_pos)
  unfold cutCost
  have hterm : ∀ v ∈ Sᶜ, (vertexCutCap G c S v).toReal =
      if ∃ u ∈ S, Γ.Adj u v then (1 : ℝ) else 0 := by
    intro v _
    unfold vertexCutCap
    by_cases hex : ∃ u ∈ S, Γ.Adj u v
    · obtain ⟨u, huS, huv⟩ := hex
      obtain ⟨e, ht, hh⟩ := hbi.exists_arc u v huv
      have he : e ∈ G.arcsTo S v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, ht ▸ huS, hh⟩
      rw [Cap.sum_eq_none he rfl]
      rw [if_pos ⟨u, huS, huv⟩]
      simp [c, vertexCostCapacities, Cap.min, Cap.toReal]
    · have hemp : G.arcsTo S v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hmem := Finset.mem_filter.mp he
        exact hex ⟨G.tail e, hmem.2.1, hmem.2.2 ▸ hbi.adj_of_arc e⟩
      rw [hemp, Cap.sum_empty]
      have hmin : Cap.min (some (1 : ℝ)) (some 0) = some 0 := by
        simp [Cap.min]
      simp [c, vertexCostCapacities, hmin, Cap.toReal, if_neg hex]
  have hsum := Finset.sum_congr rfl hterm
  rw [hsum]
  have hfilt : ∑ v ∈ Sᶜ, (if ∃ u ∈ S, Γ.Adj u v then (1 : ℝ) else 0) =
      ∑ v : Fin n, if v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    symm
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt, Finset.sum_boole]

/-- Jensen's inequality for `exp` under `roundRadExpect`: `exp(E[Y]) ≤ E[exp(Y)]`. -/
private theorem exp_roundRadExpect_le {k : ℕ} (Y : (Fin k → Bool) → ℝ) :
    Real.exp (roundRadExpect k Y) ≤ roundRadExpect k (fun ξ => Real.exp (Y ξ)) := by
  set μ := roundRadExpect k Y
  have hpt : ∀ ξ : Fin k → Bool, 1 + (Y ξ - μ) ≤ Real.exp (Y ξ - μ) :=
    fun ξ => by linarith [Real.add_one_le_exp (Y ξ - μ)]
  have hexp := radExpect_mono hpt
  rw [roundRadExpect_add, radExpect_sub, roundRadExpect_const, roundRadExpect_const,
    sub_self, add_zero] at hexp
  have hdiv : roundRadExpect k (fun ξ => Real.exp (Y ξ - μ)) =
      roundRadExpect k (fun ξ => Real.exp (Y ξ)) / Real.exp μ := by
    have h1 : ∀ ξ, Real.exp (Y ξ - μ) = Real.exp (-μ) * Real.exp (Y ξ) := fun ξ => by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [h1]
    rw [roundRadExpect_mul_const, Real.exp_neg, inv_mul_eq_div]
  rw [hdiv, one_le_div (Real.exp_pos μ)] at hexp
  exact hexp

/-- Normalized Rademacher projection ratio `|⟨ξ, a⟩| / ‖a‖₂` (or `0` if `a = 0`). -/
private noncomputable def normRadRatio {k : ℕ} (a : Fin k → ℝ) (ξ : Fin k → Bool) : ℝ :=
  if vecNormSq a = 0 then 0 else |roundRadDot ξ a| / Real.sqrt (vecNormSq a)

private theorem normRadRatio_nonneg {k : ℕ} (a : Fin k → ℝ) (ξ : Fin k → Bool) :
    0 ≤ normRadRatio a ξ := by
  unfold normRadRatio
  split_ifs
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

private theorem abs_roundRadDot_eq_ratio_mul {k : ℕ} (a : Fin k → ℝ) (ξ : Fin k → Bool) :
    |roundRadDot ξ a| = normRadRatio a ξ * Real.sqrt (vecNormSq a) := by
  unfold normRadRatio
  split_ifs with h0
  · have ha0 : ∀ j : Fin k, a j = 0 := fun j =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0
        j (Finset.mem_univ j))
    simp [roundRadDot, ha0]
  · have hpos : 0 < vecNormSq a := lt_of_le_of_ne (vecNormSq_nonneg a) (Ne.symm h0)
    have hne : Real.sqrt (vecNormSq a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [div_mul_cancel₀ _ hne]

private theorem normRadRatio_neg {k : ℕ} (a : Fin k → ℝ) (ξ : Fin k → Bool) :
    normRadRatio (fun j => -a j) ξ = normRadRatio a ξ := by
  have hnorm : vecNormSq (fun j => -a j) = vecNormSq a := by
    unfold vecNormSq
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hdot : roundRadDot ξ (fun j => -a j) = -roundRadDot ξ a := by
    unfold roundRadDot
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  unfold normRadRatio
  rw [hnorm, hdot, abs_neg]

private theorem normRadRatio_mgf_le {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (a : Fin k → ℝ) :
    roundRadExpect k (fun ξ => Real.exp (lam * normRadRatio a ξ)) ≤
      2 * Real.exp (lam ^ 2 / 2) := by
  by_cases h0 : vecNormSq a = 0
  · have hconst : (fun ξ : Fin k → Bool => Real.exp (lam * normRadRatio a ξ)) = fun _ => 1 := by
      funext ξ; simp [normRadRatio, h0]
    rw [hconst, roundRadExpect_const]
    have hexp : (1 : ℝ) ≤ Real.exp (lam ^ 2 / 2) :=
      Real.one_le_exp (by positivity)
    linarith
  · have hpos : 0 < vecNormSq a := lt_of_le_of_ne (vecNormSq_nonneg a) (Ne.symm h0)
    let na : ℝ := Real.sqrt (vecNormSq a)
    have hna_pos : 0 < na := Real.sqrt_pos.mpr hpos
    let u : Fin k → ℝ := fun j => a j / na
    have hu_norm : vecNormSq u = 1 := by
      unfold vecNormSq
      have h1 : ∑ j : Fin k, (a j / na) ^ 2 = vecNormSq a / na ^ 2 := by
        unfold vecNormSq
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by rw [div_pow])
      dsimp only [u]
      rw [h1]
      dsimp only [na]
      rw [Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]
    have hpt : ∀ ξ : Fin k → Bool, normRadRatio a ξ = |roundRadDot ξ u| := by
      intro ξ
      unfold normRadRatio
      rw [if_neg h0]
      have hdot : roundRadDot ξ u = roundRadDot ξ a / na := by
        unfold roundRadDot
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by dsimp only [u]; ring)
      rw [hdot, abs_div, abs_of_pos hna_pos]
    simp_rw [hpt]
    have hmgf := rademacher_abs_mgf_le hlam u
    rwa [hu_norm, mul_one] at hmgf

open Classical in
/-- Expected maximum of normalized Rademacher projections over the neighbors of a vertex `u`:
`E_ξ[max_{v ∈ N(u)} |⟨ξ, f(u) - f(v)⟩| / ‖f(u) - f(v)‖₂] ≤ 3 √(log(2 + deg_Γ(u)))`. -/
private theorem expected_max_neighbor_radRatio_le {n k : ℕ}
    (Γ : SimpleGraph (Fin n)) (f : Fin n → Fin k → ℝ) (u : Fin n) :
    let Nu : Finset (Fin n) := Finset.univ.filter (fun v => Γ.Adj u v)
    let Mu : (Fin k → Bool) → ℝ := fun ξ =>
      if hNe : Nu.Nonempty then
        Nu.sup' hNe (fun v => normRadRatio (fun j => f u j - f v j) ξ)
      else 0
    roundRadExpect k Mu ≤ 3 * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) := by
  intro Nu Mu
  by_cases hNe : Nu.Nonempty
  · have hcard : Nu.card = deg Γ u := by
      unfold deg; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
    have hd_pos : 0 < deg Γ u := hcard ▸ Finset.card_pos.mpr hNe
    have hdr_pos : (0 : ℝ) < (deg Γ u : ℝ) := Nat.cast_pos.mpr hd_pos
    have h2d_gt1 : (1 : ℝ) < 2 + (deg Γ u : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (2 + (deg Γ u : ℝ)) := Real.log_pos h2d_gt1
    let lam : ℝ := Real.sqrt (2 * Real.log (2 + (deg Γ u : ℝ)))
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
    have hlam_sq : lam ^ 2 = 2 * Real.log (2 + (deg Γ u : ℝ)) :=
      Real.sq_sqrt (by linarith)
    have hpt_exp : ∀ ξ : Fin k → Bool,
        Real.exp (lam * Mu ξ) ≤
          ∑ v ∈ Nu, Real.exp (lam * normRadRatio (fun j => f u j - f v j) ξ) := by
      intro ξ
      dsimp only [Mu]
      rw [dif_pos hNe]
      obtain ⟨vMax, hvMaxNu, hvMaxEq⟩ :=
        Finset.exists_mem_eq_sup' hNe (fun v => normRadRatio (fun j => f u j - f v j) ξ)
      rw [hvMaxEq]
      exact Finset.single_le_sum
        (f := fun v => Real.exp (lam * normRadRatio (fun j => f u j - f v j) ξ))
        (fun v _ => le_of_lt (Real.exp_pos _)) hvMaxNu
    have hexp_le : Real.exp (lam * roundRadExpect k Mu) ≤
        2 * (deg Γ u : ℝ) * Real.exp (lam ^ 2 / 2) := by
      rw [← roundRadExpect_mul_const]
      refine (exp_roundRadExpect_le _).trans ?_
      refine (radExpect_mono hpt_exp).trans ?_
      rw [radExpect_sum]
      calc
        ∑ v ∈ Nu, roundRadExpect k
            (fun ξ => Real.exp (lam * normRadRatio (fun j => f u j - f v j) ξ))
            ≤ ∑ _v ∈ Nu, (2 * Real.exp (lam ^ 2 / 2)) :=
              Finset.sum_le_sum (fun v _ => normRadRatio_mgf_le (le_of_lt hlam_pos) _)
        _ = (Nu.card : ℝ) * (2 * Real.exp (lam ^ 2 / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * (deg Γ u : ℝ) * Real.exp (lam ^ 2 / 2) := by
              have hcard : Nu.card = deg Γ u := by
                unfold deg; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
              rw [hcard]; ring
    have hlog_le := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at hlog_le
    have h2d_sq : 2 * (deg Γ u : ℝ) ≤ (2 + (deg Γ u : ℝ)) ^ 2 := by
      nlinarith
    have hlog2d : Real.log (2 * (deg Γ u : ℝ)) ≤ 2 * Real.log (2 + (deg Γ u : ℝ)) := by
      calc
        Real.log (2 * (deg Γ u : ℝ)) ≤ Real.log ((2 + (deg Γ u : ℝ)) ^ 2) :=
          Real.log_le_log (by positivity) h2d_sq
        _ = 2 * Real.log (2 + (deg Γ u : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlam_bound : lam * roundRadExpect k Mu ≤ 3 * Real.log (2 + (deg Γ u : ℝ)) := by
      linarith [hlog_le, hlog2d, hlam_sq]
    have hdiv_le : roundRadExpect k Mu ≤ 3 * Real.log (2 + (deg Γ u : ℝ)) / lam :=
      (le_div_iff₀' hlam_pos).mpr hlam_bound
    have hsqrt_le : 3 * Real.log (2 + (deg Γ u : ℝ)) / lam ≤
        3 * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) := by
      rw [div_le_iff₀ hlam_pos]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        have h1 : (1 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hlam_eq : lam = Real.sqrt 2 * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) := by
        dsimp only [lam]; rw [Real.sqrt_mul (by norm_num)]
      rw [hlam_eq]
      have hmul : 3 * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) *
          (Real.sqrt 2 * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) =
          3 * Real.sqrt 2 * Real.log (2 + (deg Γ u : ℝ)) := by
        have hsq := Real.mul_self_sqrt (le_of_lt hlog_pos)
        calc
          3 * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) *
              (Real.sqrt 2 * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))))
              = 3 * Real.sqrt 2 *
                  (Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) *
                    Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) := by ring
          _ = 3 * Real.sqrt 2 * Real.log (2 + (deg Γ u : ℝ)) := by rw [hsq]
      rw [hmul]
      nlinarith
    exact hdiv_le.trans hsqrt_le
  · have hzero : roundRadExpect k Mu = 0 := by
      have : Mu = fun _ => 0 := by funext ξ; simp [Mu, hNe]
      rw [this, roundRadExpect_const]
    rw [hzero]
    positivity

open Classical in
/-- **Sharpened Per-Vertex Degree Lemma 13.2** (`vertexLength_rademacher_rounding_exists`):
given a `κ`-balanced embedding `f` (`1 ≤ κ`) on a bidirected graph `(G, Γ)` satisfying
`‖f(u) - f(v)‖₂ ≤ (ℓ(u) + ℓ(v)) / 2` along edges of `Γ`, there exists a cut `S` with:
- balance `min(π(S), π(Sᶜ)) ≥ 1 / (33554432 * κ)`,
- unit-capacity vertex boundary cardinality at most
  `196608 * (∑_u ℓ(u) √(log(2 + deg_Γ(u))) + √κ ∑_u ℓ(u))`, and
- unit-capacity directed vertex expansion at most
  `393216 * (∑_u ℓ(u) √(log(2 + deg_Γ(u))) + √κ ∑_u ℓ(u))`. -/
theorem vertexLength_rademacher_rounding_exists {n m k : ℕ}
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hf : IsBalanced π κ f)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    let unitCap := vertexCostCapacities G (fun _ => 1) (fun _ => one_pos)
    let L := (∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
      Real.sqrt κ * ∑ u : Fin n, ℓ u
    ∃ S : Finset (Fin n),
      1 / (33554432 * κ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤
        196608 * L ∧
      expansion G π unitCap S ≤ 393216 * L := by
  intro unitCap L
  have hκ_pos : 0 < κ := by linarith
  -- Per-vertex neighbor maximum `Mu ξ u`.
  let Nu : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun v => Γ.Adj u v)
  let Mu : Fin n → (Fin k → Bool) → ℝ := fun u ξ =>
    if hNe : (Nu u).Nonempty then
      (Nu u).sup' hNe (fun v => normRadRatio (fun j => f u j - f v j) ξ)
    else 0
  have hMu_nn : ∀ u ξ, 0 ≤ Mu u ξ := fun u ξ => by
    dsimp only [Mu]
    split_ifs with hNe
    · obtain ⟨v₀, hv₀⟩ := hNe
      exact (normRadRatio_nonneg _ ξ).trans
        (Finset.le_sup' (f := fun v => normRadRatio (fun j => f u j - f v j) ξ) hv₀)
    · exact le_rfl
  -- Explicit undirected dual weights `y ξ u` covering `|gRad π f ξ u - gRad π f ξ v|`.
  let y : (Fin k → Bool) → Fin n → ℝ := fun ξ u =>
    (ℓ u / 2) * Mu u ξ + Real.sqrt κ * ℓ u
  have hy_nn : ∀ ξ u, 0 ≤ y ξ u := fun ξ u =>
    add_nonneg (mul_nonneg (by linarith [hℓ u]) (hMu_nn u ξ))
      (mul_nonneg (Real.sqrt_nonneg κ) (hℓ u))
  have hy_cover : ∀ ξ u v, Γ.Adj u v →
      |gRad π f ξ u - gRad π f ξ v| ≤ y ξ u + y ξ v := by
    intro ξ u v huv
    -- Split `|gRad u - gRad v| ≤ |⟨ξ, f u - f v⟩| + |‖f u‖² - ‖f v‖²|`.
    have htri : |gRad π f ξ u - gRad π f ξ v| ≤
        |roundRadDot ξ (fun j => f u j - f v j)| + |vecNormSq (f u) - vecNormSq (f v)| := by
      have hlin : roundRadDot ξ (fun j => f u j - f v j) =
          roundRadDot ξ (f u) - roundRadDot ξ (f v) := by
        unfold roundRadDot
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have heq : gRad π f ξ u - gRad π f ξ v =
          roundRadDot ξ (fun j => f u j - f v j) + (vecNormSq (f u) - vecNormSq (f v)) := by
        rw [hlin]; unfold gRad; ring
      rw [heq]
      exact abs_add_le _ _
    -- Random part bounded by `(ℓ u / 2) * Mu u ξ + (ℓ v / 2) * Mu v ξ`.
    have hrand : |roundRadDot ξ (fun j => f u j - f v j)| ≤
        (ℓ u / 2) * Mu u ξ + (ℓ v / 2) * Mu v ξ := by
      rw [abs_roundRadDot_eq_ratio_mul]
      have hR_nn := normRadRatio_nonneg (fun j => f u j - f v j) ξ
      have hv_in : v ∈ Nu u := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩
      have hu_in : u ∈ Nu v := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.symm⟩
      have hRu : normRadRatio (fun j => f u j - f v j) ξ ≤ Mu u ξ := by
        dsimp only [Mu]
        rw [dif_pos ⟨v, hv_in⟩]
        exact Finset.le_sup' (fun w => normRadRatio (fun j => f u j - f w j) ξ) hv_in
      have hRv : normRadRatio (fun j => f u j - f v j) ξ ≤ Mu v ξ := by
        have hneg : normRadRatio (fun j => f u j - f v j) ξ =
            normRadRatio (fun j => f v j - f u j) ξ := by
          have : (fun j => f u j - f v j) = fun j => -(f v j - f u j) := by
            funext j; ring
          rw [this, normRadRatio_neg]
        rw [hneg]
        dsimp only [Mu]
        rw [dif_pos ⟨u, hu_in⟩]
        exact Finset.le_sup' (fun w => normRadRatio (fun j => f v j - f w j) ξ) hu_in
      have h1 : normRadRatio (fun j => f u j - f v j) ξ * Real.sqrt (sqDist f u v) ≤
          normRadRatio (fun j => f u j - f v j) ξ * ((ℓ u + ℓ v) / 2) :=
        mul_le_mul_of_nonneg_left (hf_lip u v huv) hR_nn
      have h2 := mul_le_mul_of_nonneg_left hRu (by linarith [hℓ u] : 0 ≤ ℓ u / 2)
      have h3 := mul_le_mul_of_nonneg_left hRv (by linarith [hℓ v] : 0 ≤ ℓ v / 2)
      change normRadRatio (fun j => f u j - f v j) ξ * Real.sqrt (sqDist f u v) ≤ _
      linarith
    -- Deterministic part bounded by `√κ * ℓ u + √κ * ℓ v`.
    have hdet : |vecNormSq (f u) - vecNormSq (f v)| ≤
        Real.sqrt κ * ℓ u + Real.sqrt κ * ℓ v := by
      have hcs_sq : (vecNormSq (f u) - vecNormSq (f v)) ^ 2 ≤
          4 * κ * sqDist f u v := by
        have hdot : vecNormSq (f u) - vecNormSq (f v) =
            ∑ j : Fin k, (f u j - f v j) * (f u j + f v j) := by
          unfold vecNormSq
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [hdot]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j : Fin k => f u j - f v j) (fun j : Fin k => f u j + f v j)
        have hplus : ∑ j : Fin k, (f u j + f v j) ^ 2 ≤ 4 * κ := by
          have h1 : ∑ j : Fin k, (f u j + f v j) ^ 2 ≤
              2 * vecNormSq (f u) + 2 * vecNormSq (f v) := by
            unfold vecNormSq
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun j _ => by nlinarith [sq_nonneg (f u j - f v j)])
          linarith [hf.2 u, hf.2 v]
        have hmul := mul_le_mul_of_nonneg_left hplus (sqDist_nonneg f u v)
        linarith [hcs.trans hmul]
      have hsqrt_le : |vecNormSq (f u) - vecNormSq (f v)| ≤
          2 * Real.sqrt κ * Real.sqrt (sqDist f u v) := by
        have hsq_rhs : (2 * Real.sqrt κ * Real.sqrt (sqDist f u v)) ^ 2 =
            4 * κ * sqDist f u v := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hκ_pos),
            Real.sq_sqrt (sqDist_nonneg f u v)]
          ring
        have hsq_abs : |vecNormSq (f u) - vecNormSq (f v)| ^ 2 ≤
            (2 * Real.sqrt κ * Real.sqrt (sqDist f u v)) ^ 2 := by
          rw [sq_abs, hsq_rhs]; exact hcs_sq
        nlinarith [abs_nonneg (vecNormSq (f u) - vecNormSq (f v)),
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg κ))
            (Real.sqrt_nonneg (sqDist f u v))]
      have hlip_mul := mul_le_mul_of_nonneg_left (hf_lip u v huv)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg κ))
      linarith
    dsimp only [y]
    linarith
  -- Construct directed dual certificates `(2 * y ξ, 0, y ξ)` for `unitCap`.
  have hcert : ∀ ξ : Fin k → Bool,
      IsDualCert G unitCap (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|)
        (fun u => 2 * y ξ u) 0 (y ξ) := fun ξ =>
    { yV_nonneg := fun u => by linarith [hy_nn ξ u]
      yE_nonneg := fun _ => le_rfl
      yV_zero_of_inf := fun u h => by simp [unitCap, vertexCostCapacities] at h
      yE_zero_of_inf := fun _ _ => rfl
      cover := fun e => by
        simp only [Pi.zero_apply, add_zero]
        linarith [hy_cover ξ (G.tail e) (G.head e) (hbi.adj_of_arc e)] }
  -- Bound `E[dualObj (2 * y ξ)] ≤ 3 * L`.
  let D : (Fin k → Bool) → ℝ := fun ξ => dualObj G unitCap (fun u => 2 * y ξ u) 0
  have hD_nn : ∀ ξ, 0 ≤ D ξ := fun ξ => dualObj_nonneg G unitCap (hcert ξ)
  have hD_eq : ∀ ξ, D ξ = ∑ u : Fin n, (ℓ u * Mu u ξ + 2 * Real.sqrt κ * ℓ u) := fun ξ => by
    dsimp only [D, dualObj, unitCap, vertexCostCapacities, y]
    simp only [Cap.toReal_some, Cap.toReal_none, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, one_mul]
    exact Finset.sum_congr rfl (fun u _ => by ring)
  have hED_le : roundRadExpect k D ≤ 3 * L := by
    have hrew : roundRadExpect k D =
        (∑ u : Fin n, ℓ u * roundRadExpect k (Mu u)) +
          2 * Real.sqrt κ * ∑ u : Fin n, ℓ u := by
      rw [show D = fun ξ => ∑ u : Fin n, (ℓ u * Mu u ξ + 2 * Real.sqrt κ * ℓ u) from
        funext hD_eq]
      rw [radExpect_sum]
      have hterm : ∀ u : Fin n,
          roundRadExpect k (fun ξ => ℓ u * Mu u ξ + 2 * Real.sqrt κ * ℓ u) =
            ℓ u * roundRadExpect k (Mu u) + 2 * Real.sqrt κ * ℓ u := fun u => by
        rw [roundRadExpect_add, roundRadExpect_mul_const, roundRadExpect_const]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrew]
    have hsum1 : ∑ u : Fin n, ℓ u * roundRadExpect k (Mu u) ≤
        3 * ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      have h1 := expected_max_neighbor_radRatio_le Γ f u
      have h2 := mul_le_mul_of_nonneg_left h1 (hℓ u)
      linarith
    have hsum2_nn : 0 ≤ Real.sqrt κ * ∑ u : Fin n, ℓ u :=
      mul_nonneg (Real.sqrt_nonneg κ) (Finset.sum_nonneg (fun u _ => hℓ u))
    dsimp only [L]
    linarith
  -- Moments of `F` and `Q` from `Rounding.lean` (`projected_moments`).
  let F : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * |gRad π f ξ v|
  let Q : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * (gRad π f ξ v) ^ 2
  have hF_nn : ∀ ξ, 0 ≤ F ξ := fun ξ =>
    Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (abs_nonneg _))
  have hQ_nn : ∀ ξ, 0 ≤ Q ξ := fun ξ =>
    Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _))
  have hmom := projected_moments π hκ (by linarith [hf.1.2]) (by linarith [hf.1.2]) hf.2
  dsimp only at hmom
  obtain ⟨hEF, hEF2, hEQ⟩ := hmom
  -- Paley-Zygmund: `Pr[F ≥ 1/8] ≥ 1 / 1024`.
  have hPZ : (1 / 1024 : ℝ) ≤
      roundRadExpect k (fun ξ => if (1 / 8 : ℝ) ≤ F ξ then 1 else 0) := by
    have hpt : ∀ ξ : Fin k → Bool,
        F ξ ≤ (1 / 8 : ℝ) + (if (1 / 8 : ℝ) ≤ F ξ then 1 else 0) * F ξ := by
      intro ξ
      split_ifs with hge
      · linarith
      · push Not at hge; linarith
    have hE1 := radExpect_mono hpt
    rw [roundRadExpect_add, roundRadExpect_const] at hE1
    have hEpos : (1 / 8 : ℝ) ≤
        roundRadExpect k (fun ξ => (if (1 / 8 : ℝ) ≤ F ξ then 1 else 0) * F ξ) := by
      linarith
    have hcs : (roundRadExpect k (fun ξ => (if (1 / 8 : ℝ) ≤ F ξ then 1 else 0) * F ξ)) ^ 2 ≤
        roundRadExpect k (fun ξ => if (1 / 8 : ℝ) ≤ F ξ then 1 else 0) *
          roundRadExpect k (fun ξ => (F ξ) ^ 2) := by
      unfold roundRadExpect
      rw [div_pow, div_mul_div_comm, ← sq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Bool))
        (fun ξ => if (1 / 8 : ℝ) ≤ F ξ then (1 : ℝ) else 0) (fun ξ => F ξ)
      have hsq1 : ∑ ξ : Fin k → Bool, (if (1 / 8 : ℝ) ≤ F ξ then (1 : ℝ) else 0) ^ 2 =
          ∑ ξ : Fin k → Bool, if (1 / 8 : ℝ) ≤ F ξ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun ξ _ => by split_ifs <;> norm_num)
      rwa [hsq1] at h
    have hsq_lo : (1 / 64 : ℝ) ≤
        roundRadExpect k (fun ξ => if (1 / 8 : ℝ) ≤ F ξ then 1 else 0) * 16 := by
      have h1 : (1 / 8 : ℝ) ^ 2 ≤
          (roundRadExpect k (fun ξ => (if (1 / 8 : ℝ) ≤ F ξ then 1 else 0) * F ξ)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hEpos 2
      have hprob_nn : 0 ≤ roundRadExpect k (fun ξ => if (1 / 8 : ℝ) ≤ F ξ then 1 else 0) :=
        roundRadExpect_nonneg (fun ξ => by split_ifs <;> norm_num)
      have h2 := mul_le_mul_of_nonneg_left hEF2 hprob_nn
      linarith [h1.trans hcs, h2]
    linarith
  -- Markov on `Q`: `Pr[Q > 8192 * κ] ≤ 1 / 4096`.
  have hMkQ : roundRadExpect k (fun ξ => if 8192 * κ < Q ξ then 1 else 0) ≤ 1 / 4096 := by
    have hpt : ∀ ξ : Fin k → Bool,
        (if 8192 * κ < Q ξ then (1 : ℝ) else 0) ≤ Q ξ / (8192 * κ) := by
      intro ξ
      split_ifs with hgt
      · exact (one_le_div (by positivity)).mpr (le_of_lt hgt)
      · exact div_nonneg (hQ_nn ξ) (by positivity)
    have h1 := radExpect_mono hpt
    have h2 : roundRadExpect k (fun ξ => Q ξ / (8192 * κ)) =
        roundRadExpect k Q / (8192 * κ) := by
      simp_rw [div_eq_mul_inv, mul_comm (Q _) (8192 * κ)⁻¹]
      rw [roundRadExpect_mul_const, mul_comm]
    rw [h2] at h1
    have h3 : roundRadExpect k Q / (8192 * κ) ≤ 1 / 4096 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact h1.trans h3
  -- Markov on `D`: `Pr[D > 4096 * (3 * L)] ≤ 1 / 4096`.
  have hL_nn : 0 ≤ L := by
    dsimp only [L]
    apply add_nonneg
    · exact Finset.sum_nonneg (fun u _ => mul_nonneg (hℓ u) (Real.sqrt_nonneg _))
    · exact mul_nonneg (Real.sqrt_nonneg κ) (Finset.sum_nonneg (fun u _ => hℓ u))
  have hMkD : roundRadExpect k (fun ξ => if 12288 * L < D ξ then 1 else 0) ≤ 1 / 4096 := by
    rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
    · have hD0 : ∀ ξ : Fin k → Bool, D ξ = 0 := by
        have hsum0 : ∑ ξ : Fin k → Bool, D ξ = 0 := by
          have h1 : roundRadExpect k D ≤ 0 := by linarith
          have h2 : 0 ≤ roundRadExpect k D := roundRadExpect_nonneg hD_nn
          have h3 : roundRadExpect k D = 0 := le_antisymm h1 h2
          have h4 := congrArg (· * (2 : ℝ) ^ k) h3
          unfold roundRadExpect at h4
          rwa [div_mul_cancel₀ _ (by positivity), zero_mul] at h4
        intro ξ
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun ξ' _ => hD_nn ξ')).mp hsum0 ξ
          (Finset.mem_univ ξ)
      have hzero : roundRadExpect k (fun ξ => if 12288 * L < D ξ then (1 : ℝ) else 0) = 0 := by
        have : (fun ξ : Fin k → Bool => if 12288 * L < D ξ then (1 : ℝ) else 0) = fun _ => 0 := by
          funext ξ; simp [← hL0, hD0 ξ]
        rw [this, roundRadExpect_const]
      rw [hzero]
      norm_num
    · have hpt : ∀ ξ : Fin k → Bool,
          (if 12288 * L < D ξ then (1 : ℝ) else 0) ≤ D ξ / (12288 * L) := by
        intro ξ
        split_ifs with hgt
        · exact (one_le_div (by positivity)).mpr (le_of_lt hgt)
        · exact div_nonneg (hD_nn ξ) (by positivity)
      have h1 := radExpect_mono hpt
      have h2 : roundRadExpect k (fun ξ => D ξ / (12288 * L)) =
          roundRadExpect k D / (12288 * L) := by
        simp_rw [div_eq_mul_inv, mul_comm (D _) (12288 * L)⁻¹]
        rw [roundRadExpect_mul_const, mul_comm]
      rw [h2] at h1
      have h3 : roundRadExpect k D / (12288 * L) ≤ 1 / 4096 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact h1.trans h3
  -- Existence of a good sign vector `ξ₀`.
  have hex_good : ∃ ξ₀ : Fin k → Bool,
      (1 / 8 : ℝ) ≤ F ξ₀ ∧ Q ξ₀ ≤ 8192 * κ ∧ D ξ₀ ≤ 12288 * L := by
    by_contra hnone
    push Not at hnone
    have hcov : ∀ ξ : Fin k → Bool,
        (if (1 / 8 : ℝ) ≤ F ξ then (1 : ℝ) else 0) ≤
          (if 8192 * κ < Q ξ then (1 : ℝ) else 0) +
          (if 12288 * L < D ξ then (1 : ℝ) else 0) := by
      intro ξ
      by_cases hF : (1 / 8 : ℝ) ≤ F ξ
      · rw [if_pos hF]
        by_cases hQ : Q ξ ≤ 8192 * κ
        · have hDgt : 12288 * L < D ξ := hnone ξ hF hQ
          rw [if_pos hDgt]
          linarith [show (0 : ℝ) ≤ if 8192 * κ < Q ξ then 1 else 0 by split_ifs <;> norm_num]
        · push Not at hQ
          rw [if_pos hQ]
          linarith [show (0 : ℝ) ≤ if 12288 * L < D ξ then 1 else 0 by split_ifs <;> norm_num]
      · rw [if_neg hF]
        have h1 : (0 : ℝ) ≤ if 8192 * κ < Q ξ then 1 else 0 := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if 12288 * L < D ξ then 1 else 0 := by split_ifs <;> norm_num
        linarith
    have hE := radExpect_mono hcov
    rw [roundRadExpect_add] at hE
    linarith
  obtain ⟨ξ₀, hF₀, hQ₀, hD₀⟩ := hex_good
  have hF₀_pos : 0 < F ξ₀ := by linarith
  have hQ₀_pos : 0 < Q ξ₀ := by
    by_contra hle
    have hQ0 : Q ξ₀ = 0 := le_antisymm (not_lt.mp hle) (hQ_nn ξ₀)
    have hall0 : ∀ v : Fin n, gRad π f ξ₀ v = 0 := fun v => by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun w _ => mul_nonneg (le_of_lt (π.pos w)) (sq_nonneg _))).mp hQ0 v (Finset.mem_univ v)
      rcases mul_eq_zero.mp hterm with hpi0 | hg0
      · exact absurd hpi0 (ne_of_gt (π.pos v))
      · exact sq_eq_zero_iff.mp hg0
    have hF0 : F ξ₀ = 0 := by simp [F, hall0]
    linarith
  -- Apply Lemma 7.4 (`threshold_cut_exists`) at `ξ₀`.
  obtain ⟨sgn, t, hbal, hcut, hexp⟩ :=
    threshold_cut_exists G π unitCap (gRad_centred π hf.1.1 ξ₀) hF₀_pos (hcert ξ₀)
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun v => (if sgn then y ξ₀ v + gRad π f ξ₀ v else y ξ₀ v - gRad π f ξ₀ v) ≤ t)
  refine ⟨S, ?_, ?_, ?_⟩
  · -- Balance: `1 / (33554432 * κ) ≤ F(ξ₀)² / (64 Q(ξ₀)) ≤ min(π(S), π(Sᶜ))`.
    have hbal_step : 1 / (33554432 * κ) ≤ (F ξ₀) ^ 2 / (64 * Q ξ₀) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hFsq : (1 / 64 : ℝ) ≤ (F ξ₀) ^ 2 := by nlinarith
      nlinarith
    exact hbal_step.trans hbal
  · -- Unit vertex boundary cardinality `≤ 196608 * L`.
    rw [← cutCost_unitVertexCap_eq_card hbi S]
    have hmin_le : min (π.measure S) (π.measure Sᶜ) ≤ 1 / 2 := by
      have hadd := π.measure_add_compl S
      rcases le_total (π.measure S) (π.measure Sᶜ) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have hratio : 4 * D ξ₀ / F ξ₀ ≤ 393216 * L := by
      rw [div_le_iff₀ hF₀_pos]
      nlinarith
    have hcut' : cutCost G unitCap S ≤ (4 * D ξ₀ / F ξ₀) * min (π.measure S) (π.measure Sᶜ) := hcut
    have h1 := mul_le_mul hratio hmin_le
      (le_min (π.measure_nonneg S) (π.measure_nonneg Sᶜ)) (by positivity)
    linarith
  · -- Directed expansion `≤ 393216 * L`.
    have hratio : 4 * D ξ₀ / F ξ₀ ≤ 393216 * L := by
      rw [div_le_iff₀ hF₀_pos]
      nlinarith
    exact hexp.trans hratio

end Formalgo.Algorithms.DirectedSpectralCuts.Math

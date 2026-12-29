import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.ArbitraryH
import Mathlib.Data.Fintype.Perm

set_option linter.all false

/-!
# Generic Average-Distortion Rounding via Bounded-Degree Expanders & 1-Subdivision Induced Minors

Self-contained, zero-axiom formalization of generic Part III separator rounding for ANY
graph class with hereditary `L₁` or line (`ℝ`) average distortion `≤ D` (NOT restricted to
a priori induced-minor-free classes):

1. **Hereditary `L₁` Average Distortion (`l1Spread`, `IsL1EdgeVertexLip`,
   `HasHereditaryL1AvgDistortion`, `HasHereditaryLineAvgDistortion.toL1`)**:
   Clean `L₁` generalization of `HasHereditaryLineAvgDistortion`, with immediate inclusion
   `ℝ ⊆ L₁`.
2. **Elementary Bounded-Degree Expander Family (`exists_boundedDeg_expander`,
   `expander_L1_avgDistortion_ge`)**:
   Constructs for every `N₀ ≥ 2` (via the probabilistic method over 16 independent uniform
   permutations on `Fin N₀`, using zero MeasureTheory) a connected graph `F : SimpleGraph (Fin N₀)`
   with maximum degree `≤ 32` (`≤ 128`), at most `16 * N₀` edges, vertex/edge expansion `> 1 / 4`,
   unit-length average distance `≥ Real.log (N₀ / 2) / 8`, and `L₁`-spread `≤ 128` for every
   1-Lipschitz `L₁` embedding — hence average `L₁` distortion `≥ Real.log (N₀ / 2) / 1024`.
3. **Isometric 1-Subdivision Induced-Minor Embedding (`subdiv1Graph`,
   `subdiv1_inducedMinor_contradicts_L1AvgDistortion`)**:
   For any connected graph `F` on `Fin N₀` (`2 ≤ N₀`), if `subdiv1Graph F` is an induced minor
   of `Γ`, then choosing minimum-hop paths `P_e` inside each edge branch set `E_e` with vertex
   weights `0` on vertex branch sets and `1 / |V(P_e)|` on `P_e` yields an **exact isometry**
   `vertexDist Γ_U w (rep x) (rep y) = vertexDist F 1 x y` on a connected induced subgraph `Γ_U`
   of `Γ`. Consequently, `HasHereditaryL1AvgDistortion Γ D` (`1 ≤ D`) unconditionally excludes
   `subdiv1Graph F` as an induced minor for `N₀ = ⌈2 * exp(2065 * D)⌉₊ + 2`.
4. **Generic Part III Rounding Theorem (`L1AvgDistortion_farSets_round_sep`,
   `lineAvgDistortion_farSets_round_sep`, `L1AvgDistortion_farSets_round_sep_kappaSq`)**:
   Combines Section 3 with `inducedMinorFree_farSets_round_sep` from `ArbitraryH.lean` to prove
   that ANY connected graph `Γ` with hereditary `L₁` (or `ℝ`) average distortion `≤ D` (`1 ≤ D`)
   rounds any `κ`-balanced edge-Lipschitz embedding (`1 ≤ κ`) to a `(1 - 1 / (8 * κ))`-component
   separator of size `≤ 397632 * D * ∑ v, ℓ v` (and hence also a `(1 - 1 / (8 * κ²))`-component
   separator of size `≤ 397632 * κ * D * ∑ v, ℓ v`) with ZERO `√(log m)` factor!
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Section 1: Hereditary `L₁` Average Distortion -/

section HereditaryL1

/-- `π`-average `L₁` spread `∑_{u, v} π(u) π(v) ∑_j |φ(u, j) - φ(v, j)|`. -/
def l1Spread {n d : ℕ} (π : ProbMeasure n) (φ : Fin n → Fin d → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, π u * π v * ∑ j : Fin d, |φ u j - φ v j|

/-- An `L₁` map `φ : Fin n → Fin d → ℝ` is edge-Lipschitz with respect to vertex lengths `ℓ`
on `Γ` if `∑_j |φ(u, j) - φ(v, j)| ≤ (ℓ(u) + ℓ(v)) / 2` along every edge of `Γ`. -/
def IsL1EdgeVertexLip {n d : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (φ : Fin n → Fin d → ℝ) : Prop :=
  ∀ u v : Fin n, Γ.Adj u v → ∑ j : Fin d, |φ u j - φ v j| ≤ (ℓ u + ℓ v) / 2

lemma l1Spread_eq_sum_lineSpread {n d : ℕ} (π : ProbMeasure n) (φ : Fin n → Fin d → ℝ) :
    l1Spread π φ = ∑ j : Fin d, lineSpread π (fun u => φ u j) := by
  unfold l1Spread lineSpread
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext v
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]

lemma l1Dist_le_vertexPathLen {n d : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    {φ : Fin n → Fin d → ℝ} (hLip : IsL1EdgeVertexLip Γ ℓ φ) :
    ∀ {u v : Fin n} (p : Γ.Walk u v), ∑ j : Fin d, |φ u j - φ v j| ≤ vertexPathLen ℓ p
  | _, _, .nil => by simp [vertexPathLen]
  | _, _, .cons (u := a) (v := b) (w := c) hab p => by
    unfold vertexPathLen
    have hstep := hLip a b hab
    have htail := l1Dist_le_vertexPathLen hLip p
    have htri : ∑ j : Fin d, |φ a j - φ c j| ≤
        (∑ j : Fin d, |φ a j - φ b j|) + ∑ j : Fin d, |φ b j - φ c j| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => abs_sub_le (φ a j) (φ b j) (φ c j)
    linarith

lemma l1Dist_le_vertexDist {n d : ℕ} {Γ : SimpleGraph (Fin n)} {ℓ : Fin n → ℝ}
    {φ : Fin n → Fin d → ℝ} (hLip : IsL1EdgeVertexLip Γ ℓ φ)
    {u v : Fin n} (hreach : Γ.Reachable u v) :
    ∑ j : Fin d, |φ u j - φ v j| ≤ vertexDist Γ ℓ u v := by
  unfold vertexDist
  obtain ⟨p₀⟩ := hreach
  refine le_csInf ⟨vertexPathLen ℓ p₀, p₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  exact l1Dist_le_vertexPathLen hLip p

/-- A graph `Γ` on `Fin n` has **hereditary average-distortion-`D` `L₁` embeddings** if for
every connected induced subgraph `Γ.comap ι`, every probability measure `μ`, and every
nonnegative vertex length function `ℓ`, there exist a dimension `d` and an `L₁` edge-Lipschitz
map `φ : Fin k → Fin d → ℝ` achieving `avgVertexDist (Γ.comap ι) μ ℓ / D ≤ l1Spread μ φ`. -/
def HasHereditaryL1AvgDistortion {n : ℕ} (Γ : SimpleGraph (Fin n)) (D : ℝ) : Prop :=
  ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k) (ℓ : Fin k → ℝ),
    (Γ.comap ι).Connected →
    (∀ i : Fin k, 0 ≤ ℓ i) →
    ∃ (d : ℕ) (φ : Fin k → Fin d → ℝ),
      IsL1EdgeVertexLip (Γ.comap ι) ℓ φ ∧
      avgVertexDist (Γ.comap ι) μ ℓ / D ≤ l1Spread μ φ

/-- Every graph with hereditary line (`ℝ`) average distortion `≤ D` automatically has
hereditary `L₁` average distortion `≤ D` (via `d = 1`). -/
theorem HasHereditaryLineAvgDistortion.toL1 {n : ℕ} {Γ : SimpleGraph (Fin n)} {D : ℝ}
    (h : HasHereditaryLineAvgDistortion Γ D) :
    HasHereditaryL1AvgDistortion Γ D := by
  intro k ι μ ℓ hconn hℓ
  obtain ⟨g, hLip, hspread⟩ := h k ι μ ℓ hconn hℓ
  refine ⟨1, fun i _ => g i, fun u v huv => ?_, ?_⟩
  · simpa using hLip u v huv
  · simpa [l1Spread, lineSpread] using hspread

end HereditaryL1

/-! ## Section 2: Elementary Bounded-Degree Expander Family & `L₁` Distortion Lower Bound -/

section BoundedDegExpander

/-- Simple graph on `Fin N` generated by `16` permutations `σ : Fin 16 → Equiv.Perm (Fin N)`. -/
def permUnionGraph {N : ℕ} (σ : Fin 16 → Equiv.Perm (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ∃ i : Fin 16, σ i u = v ∨ σ i v = u
  symm := ⟨fun _ _ ⟨hne, i, h⟩ => ⟨hne.symm, i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma permUnionGraph_deg_le {N : ℕ} (σ : Fin 16 → Equiv.Perm (Fin N))
    [DecidableRel (permUnionGraph σ).Adj] (u : Fin N) :
    (permUnionGraph σ).degree u ≤ 32 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let A : Finset (Fin N) := Finset.univ.image (fun i : Fin 16 => σ i u)
  let B : Finset (Fin N) := Finset.univ.image (fun i : Fin 16 => (σ i).symm u)
  have hsub : (permUnionGraph σ).neighborFinset u ⊆ A ∪ B := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    obtain ⟨_, i, h | h⟩ := hv
    · exact Finset.mem_union_left B (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    · refine Finset.mem_union_right A (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      rw [← h, Equiv.symm_apply_apply]
  calc ((permUnionGraph σ).neighborFinset u).card
      ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ 16 + 16 := Nat.add_le_add
        (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))
    _ = 32 := by norm_num

/-- Every `k`-element subset `B` of `Fin N` has the exact same number of permutations
`π : Equiv.Perm (Fin N)` mapping a fixed `k`-element set `S` onto `B`. -/
private lemma card_perm_image_eq_const {N : ℕ} (S B₁ B₂ : Finset (Fin N))
    (hB : B₁.card = B₂.card) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => S.image π = B₁)).card =
    (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => S.image π = B₂)).card := by
  classical
  have hc : (B₁ᶜ : Finset (Fin N)).card = (B₂ᶜ : Finset (Fin N)).card := by
    rw [Finset.card_compl, Finset.card_compl, hB]
  let e1 : {x : Fin N // x ∈ B₁} ≃ {x : Fin N // x ∈ B₂} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hB)
  let e2 : {x : Fin N // x ∈ B₁ᶜ} ≃ {x : Fin N // x ∈ B₂ᶜ} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hc)
  let τ : Equiv.Perm (Fin N) :=
    { toFun := fun x => if hx : x ∈ B₁ then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y =>
        if hy : y ∈ B₂ then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ B₁
        · simp only [dif_pos hx, (e1 ⟨x, hx⟩).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply]
        · have hnot : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ B₂ :=
            Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).2
          simp only [dif_neg hx, dif_neg hnot, Subtype.eta, Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases hy : y ∈ B₂
        · simp only [dif_pos hy, (e1.symm ⟨y, hy⟩).2, ↓reduceDIte, Subtype.eta,
            Equiv.apply_symm_apply]
        · have hnot : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ B₁ :=
            Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          simp only [dif_neg hy, dif_neg hnot, Subtype.eta, Equiv.apply_symm_apply] }
  have hτ_img : B₁.image τ = B₂ := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [τ, Equiv.coe_fn_mk, dif_pos hx]
      exact (e1 ⟨x, hx⟩).2
    · intro hy
      refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
      simp only [τ, Equiv.coe_fn_mk, dif_pos (e1.symm ⟨y, hy⟩).2, Subtype.eta,
        Equiv.apply_symm_apply]
  refine Finset.card_bij (fun π _ => π.trans τ) ?_ ?_ ?_
  · intro π hπ
    have h1 : S.image π = B₁ := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change S.image (⇑τ ∘ ⇑π) = B₂
    rw [← Finset.image_image, h1, hτ_img]
  · intro π₁ _ π₂ _ heq
    ext x
    have := congrArg (fun p : Equiv.Perm (Fin N) => p x) heq
    exact congrArg Fin.val (τ.injective this)
  · intro π' hπ'
    have h1 : S.image π' = B₂ := (Finset.mem_filter.mp hπ').2
    refine ⟨π'.trans τ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext x; simp⟩
    change S.image (⇑τ.symm ∘ ⇑π') = B₁
    rw [← Finset.image_image, h1, ← hτ_img, Finset.image_image]
    simp

/-- Exact permutation-subset counting identity:
`|{π : Perm (Fin N) | ∀ u ∈ S, π u ∈ A}| * C(N, |S|) = C(|A|, |S|) * |Perm (Fin N)|`. -/
private lemma card_perm_maps_into_mul_choose {N : ℕ} (S A : Finset (Fin N)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => ∀ u ∈ S, π u ∈ A)).card *
      Nat.choose N S.card =
    Nat.choose A.card S.card * Fintype.card (Equiv.Perm (Fin N)) := by
  classical
  let k := S.card
  let AllK : Finset (Finset (Fin N)) := Finset.univ.powersetCard k
  let SubK : Finset (Finset (Fin N)) := A.powersetCard k
  let c0 : ℕ := (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => S.image π = S)).card
  have hfib_all : Fintype.card (Equiv.Perm (Fin N)) = AllK.card * c0 := by
    have hsum : (Finset.univ : Finset (Equiv.Perm (Fin N))).card =
        ∑ B ∈ AllK, (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => S.image π = B)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext π
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        refine ⟨S.image π, ?_, rfl⟩
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_image_of_injective S π.injective⟩
      · intro B₁ _ B₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_univ, hsum]
    have hconst : ∀ B ∈ AllK,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => S.image π = B)).card = c0 :=
      fun B hB => card_perm_image_eq_const S B S (Finset.mem_powersetCard.mp hB).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hfib_sub :
      (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => ∀ u ∈ S, π u ∈ A)).card =
        SubK.card * c0 := by
    have hsum : (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => ∀ u ∈ S, π u ∈ A)).card =
        ∑ B ∈ SubK, (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => S.image π = B)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hmaps
          refine ⟨S.image π, Finset.mem_powersetCard.mpr ⟨?_,
            Finset.card_image_of_injective S π.injective⟩, rfl⟩
          intro y hy
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
          exact hmaps u hu
        · rintro ⟨B, hB, hEq⟩ u hu
          have hsub := (Finset.mem_powersetCard.mp hB).1
          exact hsub (hEq ▸ Finset.mem_image_of_mem π hu)
      · intro B₁ _ B₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum]
    have hconst : ∀ B ∈ SubK,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => S.image π = B)).card = c0 :=
      fun B hB => card_perm_image_eq_const S B S (Finset.mem_powersetCard.mp hB).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hAll : AllK.card = Nat.choose N k := by
    dsimp only [AllK]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hSub : SubK.card = Nat.choose A.card k := by
    dsimp only [SubK]; rw [Finset.card_powersetCard]
  rw [hfib_sub, hfib_all, hAll, hSub]
  ring

/-- Ratio bound for binomial coefficients:
if `a ≤ b` and `0 < b`, then `(a.choose k : ℝ) ≤ (a / b) ^ k * (b.choose k : ℝ)`. -/
private lemma choose_le_ratio_pow_mul_choose {a b k : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    (Nat.choose a k : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ k * (Nat.choose b k : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdesc : ∀ r : ℕ, (Nat.descFactorial a r : ℝ) ≤
      ((a : ℝ) / (b : ℝ)) ^ r * (Nat.descFactorial b r : ℝ) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      push_cast
      by_cases hra : a ≤ r
      · have h0 : a - r = 0 := by omega
        rw [h0, Nat.cast_zero, zero_mul]
        positivity
      · have hrat : ((a - r : ℕ) : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * ((b - r : ℕ) : ℝ) := by
          have har : r ≤ a := by omega
          have hbr : r ≤ b := by omega
          rw [Nat.cast_sub har, Nat.cast_sub hbr, div_mul_eq_mul_div, le_div_iff₀ hbR]
          have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
          nlinarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
        calc ((a - r : ℕ) : ℝ) * (Nat.descFactorial a r : ℝ)
            ≤ (((a : ℝ) / (b : ℝ)) * ((b - r : ℕ) : ℝ)) *
                (((a : ℝ) / (b : ℝ)) ^ r * (Nat.descFactorial b r : ℝ)) :=
              mul_le_mul hrat ih (Nat.cast_nonneg _) (by positivity)
          _ = ((a : ℝ) / (b : ℝ)) ^ r * ((a : ℝ) / (b : ℝ)) *
                (((b - r : ℕ) : ℝ) * (Nat.descFactorial b r : ℝ)) := by ring
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : (Nat.factorial k : ℝ) * (Nat.choose a k : ℝ) = (Nat.descFactorial a k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose a k).symm
  have h2 : (Nat.factorial k : ℝ) * (Nat.choose b k : ℝ) = (Nat.descFactorial b k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose b k).symm
  have h3 := hdesc k
  rw [← h1, ← h2] at h3
  nlinarith only [h3, hfac_pos]

/-- Monotonicity of binomial coefficients in the lower half:
if `t ≤ k` and `k ≤ N / 2`, then `Nat.choose (N - k) t ≤ Nat.choose N k`. -/
private lemma choose_sub_le_choose_half {N k t : ℕ} (htk : t ≤ k) (hk : k ≤ N / 2) :
    Nat.choose (N - k) t ≤ Nat.choose N k := by
  have h1 : Nat.choose (N - k) t ≤ Nat.choose N t := Nat.choose_le_choose t (Nat.sub_le N k)
  have h2 : Nat.choose N t ≤ Nat.choose N k := by
    have hinc : ∀ j : ℕ, t ≤ j → j ≤ k → Nat.choose N t ≤ Nat.choose N j := by
      intro j htj hjk
      induction j with
      | zero =>
        have ht0 : t = 0 := by omega
        subst ht0; exact le_rfl
      | succ j ih =>
        rcases eq_or_lt_of_le htj with rfl | hlt
        · exact le_rfl
        · have hj1 := ih (by omega) (by omega)
          have hstep : Nat.choose N j ≤ Nat.choose N (j + 1) := by
            have hid := Nat.choose_succ_right_eq N j
            have hcmp : j + 1 ≤ N - j := by omega
            have hmul : Nat.choose N j * (j + 1) ≤ Nat.choose N (j + 1) * (j + 1) := by
              rw [hid]
              exact Nat.mul_le_mul_left _ hcmp
            exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
          exact hj1.trans hstep
    exact hinc k htk le_rfl
  exact h1.trans h2

/-- Geometric tail bound: `∑ k ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ k ≤ 1 / 3`. -/
private lemma sum_Icc_quarter_pow_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ k ≤ 1 / 3 := by
  have hexact : ∑ k ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ k = (1 - (1 / 4 : ℝ) ^ M) / 3 := by
    induction M with
    | zero => simp
    | succ M ih =>
      have hsp : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hni : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hsp, Finset.sum_insert hni, ih, pow_succ]
      ring
  rw [hexact]
  have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ M := by positivity
  linarith

/-- **Elementary Bounded-Degree Expander Existence (`N₀ ≥ 2`)**:
for every `N₀ ≥ 2`, there exists a connected simple graph `F : SimpleGraph (Fin N₀)` with:
- maximum degree `≤ 32` (`≤ 128`),
- at most `16 * N₀` edges,
- vertex expansion `|N_F(S)| > |S| / 4` for every `S` with `1 ≤ |S| ≤ N₀ / 2`, and
- edge expansion `|{(u, v) ∈ S × Sᶜ | F.Adj u v}| ≥ |S| / 4` for every `S` with `|S| ≤ N₀ / 2`. -/
theorem exists_boundedDeg_expander (N₀ : ℕ) (hN₀ : 2 ≤ N₀) :
    ∃ (F : SimpleGraph (Fin N₀)) (_ : DecidableRel F.Adj),
      F.Connected ∧
      (∀ u : Fin N₀, F.degree u ≤ 32) ∧
      F.edgeFinset.card ≤ 16 * N₀ ∧
      (∀ S : Finset (Fin N₀), 1 ≤ S.card → S.card ≤ N₀ / 2 →
        (S.card : ℝ) / 4 <
          ((Finset.univ.filter (fun v : Fin N₀ => v ∉ S ∧ ∃ u ∈ S, F.Adj u v)).card : ℝ)) ∧
      (∀ S : Finset (Fin N₀), S.card ≤ N₀ / 2 →
        (S.card : ℝ) / 4 ≤
          ((Finset.univ.filter (fun p : Fin N₀ × Fin N₀ =>
            p.1 ∈ S ∧ p.2 ∉ S ∧ F.Adj p.1 p.2)).card : ℝ)) := by
  classical
  let Ω := Fin 16 → Equiv.Perm (Fin N₀)
  let P_card : ℕ := Fintype.card (Equiv.Perm (Fin N₀))
  have hP_pos : 0 < P_card := Fintype.card_pos
  have hΩ_card : Fintype.card Ω = P_card ^ 16 := by
    dsimp only [Ω, P_card]; rw [Fintype.card_fun, Fintype.card_fin]
  -- Bad event for a fixed pair `(S, T)` with `|S| = k ∈ [1, N₀/2]`, `T ⊆ Sᶜ`, `|T| = k / 4`.
  let BadST : Finset (Fin N₀) → Finset (Fin N₀) → Finset Ω := fun S T =>
    Finset.univ.filter (fun σ : Ω => ∀ i : Fin 16, ∀ u ∈ S, σ i u ∈ S ∪ T)
  -- Cardinality of `BadST S T`:
  have hBadST_card : ∀ S T : Finset (Fin N₀), Disjoint S T →
      ((BadST S T).card : ℝ) * (Nat.choose N₀ S.card : ℝ) ^ 16 =
        (Nat.choose (S.card + T.card) S.card : ℝ) ^ 16 * (Fintype.card Ω : ℝ) := by
    intro S T hdisj
    let G : Finset (Equiv.Perm (Fin N₀)) :=
      Finset.univ.filter (fun π : Equiv.Perm (Fin N₀) => ∀ u ∈ S, π u ∈ S ∪ T)
    have hprod : (BadST S T).card = G.card ^ 16 := by
      have hbij : (BadST S T).card = (Fintype.piFinset (fun _ : Fin 16 => G)).card := by
        congr 1; ext σ
        simp only [BadST, G, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fintype.mem_piFinset]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 := card_perm_maps_into_mul_choose S (S ∪ T)
    rw [Finset.card_union_of_disjoint hdisj] at h1
    have h1R : (G.card : ℝ) * (Nat.choose N₀ S.card : ℝ) =
        (Nat.choose (S.card + T.card) S.card : ℝ) * (P_card : ℝ) := by exact_mod_cast h1
    rw [hprod, hΩ_card]; push_cast
    calc (G.card : ℝ) ^ 16 * (Nat.choose N₀ S.card : ℝ) ^ 16
        = ((G.card : ℝ) * (Nat.choose N₀ S.card : ℝ)) ^ 16 := (mul_pow _ _ 16).symm
      _ = ((Nat.choose (S.card + T.card) S.card : ℝ) * (P_card : ℝ)) ^ 16 := by rw [h1R]
      _ = (Nat.choose (S.card + T.card) S.card : ℝ) ^ 16 * (P_card : ℝ) ^ 16 := mul_pow _ _ 16
  -- Union of all bad events.
  let Bad : Finset Ω :=
    (Finset.Icc 1 (N₀ / 2)).biUnion fun k =>
      ((Finset.univ : Finset (Fin N₀)).powersetCard k).biUnion fun S =>
        (Sᶜ.powersetCard (k / 4)).biUnion fun T => BadST S T
  have hBad_lt : (Bad.card : ℝ) < (Fintype.card Ω : ℝ) := by
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      rw [hΩ_card]; positivity
    have hbound_k : ∀ k ∈ Finset.Icc 1 (N₀ / 2),
        ((((Finset.univ : Finset (Fin N₀)).powersetCard k).biUnion fun S =>
          (Sᶜ.powersetCard (k / 4)).biUnion fun T => BadST S T).card : ℝ) ≤
          (1 / 4 : ℝ) ^ k * (Fintype.card Ω : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ N₀ / 2 := (Finset.mem_Icc.mp hk).2
      let t := k / 4
      have hkt_le : k + t ≤ N₀ := by omega
      have hch_pos : (0 : ℝ) < (Nat.choose N₀ k : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : k ≤ N₀)
      have hperST : ∀ S ∈ (Finset.univ : Finset (Fin N₀)).powersetCard k,
          ∀ T ∈ Sᶜ.powersetCard t,
            ((BadST S T).card : ℝ) =
              ((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 16 * (Fintype.card Ω : ℝ) := by
        intro S hS T hT
        have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hTt : T.card = t := (Finset.mem_powersetCard.mp hT).2
        have hdisj : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro x hxS hxT
          exact Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hT).1 hxT) hxS
        have heq := hBadST_card S T hdisj
        rw [hSk, hTt] at heq
        rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 16 (ne_of_gt hch_pos))]
        exact heq
      have hcard_le_sum :
          ((((Finset.univ : Finset (Fin N₀)).powersetCard k).biUnion fun S =>
            (Sᶜ.powersetCard t).biUnion fun T => BadST S T).card : ℝ) ≤
          (Nat.choose N₀ k : ℝ) * (Nat.choose (N₀ - k) t : ℝ) *
            (((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 16 * (Fintype.card Ω : ℝ)) := by
        have h1 : (((Finset.univ : Finset (Fin N₀)).powersetCard k).biUnion fun S =>
              (Sᶜ.powersetCard t).biUnion fun T => BadST S T).card ≤
            ∑ S ∈ (Finset.univ : Finset (Fin N₀)).powersetCard k,
              ∑ T ∈ Sᶜ.powersetCard t, (BadST S T).card := by
          calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin N₀)).powersetCard k,
                ((Sᶜ.powersetCard t).biUnion fun T => BadST S T).card := Finset.card_biUnion_le
            _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin N₀)).powersetCard k,
                ∑ T ∈ Sᶜ.powersetCard t, (BadST S T).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        have h1R : ((((Finset.univ : Finset (Fin N₀)).powersetCard k).biUnion fun S =>
              (Sᶜ.powersetCard t).biUnion fun T => BadST S T).card : ℝ) ≤
            ∑ S ∈ (Finset.univ : Finset (Fin N₀)).powersetCard k,
              ∑ T ∈ Sᶜ.powersetCard t, ((BadST S T).card : ℝ) := by exact_mod_cast h1
        refine h1R.trans_eq ?_
        have hinner : ∀ S ∈ (Finset.univ : Finset (Fin N₀)).powersetCard k,
            ∑ T ∈ Sᶜ.powersetCard t, ((BadST S T).card : ℝ) =
              (Nat.choose (N₀ - k) t : ℝ) *
                (((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 16 *
                  (Fintype.card Ω : ℝ)) := by
          intro S hS
          have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
          rw [Finset.sum_congr rfl (fun T hT => hperST S hS T hT), Finset.sum_const, nsmul_eq_mul,
            Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hSk]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]
      -- Bound `(C(N₀, k) * C(N₀ - k, t)) * (C(k + t, k) / C(N₀, k))^16 ≤ (1 / 4)^k`.
      have hsub_le : (Nat.choose (N₀ - k) t : ℝ) ≤ (Nat.choose N₀ k : ℝ) := by
        exact_mod_cast choose_sub_le_choose_half (by omega : t ≤ k) hk2
      have hpow4 : (Nat.choose (k + t) k : ℝ) ≤ (4 : ℝ) ^ k := by
        have hle2 : Nat.choose (k + t) k ≤ 2 ^ (k + t) := by
          calc Nat.choose (k + t) k
              ≤ ∑ j ∈ Finset.range (k + t + 1), Nat.choose (k + t) j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (by omega))
            _ = 2 ^ (k + t) := Nat.sum_range_choose (k + t)
        have hle4 : 2 ^ (k + t) ≤ 4 ^ k := by
          calc 2 ^ (k + t) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = (2 ^ 2) ^ k := by rw [pow_mul]
            _ = 4 ^ k := by norm_num
        exact_mod_cast hle2.trans hle4
      have hratio : (Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ) ≤ (5 / 8 : ℝ) ^ k := by
        have h1 := choose_le_ratio_pow_mul_choose (k := k) hkt_le (by omega : 0 < N₀)
        have hfrac : ((k + t : ℕ) : ℝ) / (N₀ : ℝ) ≤ 5 / 8 := by
          rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < N₀)) (by norm_num : (0 : ℝ) < 8)]
          have h8 : (k + t) * 8 ≤ 5 * N₀ := by omega
          exact_mod_cast h8
        have hpow_le : (((k + t : ℕ) : ℝ) / (N₀ : ℝ)) ^ k ≤ (5 / 8 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) hfrac k
        rw [div_le_iff₀ hch_pos]
        exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hch_pos))
      have hnum_bound : (Nat.choose N₀ k : ℝ) * (Nat.choose (N₀ - k) t : ℝ) *
            ((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 16 ≤ (1 / 4 : ℝ) ^ k := by
        have hstep1 : (Nat.choose N₀ k : ℝ) * (Nat.choose (N₀ - k) t : ℝ) *
              ((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 16 ≤
            (Nat.choose N₀ k : ℝ) ^ 2 *
              ((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 16 := by
          have hsq : (Nat.choose N₀ k : ℝ) * (Nat.choose (N₀ - k) t : ℝ) ≤
              (Nat.choose N₀ k : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hsub_le (le_of_lt hch_pos)
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
        have hstep2 : (Nat.choose N₀ k : ℝ) ^ 2 *
              ((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 16 =
            (Nat.choose (k + t) k : ℝ) ^ 2 *
              ((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 14 := by
          field_simp [ne_of_gt hch_pos]
        have hstep3 : (Nat.choose (k + t) k : ℝ) ^ 2 *
              ((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 14 ≤
            ((4 : ℝ) ^ k) ^ 2 * ((5 / 8 : ℝ) ^ k) ^ 14 :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hpow4 2)
            (pow_le_pow_left₀ (by positivity) hratio 14) (by positivity) (by positivity)
        have hstep4 : ((4 : ℝ) ^ k) ^ 2 * ((5 / 8 : ℝ) ^ k) ^ 14 =
            (16 * (5 / 8 : ℝ) ^ 14) ^ k := by
          rw [← pow_mul, ← pow_mul, mul_comm k 2, mul_comm k 14, pow_mul, pow_mul, ← mul_pow]
          norm_num
        have hstep5 : (16 * (5 / 8 : ℝ) ^ 14) ^ k ≤ (1 / 4 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by norm_num : 16 * (5 / 8 : ℝ) ^ 14 ≤ 1 / 4) k
        linarith
      calc ((((Finset.univ : Finset (Fin N₀)).powersetCard k).biUnion fun S =>
              (Sᶜ.powersetCard t).biUnion fun T => BadST S T).card : ℝ)
          ≤ (Nat.choose N₀ k : ℝ) * (Nat.choose (N₀ - k) t : ℝ) *
              (((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 16 *
                (Fintype.card Ω : ℝ)) := hcard_le_sum
        _ = ((Nat.choose N₀ k : ℝ) * (Nat.choose (N₀ - k) t : ℝ) *
              ((Nat.choose (k + t) k : ℝ) / (Nat.choose N₀ k : ℝ)) ^ 16) *
              (Fintype.card Ω : ℝ) := by ring
        _ ≤ (1 / 4 : ℝ) ^ k * (Fintype.card Ω : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_bound (le_of_lt hΩ_pos)
    have hBad_sum : (Bad.card : ℝ) ≤
        (∑ k ∈ Finset.Icc 1 (N₀ / 2), (1 / 4 : ℝ) ^ k) * (Fintype.card Ω : ℝ) := by
      have h1 : Bad.card ≤ ∑ k ∈ Finset.Icc 1 (N₀ / 2),
          (((Finset.univ : Finset (Fin N₀)).powersetCard k).biUnion fun S =>
            (Sᶜ.powersetCard (k / 4)).biUnion fun T => BadST S T).card :=
        Finset.card_biUnion_le
      have h1R : (Bad.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (N₀ / 2),
          ((((Finset.univ : Finset (Fin N₀)).powersetCard k).biUnion fun S =>
            (Sᶜ.powersetCard (k / 4)).biUnion fun T => BadST S T).card : ℝ) := by
        exact_mod_cast h1
      calc (Bad.card : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 (N₀ / 2), (1 / 4 : ℝ) ^ k * (Fintype.card Ω : ℝ) :=
            h1R.trans (Finset.sum_le_sum hbound_k)
        _ = (∑ k ∈ Finset.Icc 1 (N₀ / 2), (1 / 4 : ℝ) ^ k) * (Fintype.card Ω : ℝ) := by
            rw [← Finset.sum_mul]
    have h13 := sum_Icc_quarter_pow_le (N₀ / 2)
    have hle13 : (Bad.card : ℝ) ≤ (1 / 3 : ℝ) * (Fintype.card Ω : ℝ) :=
      hBad_sum.trans (mul_le_mul_of_nonneg_right h13 (le_of_lt hΩ_pos))
    linarith
  -- Hence there exists a good `σ ∉ Bad`!
  have hex_good : ∃ σ : Ω, σ ∉ Bad := by
    by_contra hall; push Not at hall
    have hEq : Bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [hEq, Finset.card_univ] at hBad_lt
    exact lt_irrefl _ hBad_lt
  obtain ⟨σ, hσ_good⟩ := hex_good
  let F : SimpleGraph (Fin N₀) := permUnionGraph σ
  refine ⟨F, inferInstance, ?_, permUnionGraph_deg_le σ, ?_, ?_, ?_⟩
  · -- `F.Connected`: if not, some component `C` has `1 ≤ |C| ≤ N₀ / 2` and `N_ext(C) = ∅`.
    have hne0 : Nonempty (Fin N₀) := ⟨⟨0, by omega⟩⟩
    refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) hne0
    by_contra hnr
    let C : Finset (Fin N₀) := Finset.univ.filter (fun w => F.Reachable u w)
    have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
    have hvC : v ∉ C := fun h => hnr (Finset.mem_filter.mp h).2
    have hno_edge : ∀ a ∈ C, ∀ b ∉ C, ¬ F.Adj a b := fun a ha b hb hadj =>
      hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b,
        (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
    -- Pick `S` to be whichever of `C` or `Cᶜ` has size `≤ N₀ / 2`.
    let S : Finset (Fin N₀) := if C.card ≤ N₀ / 2 then C else Cᶜ
    have hS1 : 1 ≤ S.card := by
      dsimp only [S]; split_ifs
      · exact Finset.card_pos.mpr ⟨u, huC⟩
      · exact Finset.card_pos.mpr ⟨v, Finset.mem_compl.mpr hvC⟩
    have hS2 : S.card ≤ N₀ / 2 := by
      dsimp only [S]; split_ifs with h
      · exact h
      · rw [Finset.card_compl, Fintype.card_fin]; omega
    have hS_closed : ∀ a ∈ S, ∀ b ∉ S, ¬ F.Adj a b := by
      dsimp only [S]; split_ifs
      · exact hno_edge
      · intro a ha b hb hadj
        have ha' : a ∉ C := Finset.mem_compl.mp ha
        have hb' : b ∈ C := by by_contra h; exact hb (Finset.mem_compl.mpr h)
        exact hno_edge b hb' a ha' hadj.symm
    have hSc_ge : S.card / 4 ≤ Sᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hSc_ge
    apply hσ_good
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hS2⟩,
      Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩, ?_⟩⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun i a ha => Finset.mem_union_left T ?_⟩
    by_contra hnot
    exact hS_closed a ha (σ i a) hnot ⟨fun heq => hnot (heq ▸ ha), i, Or.inl rfl⟩
  · -- Edge count bound `F.edgeFinset.card ≤ 16 * N₀` via handshaking.
    have hhs := F.sum_degrees_eq_twice_card_edges
    have hsum_le : ∑ u : Fin N₀, F.degree u ≤ 32 * N₀ := by
      calc ∑ u : Fin N₀, F.degree u
          ≤ ∑ _u : Fin N₀, 32 := Finset.sum_le_sum fun u _ => permUnionGraph_deg_le σ u
        _ = 32 * N₀ := by simp [mul_comm]
    omega
  · -- Vertex expansion `|S| / 4 < |N_ext(S)|` for `1 ≤ |S| ≤ N₀ / 2`.
    intro S hS1 hS2
    let Next : Finset (Fin N₀) :=
      Finset.univ.filter (fun v : Fin N₀ => v ∉ S ∧ ∃ u ∈ S, F.Adj u v)
    have hNext_gt : S.card / 4 < Next.card := by
      by_contra hle; push Not at hle
      have hNext_sub : Next ⊆ Sᶜ := fun v hv =>
        Finset.mem_compl.mpr (Finset.mem_filter.mp hv).2.1
      have hrem_ge : S.card / 4 - Next.card ≤ (Sᶜ \ Next).card := by
        rw [Finset.card_sdiff_of_subset hNext_sub, Finset.card_compl, Fintype.card_fin]
        omega
      obtain ⟨T0, hT0sub, hT0card⟩ := Finset.exists_subset_card_eq hrem_ge
      let T : Finset (Fin N₀) := Next ∪ T0
      have hdisjNT : Disjoint Next T0 := Finset.disjoint_left.mpr fun x hxN hx0 =>
        (Finset.mem_sdiff.mp (hT0sub hx0)).2 hxN
      have hTsub : T ⊆ Sᶜ := Finset.union_subset hNext_sub (hT0sub.trans Finset.sdiff_subset)
      have hTcard : T.card = S.card / 4 := by
        rw [Finset.card_union_of_disjoint hdisjNT, hT0card]; omega
      apply hσ_good
      refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hS2⟩,
        Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
          Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩, ?_⟩⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun i u hu => ?_⟩
      by_cases hin : σ i u ∈ S
      · exact Finset.mem_union_left T hin
      · refine Finset.mem_union_right S (Finset.mem_union_left T0 ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, u, hu,
          ⟨fun heq => hin (heq ▸ hu), i, Or.inl rfl⟩⟩
    have hdiv_lt : (S.card : ℝ) / 4 < ((S.card / 4 : ℕ) : ℝ) + 1 := by
      have h1 : S.card < 4 * (S.card / 4) + 4 := by omega
      have h1R : (S.card : ℝ) < 4 * ((S.card / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast h1
      linarith
    have hNext_ge : ((S.card / 4 : ℕ) : ℝ) + 1 ≤ (Next.card : ℝ) := by
      exact_mod_cast hNext_gt
    linarith
  · -- Edge expansion `|S| / 4 ≤ |{(u, v) ∈ S × Sᶜ | F.Adj u v}|` for `|S| ≤ N₀ / 2`.
    intro S hS2
    by_cases hS0 : S.card = 0
    · rw [hS0, Nat.cast_zero, zero_div]; exact Nat.cast_nonneg _
    · have hS1 : 1 ≤ S.card := by omega
      let Next : Finset (Fin N₀) :=
        Finset.univ.filter (fun v : Fin N₀ => v ∉ S ∧ ∃ u ∈ S, F.Adj u v)
      let Cut : Finset (Fin N₀ × Fin N₀) :=
        Finset.univ.filter (fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ F.Adj p.1 p.2)
      have hNext_le_Cut : Next.card ≤ Cut.card := by
        have hsub : Next ⊆ Cut.image Prod.snd := by
          intro v hv
          obtain ⟨hvS, u, huS, huv⟩ := (Finset.mem_filter.mp hv).2
          exact Finset.mem_image.mpr
            ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, hvS, huv⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hNext_gt : S.card / 4 < Next.card := by
        by_contra hle; push Not at hle
        have hNext_sub : Next ⊆ Sᶜ := fun v hv =>
          Finset.mem_compl.mpr (Finset.mem_filter.mp hv).2.1
        have hrem_ge : S.card / 4 - Next.card ≤ (Sᶜ \ Next).card := by
          rw [Finset.card_sdiff_of_subset hNext_sub, Finset.card_compl, Fintype.card_fin]; omega
        obtain ⟨T0, hT0sub, hT0card⟩ := Finset.exists_subset_card_eq hrem_ge
        let T : Finset (Fin N₀) := Next ∪ T0
        have hdisjNT : Disjoint Next T0 := Finset.disjoint_left.mpr fun x hxN hx0 =>
          (Finset.mem_sdiff.mp (hT0sub hx0)).2 hxN
        have hTsub : T ⊆ Sᶜ := Finset.union_subset hNext_sub (hT0sub.trans Finset.sdiff_subset)
        have hTcard : T.card = S.card / 4 := by
          rw [Finset.card_union_of_disjoint hdisjNT, hT0card]; omega
        apply hσ_good
        refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hS2⟩,
          Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
            Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩, ?_⟩⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun i u hu => ?_⟩
        by_cases hin : σ i u ∈ S
        · exact Finset.mem_union_left T hin
        · refine Finset.mem_union_right S (Finset.mem_union_left T0 ?_)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, u, hu,
            ⟨fun heq => hin (heq ▸ hu), i, Or.inl rfl⟩⟩
      have hdiv_lt : (S.card : ℝ) / 4 < ((S.card / 4 : ℕ) : ℝ) + 1 := by
        have h1 : S.card < 4 * (S.card / 4) + 4 := by omega
        have h1R : (S.card : ℝ) < 4 * ((S.card / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast h1
        linarith
      have hCut_ge : ((S.card / 4 : ℕ) : ℝ) + 1 ≤ (Cut.card : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le hNext_gt hNext_le_Cut)
      linarith

/-- Uniform probability measure on `Fin N` (`1 ≤ N`). -/
noncomputable def uniformProb (N : ℕ) (hN : 0 < N) : ProbMeasure N where
  weight := fun _ => 1 / (N : ℝ)
  pos := fun _ => div_pos one_pos (by exact_mod_cast hN)
  sum_eq_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast (by omega : N ≠ 0)]

open Classical in
/-- Ball-volume growth bound for a graph of maximum degree `≤ 32`:
at most `33 ^ R` vertices lie within hop distance `≤ R` of any vertex `u`. -/
private lemma card_hopBall_le {N : ℕ} (F : SimpleGraph (Fin N)) [DecidableRel F.Adj]
    (hdeg : ∀ v : Fin N, F.degree v ≤ 32) (u : Fin N) (R : ℕ) :
    (Finset.univ.filter (fun v : Fin N => ∃ p : F.Walk u v, p.length ≤ R)).card ≤ 33 ^ R := by
  induction R with
  | zero =>
    have hsub : Finset.univ.filter (fun v : Fin N => ∃ p : F.Walk u v, p.length ≤ 0) ⊆ {u} := by
      intro v hv
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hv).2
      cases p with
      | nil => exact Finset.mem_singleton_self u
      | cons _ _ => simp at hp
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  | succ R ih =>
    let B : Finset (Fin N) :=
      Finset.univ.filter (fun v : Fin N => ∃ p : F.Walk u v, p.length ≤ R)
    have hsub : Finset.univ.filter (fun v : Fin N => ∃ p : F.Walk u v, p.length ≤ R + 1) ⊆
        B.biUnion (fun w => insert w (F.neighborFinset w)) := by
      intro v hv
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hv).2
      rcases eq_or_lt_of_le (Nat.zero_le p.length) with h0 | hpos
      · cases p with
        | nil =>
          exact Finset.mem_biUnion.mpr ⟨u,
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, .nil, Nat.zero_le R⟩,
            Finset.mem_insert_self u _⟩
        | cons _ _ => simp at h0
      · -- Split off the last edge of `p` via `p.reverse`.
        cases hr : p.reverse with
        | nil =>
          have hlen := p.length_reverse
          rw [hr] at hlen; simp at hlen; omega
        | @cons _ w _ hvw q =>
          have hq_len : q.length ≤ R := by
            have h1 := p.length_reverse
            rw [hr, SimpleGraph.Walk.length_cons] at h1
            omega
          refine Finset.mem_biUnion.mpr ⟨w,
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, q.reverse, by simpa using hq_len⟩,
            Finset.mem_insert_of_mem ((F.mem_neighborFinset w v).mpr hvw.symm)⟩
    calc (Finset.univ.filter (fun v : Fin N => ∃ p : F.Walk u v, p.length ≤ R + 1)).card
        ≤ (B.biUnion (fun w => insert w (F.neighborFinset w))).card := Finset.card_le_card hsub
      _ ≤ ∑ w ∈ B, (insert w (F.neighborFinset w)).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ B, 33 := by
          refine Finset.sum_le_sum fun w _ => ?_
          calc (insert w (F.neighborFinset w)).card
              ≤ (F.neighborFinset w).card + 1 := Finset.card_insert_le _ _
            _ = F.degree w + 1 := by rw [F.card_neighborFinset_eq_degree]
            _ ≤ 33 := by have := hdeg w; omega
      _ = B.card * 33 := by simp [smul_eq_mul]
      _ ≤ 33 ^ R * 33 := Nat.mul_le_mul_right 33 ih
      _ = 33 ^ (R + 1) := by rw [pow_succ]

/-- Unit-weight walk length equals hop length. -/
private lemma vertexPathLen_ones {N : ℕ} {F : SimpleGraph (Fin N)} :
    ∀ {u v : Fin N} (p : F.Walk u v), vertexPathLen (fun _ : Fin N => (1 : ℝ)) p = (p.length : ℝ)
  | _, _, .nil => by simp [vertexPathLen]
  | _, _, .cons _ p => by
    unfold vertexPathLen
    rw [vertexPathLen_ones p, SimpleGraph.Walk.length_cons]
    push_cast; ring

/-- **1D Expander Poincaré / Cut Inequality**:
for any `F : SimpleGraph (Fin N)` with edge expansion `≥ 1 / 4` and any `g : Fin N → ℝ`,
`lineSpread (uniformProb N) g ≤ (4 / N) * ∑_{(u, v) : F.Adj u v} |g u - g v|`. -/
private lemma expander_lineSpread_le {N : ℕ} (hN : 2 ≤ N)
    {F : SimpleGraph (Fin N)} [DecidableRel F.Adj]
    (hexp : ∀ S : Finset (Fin N), S.card ≤ N / 2 →
      (S.card : ℝ) / 4 ≤
        ((Finset.univ.filter (fun p : Fin N × Fin N =>
          p.1 ∈ S ∧ p.2 ∉ S ∧ F.Adj p.1 p.2)).card : ℝ))
    (g : Fin N → ℝ) :
    lineSpread (uniformProb N (by omega)) g ≤
      (4 / (N : ℝ)) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2), |g p.1 - g p.2| := by
  classical
  -- Sort vertices by `(g u, u)` lexicographically to get a bijection `ord : Fin N ≃ Fin N`
  -- with `g (ord i) ≤ g (ord j)` whenever `i ≤ j`.
  let key : Fin N → ℝ ×ₗ Fin N := fun u => toLex (g u, u)
  have hkey_inj : Function.Injective key := fun u v h => by
    have := congrArg ofLex h
    exact (Prod.mk.inj this).2
  let K : Finset (ℝ ×ₗ Fin N) := Finset.univ.image key
  have hK_card : K.card = N := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin N ↪o ℝ ×ₗ Fin N := K.orderEmbOfFin hK_card
  let ordFun : Fin N → Fin N := fun i => (ofLex (emb i)).2
  have hord_key : ∀ i : Fin N, key (ordFun i) = emb i := fun i => by
    have hmem : emb i ∈ K := Finset.orderEmbOfFin_mem K hK_card i
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
    have h1 : ordFun i = u := by dsimp only [ordFun]; rw [← hu]; rfl
    rw [h1, hu]
  have hord_inj : Function.Injective ordFun := fun i j hij => by
    apply emb.injective
    rw [← hord_key i, ← hord_key j, hij]
  let ord : Fin N ≃ Fin N := Equiv.ofBijective ordFun (Finite.injective_iff_bijective.mp hord_inj)
  have hord_mono : ∀ i j : Fin N, i ≤ j → g (ord i) ≤ g (ord j) := by
    intro i j hij
    have hle : emb i ≤ emb j := emb.monotone hij
    rw [← hord_key i, ← hord_key j] at hle
    rcases (Prod.Lex.le_iff.mp hle) with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  -- Telescope `|g (ord i) - g (ord j)|` as a sum over threshold cuts `r : Fin (N - 1)`.
  let Δ : Fin (N - 1) → ℝ := fun r =>
    g (ord ⟨r.val + 1, by omega⟩) - g (ord ⟨r.val, by omega⟩)
  have hΔ_nn : ∀ r : Fin (N - 1), 0 ≤ Δ r := fun r =>
    sub_nonneg.mpr (hord_mono ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (Nat.le_succ r.val))
  have htel : ∀ a b : Fin N, a ≤ b →
      g (ord b) - g (ord a) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (N - 1) => a.val ≤ r.val ∧ r.val < b.val), Δ r := by
    intro a b hab
    have hrec : ∀ (p q : ℕ) (_hpq : p ≤ q) (hq : q < N),
        g (ord ⟨q, hq⟩) - g (ord ⟨p, by omega⟩) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (N - 1) => p ≤ r.val ∧ r.val < q), Δ r := by
      intro p q
      induction q with
      | zero =>
        intro hpq _
        have hp0 : p = 0 := by omega
        subst hp0; simp
      | succ q ih =>
        intro hpq hq
        rcases eq_or_lt_of_le hpq with rfl | hlt
        · have hemp : Finset.univ.filter
              (fun r : Fin (N - 1) => q + 1 ≤ r.val ∧ r.val < q + 1) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty, sub_self]
        · let rq : Fin (N - 1) := ⟨q, by omega⟩
          have hsp : Finset.univ.filter (fun r : Fin (N - 1) => p ≤ r.val ∧ r.val < q + 1) =
              insert rq (Finset.univ.filter (fun r : Fin (N - 1) => p ≤ r.val ∧ r.val < q)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, rq]; omega
          have hni : rq ∉ Finset.univ.filter (fun r : Fin (N - 1) => p ≤ r.val ∧ r.val < q) := by
            simp [rq]
          rw [hsp, Finset.sum_insert hni, ← ih (by omega) (by omega)]
          dsimp only [rq, Δ]; ring
    exact hrec a.val b.val hab b.isLt
  -- For any `u, v : Fin N`, `|g u - g v| = ∑ r, 1_{u, v separated by cut r} * Δ r`.
  let leftSet : Fin (N - 1) → Finset (Fin N) := fun r =>
    Finset.univ.filter (fun u : Fin N => (ord.symm u).val ≤ r.val)
  have habs_eq : ∀ u v : Fin N,
      |g u - g v| = ∑ r : Fin (N - 1),
        if (u ∈ leftSet r ∧ v ∉ leftSet r) ∨ (v ∈ leftSet r ∧ u ∉ leftSet r) then Δ r else 0 := by
    intro u v
    set i := ord.symm u
    set j := ord.symm v
    have hu : u = ord i := (ord.apply_symm_apply u).symm
    have hv : v = ord j := (ord.apply_symm_apply v).symm
    rcases le_total i j with hij | hji
    · have hle : g u ≤ g v := by rw [hu, hv]; exact hord_mono i j hij
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, hu, hv, htel i j hij, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro r _
      have hiff : (i.val ≤ r.val ∧ r.val < j.val) ↔
          ((ord i ∈ leftSet r ∧ ord j ∉ leftSet r) ∨
            (ord j ∈ leftSet r ∧ ord i ∉ leftSet r)) := by
        simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        have : i.val ≤ j.val := hij
        omega
      by_cases h : i.val ≤ r.val ∧ r.val < j.val
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    · have hle : g v ≤ g u := by rw [hu, hv]; exact hord_mono j i hji
      rw [abs_of_nonneg (sub_nonneg.mpr hle), hu, hv, htel j i hji, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro r _
      have hiff : (j.val ≤ r.val ∧ r.val < i.val) ↔
          ((ord i ∈ leftSet r ∧ ord j ∉ leftSet r) ∨
            (ord j ∈ leftSet r ∧ ord i ∉ leftSet r)) := by
        simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        have : j.val ≤ i.val := hji
        omega
      by_cases h : j.val ≤ r.val ∧ r.val < i.val
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  -- Compare total pairs vs cut edges for every threshold cut `r : Fin (N - 1)`.
  have hper_r : ∀ r : Fin (N - 1),
      (∑ u : Fin N, ∑ v : Fin N,
        if (u ∈ leftSet r ∧ v ∉ leftSet r) ∨ (v ∈ leftSet r ∧ u ∉ leftSet r)
        then (1 : ℝ) else 0) ≤
      (4 * (N : ℝ)) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2),
          if (p.1 ∈ leftSet r ∧ p.2 ∉ leftSet r) ∨ (p.2 ∈ leftSet r ∧ p.1 ∉ leftSet r)
          then (1 : ℝ) else 0 := by
    intro r
    let L := leftSet r
    let A : Finset (Fin N) := if L.card ≤ N / 2 then L else Lᶜ
    have hA_le : A.card ≤ N / 2 := by
      dsimp only [A]; split_ifs with h
      · exact h
      · rw [Finset.card_compl, Fintype.card_fin]; omega
    have hopp_eq : ∀ u v : Fin N,
        ((u ∈ L ∧ v ∉ L) ∨ (v ∈ L ∧ u ∉ L)) ↔ ((u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) := by
      intro u v; dsimp only [A]; split_ifs
      · rfl
      · simp only [Finset.mem_compl]; tauto
    -- LHS = `2 * |A| * |Aᶜ| ≤ 2 * N * |A|`.
    have hLHS : (∑ u : Fin N, ∑ v : Fin N,
          if (u ∈ L ∧ v ∉ L) ∨ (v ∈ L ∧ u ∉ L) then (1 : ℝ) else 0) ≤
        2 * (N : ℝ) * (A.card : ℝ) := by
      have h1 : (∑ u : Fin N, ∑ v : Fin N,
            if (u ∈ L ∧ v ∉ L) ∨ (v ∈ L ∧ u ∉ L) then (1 : ℝ) else 0) =
          (∑ u : Fin N, ∑ v : Fin N, if u ∈ A ∧ v ∉ A then (1 : ℝ) else 0) +
          (∑ u : Fin N, ∑ v : Fin N, if v ∈ A ∧ u ∉ A then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _
        have hopp_ite :
            (if (u ∈ L ∧ v ∉ L) ∨ (v ∈ L ∧ u ∉ L) then (1 : ℝ) else 0) =
            (if (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) then (1 : ℝ) else 0) :=
          if_congr (hopp_eq u v) rfl rfl
        rw [hopp_ite]
        by_cases h1 : u ∈ A ∧ v ∉ A
        · have h2 : ¬ (v ∈ A ∧ u ∉ A) := fun h => h.2 h1.1
          rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
        · by_cases h2 : v ∈ A ∧ u ∉ A
          · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
          · rw [if_neg (by tauto), if_neg h1, if_neg h2, add_zero]
      have h2 : (∑ u : Fin N, ∑ v : Fin N, if u ∈ A ∧ v ∉ A then (1 : ℝ) else 0) =
          (A.card : ℝ) * (Aᶜ.card : ℝ) := by
        have hrow : ∀ u : Fin N,
            (∑ v : Fin N, if u ∈ A ∧ v ∉ A then (1 : ℝ) else 0) =
              if u ∈ A then (Aᶜ.card : ℝ) else 0 := by
          intro u; by_cases hu : u ∈ A
          · rw [if_pos hu]
            have hf : Finset.univ.filter (fun v : Fin N => u ∈ A ∧ v ∉ A) = Aᶜ := by
              ext v; simp [hu]
            rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
          · rw [if_neg hu]
            exact Finset.sum_eq_zero fun v _ => by simp [hu]
        simp_rw [hrow, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun u : Fin N => u ∈ A) = A := by ext u; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul]
      have h3 : (∑ u : Fin N, ∑ v : Fin N, if v ∈ A ∧ u ∉ A then (1 : ℝ) else 0) =
          (A.card : ℝ) * (Aᶜ.card : ℝ) := by
        rw [Finset.sum_comm]; exact h2
      rw [h1, h2, h3]
      have hAc_le : (Aᶜ.card : ℝ) ≤ (N : ℝ) := by
        rw [Finset.card_compl, Fintype.card_fin]
        exact_mod_cast Nat.sub_le N A.card
      nlinarith only [hAc_le, Nat.cast_nonneg (α := ℝ) A.card]
    -- RHS cut count ≥ `2 * |{(u, v) ∈ A × Aᶜ | F.Adj u v}| ≥ |A| / 2`.
    have hRHS : (A.card : ℝ) / 2 ≤
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2),
          if (p.1 ∈ L ∧ p.2 ∉ L) ∨ (p.2 ∈ L ∧ p.1 ∉ L) then (1 : ℝ) else 0 := by
      let C1 : Finset (Fin N × Fin N) :=
        Finset.univ.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ F.Adj p.1 p.2)
      let C2 : Finset (Fin N × Fin N) :=
        Finset.univ.filter (fun p => p.2 ∈ A ∧ p.1 ∉ A ∧ F.Adj p.1 p.2)
      have hdisjC : Disjoint C1 C2 := Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.1
      have hC2_card : C2.card = C1.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3.symm⟩
        · intro p₁ _ p₂ _ heq
          exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
        · intro q hq
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hq).2
          exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3.symm⟩, rfl⟩
      have hsum_eq : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2),
            if (p.1 ∈ L ∧ p.2 ∉ L) ∨ (p.2 ∈ L ∧ p.1 ∉ L) then (1 : ℝ) else 0) =
          ((C1 ∪ C2).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p
        simp only [C1, C2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          hopp_eq p.1 p.2]
        tauto
      rw [hsum_eq, Finset.card_union_of_disjoint hdisjC, hC2_card]; push_cast
      linarith [hexp A hA_le]
    nlinarith [show (0 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 0 < N)]
  -- Sum `hper_r` weighted by `Δ r ≥ 0` and divide by `N²`!
  have htot : (∑ u : Fin N, ∑ v : Fin N, |g u - g v|) ≤
      (4 * (N : ℝ)) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2), |g p.1 - g p.2| := by
    have hL_rew : (∑ u : Fin N, ∑ v : Fin N, |g u - g v|) =
        ∑ r : Fin (N - 1), Δ r *
          ∑ u : Fin N, ∑ v : Fin N,
            if (u ∈ leftSet r ∧ v ∉ leftSet r) ∨ (v ∈ leftSet r ∧ u ∉ leftSet r)
            then (1 : ℝ) else 0 := by
      simp_rw [habs_eq]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext v
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    have hR_rew : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2),
          |g p.1 - g p.2|) =
        ∑ r : Fin (N - 1), Δ r *
          ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2),
            if (p.1 ∈ leftSet r ∧ p.2 ∉ leftSet r) ∨ (p.2 ∈ leftSet r ∧ p.1 ∉ leftSet r)
            then (1 : ℝ) else 0 := by
      simp_rw [habs_eq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hL_rew, hR_rew, Finset.mul_sum]
    apply Finset.sum_le_sum; intro r _
    have h1 := mul_le_mul_of_nonneg_left (hper_r r) (hΔ_nn r)
    linarith [show Δ r * (4 * (N : ℝ) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2),
        if (p.1 ∈ leftSet r ∧ p.2 ∉ leftSet r) ∨ (p.2 ∈ leftSet r ∧ p.1 ∉ leftSet r)
        then (1 : ℝ) else 0) =
      4 * (N : ℝ) * (Δ r *
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2),
        if (p.1 ∈ leftSet r ∧ p.2 ∉ leftSet r) ∨ (p.2 ∈ leftSet r ∧ p.1 ∉ leftSet r)
        then (1 : ℝ) else 0) by ring]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLS : lineSpread (uniformProb N (by omega)) g =
      (∑ u : Fin N, ∑ v : Fin N, |g u - g v|) / ((N : ℝ) ^ 2) := by
    unfold lineSpread uniformProb
    change (∑ u : Fin N, ∑ v : Fin N, (1 / (N : ℝ)) * (1 / (N : ℝ)) * |g u - g v|) = _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by field_simp [ne_of_gt hN_pos]
  rw [hLS, div_le_iff₀ (sq_pos_of_pos hN_pos)]
  have heq : 4 / (N : ℝ) *
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2), |g p.1 - g p.2|) *
      (N : ℝ) ^ 2 =
      4 * (N : ℝ) *
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => F.Adj p.1 p.2), |g p.1 - g p.2| := by
    field_simp [ne_of_gt hN_pos]
  linarith

/-- **Average `L₁` Distortion Lower Bound on Bounded-Degree Expanders**:
for any connected `F : SimpleGraph (Fin N₀)` (`2 ≤ N₀`) with max degree `≤ 32` and edge
expansion `≥ 1 / 4`, under uniform measure `μ_unif` and unit vertex lengths `ℓ₁ ≡ 1`:
1. `Real.log (N₀ / 2) / 8 ≤ avgVertexDist F μ_unif ℓ₁`, and
2. `l1Spread μ_unif φ ≤ 128` for EVERY `IsL1EdgeVertexLip F ℓ₁ φ`. -/
theorem expander_L1_avgDistortion_ge {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    {F : SimpleGraph (Fin N₀)} [DecidableRel F.Adj]
    (hconn : F.Connected) (hdeg : ∀ u : Fin N₀, F.degree u ≤ 32)
    (hexp : ∀ S : Finset (Fin N₀), S.card ≤ N₀ / 2 →
      (S.card : ℝ) / 4 ≤
        ((Finset.univ.filter (fun p : Fin N₀ × Fin N₀ =>
          p.1 ∈ S ∧ p.2 ∉ S ∧ F.Adj p.1 p.2)).card : ℝ)) :
    let μ := uniformProb N₀ (by omega)
    let ℓ₁ : Fin N₀ → ℝ := fun _ => 1
    Real.log ((N₀ : ℝ) / 2) / 8 ≤ avgVertexDist F μ ℓ₁ ∧
    ∀ (d : ℕ) (φ : Fin N₀ → Fin d → ℝ),
      IsL1EdgeVertexLip F ℓ₁ φ → l1Spread μ φ ≤ 128 := by
  classical
  intro μ ℓ₁
  have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hℓ₁ : ∀ u : Fin N₀, 0 ≤ ℓ₁ u := fun _ => zero_le_one
  constructor
  · -- Part 1: `Real.log (N₀ / 2) / 8 ≤ avgVertexDist F μ ℓ₁`.
    have hlog33_pos : 0 < Real.log 33 := Real.log_pos (by norm_num)
    have hlog33_le4 : Real.log 33 ≤ 4 := by
      have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have he4 : (33 : ℝ) ≤ Real.exp 4 := by
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        have hpow : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
        nlinarith [show (2.7 : ℝ) ^ 4 = 53.1441 by norm_num]
      calc Real.log 33 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) he4
        _ = 4 := Real.log_exp 4
    let R : ℕ := Nat.floor (Real.log ((N₀ : ℝ) / 2) / Real.log 33)
    have hlogN2_nn : 0 ≤ Real.log ((N₀ : ℝ) / 2) :=
      Real.log_nonneg (by
        rw [one_le_div (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast hN₀)
    have h33R_le : ((33 ^ R : ℕ) : ℝ) ≤ (N₀ : ℝ) / 2 := by
      have hR_le : (R : ℝ) ≤ Real.log ((N₀ : ℝ) / 2) / Real.log 33 :=
        Nat.floor_le (div_nonneg hlogN2_nn (le_of_lt hlog33_pos))
      have hmul : (R : ℝ) * Real.log 33 ≤ Real.log ((N₀ : ℝ) / 2) :=
        (le_div_iff₀ hlog33_pos).mp hR_le
      have hexp_le := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (by positivity : (0 : ℝ) < (N₀ : ℝ) / 2),
        ← Real.log_pow, Real.exp_log (by positivity : (0 : ℝ) < (33 : ℝ) ^ R)] at hexp_le
      exact_mod_cast hexp_le
    -- For every `u`, at least `N₀ / 2` vertices `v` have `vertexDist F ℓ₁ u v ≥ R + 1`.
    have hper_u : ∀ u : Fin N₀,
        ((N₀ : ℝ) / 2) * ((R : ℝ) + 1) ≤ ∑ v : Fin N₀, vertexDist F ℓ₁ u v := by
      intro u
      let B : Finset (Fin N₀) :=
        Finset.univ.filter (fun v : Fin N₀ => ∃ p : F.Walk u v, p.length ≤ R)
      have hB_le : (B.card : ℝ) ≤ (N₀ : ℝ) / 2 :=
        (by exact_mod_cast card_hopBall_le F hdeg u R : (B.card : ℝ) ≤ ((33 ^ R : ℕ) : ℝ)).trans
          h33R_le
      have hBc_ge : (N₀ : ℝ) / 2 ≤ (Bᶜ.card : ℝ) := by
        have hsum : B.card + Bᶜ.card = N₀ := by
          rw [Finset.card_add_card_compl, Fintype.card_fin]
        have hsumR : (B.card : ℝ) + (Bᶜ.card : ℝ) = (N₀ : ℝ) := by exact_mod_cast hsum
        linarith
      have hfar : ∀ v ∈ Bᶜ, (R : ℝ) + 1 ≤ vertexDist F ℓ₁ u v := by
        intro v hv
        have hnotB : ∀ p : F.Walk u v, R + 1 ≤ p.length := fun p => by
          by_contra hlt
          exact (Finset.mem_compl.mp hv)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, p, by omega⟩)
        obtain ⟨p₀⟩ := hconn u v
        unfold vertexDist
        refine le_csInf ⟨vertexPathLen ℓ₁ p₀, p₀, rfl⟩ ?_
        rintro _ ⟨p, rfl⟩
        rw [vertexPathLen_ones p]
        exact_mod_cast hnotB p
      calc ((N₀ : ℝ) / 2) * ((R : ℝ) + 1)
          ≤ (Bᶜ.card : ℝ) * ((R : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hBc_ge (by positivity)
        _ = ∑ _v ∈ Bᶜ, ((R : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Bᶜ, vertexDist F ℓ₁ u v := Finset.sum_le_sum hfar
        _ ≤ ∑ v : Fin N₀, vertexDist F ℓ₁ u v :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bᶜ)
              (fun v _ _ => vertexDist_nonneg F hℓ₁ u v)
    have havg_ge : ((R : ℝ) + 1) / 2 ≤ avgVertexDist F μ ℓ₁ := by
      unfold avgVertexDist μ uniformProb
      change ((R : ℝ) + 1) / 2 ≤
        ∑ u : Fin N₀, ∑ v : Fin N₀, 1 / (N₀ : ℝ) * (1 / (N₀ : ℝ)) * vertexDist F ℓ₁ u v
      have hrew : (∑ u : Fin N₀, ∑ v : Fin N₀,
            1 / (N₀ : ℝ) * (1 / (N₀ : ℝ)) * vertexDist F ℓ₁ u v) =
          (∑ u : Fin N₀, ∑ v : Fin N₀, vertexDist F ℓ₁ u v) / ((N₀ : ℝ) ^ 2) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun v _ => by field_simp [ne_of_gt hN_pos]
      rw [hrew, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hN_pos)]
      have hsum_all : (N₀ : ℝ) * (((N₀ : ℝ) / 2) * ((R : ℝ) + 1)) ≤
          ∑ u : Fin N₀, ∑ v : Fin N₀, vertexDist F ℓ₁ u v := by
        calc (N₀ : ℝ) * (((N₀ : ℝ) / 2) * ((R : ℝ) + 1))
            = ∑ _u : Fin N₀, ((N₀ : ℝ) / 2) * ((R : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ u : Fin N₀, ∑ v : Fin N₀, vertexDist F ℓ₁ u v :=
              Finset.sum_le_sum fun u _ => hper_u u
      linarith [show ((R : ℝ) + 1) * (N₀ : ℝ) ^ 2 =
        2 * ((N₀ : ℝ) * (((N₀ : ℝ) / 2) * ((R : ℝ) + 1))) by ring]
    have hR1_ge : Real.log ((N₀ : ℝ) / 2) / 4 ≤ (R : ℝ) + 1 := by
      have h1 : Real.log ((N₀ : ℝ) / 2) / Real.log 33 < (R : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : Real.log ((N₀ : ℝ) / 2) / 4 ≤ Real.log ((N₀ : ℝ) / 2) / Real.log 33 :=
        div_le_div_of_nonneg_left hlogN2_nn hlog33_pos hlog33_le4
      linarith
    linarith
  · -- Part 2: `l1Spread μ φ ≤ 128` for every `IsL1EdgeVertexLip F ℓ₁ φ`.
    intro d φ hLip
    rw [l1Spread_eq_sum_lineSpread]
    let E_dir : Finset (Fin N₀ × Fin N₀) :=
      Finset.univ.filter (fun p : Fin N₀ × Fin N₀ => F.Adj p.1 p.2)
    have hsum1 : (∑ j : Fin d, lineSpread μ (fun u => φ u j)) ≤
        (4 / (N₀ : ℝ)) * ∑ p ∈ E_dir, ∑ j : Fin d, |φ p.1 j - φ p.2 j| := by
      calc ∑ j : Fin d, lineSpread μ (fun u => φ u j)
          ≤ ∑ j : Fin d, (4 / (N₀ : ℝ)) * ∑ p ∈ E_dir, |φ p.1 j - φ p.2 j| :=
            Finset.sum_le_sum fun j _ => expander_lineSpread_le hN₀ hexp (fun u => φ u j)
        _ = (4 / (N₀ : ℝ)) * ∑ j : Fin d, ∑ p ∈ E_dir, |φ p.1 j - φ p.2 j| := by
            rw [← Finset.mul_sum]
        _ = (4 / (N₀ : ℝ)) * ∑ p ∈ E_dir, ∑ j : Fin d, |φ p.1 j - φ p.2 j| := by
            rw [Finset.sum_comm]
    have hsum2 : (∑ p ∈ E_dir, ∑ j : Fin d, |φ p.1 j - φ p.2 j|) ≤ (E_dir.card : ℝ) := by
      calc ∑ p ∈ E_dir, ∑ j : Fin d, |φ p.1 j - φ p.2 j|
          ≤ ∑ _p ∈ E_dir, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have h1 := hLip p.1 p.2 (Finset.mem_filter.mp hp).2
            dsimp only [ℓ₁] at h1; linarith
        _ = (E_dir.card : ℝ) := by simp
    have hE_dir_le : E_dir.card ≤ 32 * N₀ := by
      have hbi : E_dir.card = ∑ u : Fin N₀, F.degree u := by
        have h1 : E_dir.card =
            ∑ u : Fin N₀, (Finset.univ.filter (fun v : Fin N₀ => F.Adj u v)).card := by
          have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E_dir)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
          rw [hfib]
          apply Finset.sum_congr rfl; intro u _
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            have hmem := Finset.mem_filter.mp hp
            have hfst : p.1 = u := hmem.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst ▸ (Finset.mem_filter.mp hmem.1).2⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            exact Prod.ext
              ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
          · intro v hv
            exact ⟨(u, v), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩, rfl⟩
        rw [h1]
        apply Finset.sum_congr rfl; intro u _
        rw [← F.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hbi]
      calc ∑ u : Fin N₀, F.degree u
          ≤ ∑ _u : Fin N₀, 32 := Finset.sum_le_sum fun u _ => hdeg u
        _ = 32 * N₀ := by simp [mul_comm]
    have hE_dir_R : (E_dir.card : ℝ) ≤ 32 * (N₀ : ℝ) := by exact_mod_cast hE_dir_le
    calc ∑ j : Fin d, lineSpread μ (fun u => φ u j)
        ≤ (4 / (N₀ : ℝ)) * (E_dir.card : ℝ) :=
          hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      _ ≤ (4 / (N₀ : ℝ)) * (32 * (N₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hE_dir_R (by positivity)
      _ = 128 := by field_simp [ne_of_gt hN_pos]; ring

end BoundedDegExpander

/-! ## Section 3: 1-Subdivision Graph & Isometric Induced-Minor Embedding -/

section Subdiv1Isometry

/-- The 1-subdivision `F^{(1)}` of a finite simple graph `F : SimpleGraph (Fin N₀)`,
represented on `Fin (N₀ + F.edgeFinset.card)` where vertices `0..N₀-1` are the original vertices
and vertices `N₀..N₀ + |E(F)| - 1` are the edge-subdivision vertices. -/
noncomputable def subdiv1Graph {N₀ : ℕ} (F : SimpleGraph (Fin N₀)) [DecidableRel F.Adj] :
    SimpleGraph (Fin (N₀ + F.edgeFinset.card)) where
  Adj u v :=
    let eE : Fin F.edgeFinset.card ≃ {e : Sym2 (Fin N₀) // e ∈ F.edgeFinset} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe F.edgeFinset)).symm
    (∃ (hu : u.val < N₀) (hv : N₀ ≤ v.val),
      (⟨u.val, hu⟩ : Fin N₀) ∈ (eE ⟨v.val - N₀, by omega⟩).1) ∨
    (∃ (hv : v.val < N₀) (hu : N₀ ≤ u.val),
      (⟨v.val, hv⟩ : Fin N₀) ∈ (eE ⟨u.val - N₀, by omega⟩).1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

/-- Edge-count bound on `subdiv1Graph F`: every subdivision vertex has degree 2, so
`(subdiv1Graph F).edgeFinset.card ≤ 2 * F.edgeFinset.card`. -/
lemma subdiv1Graph_edgeFinset_card_le {N₀ : ℕ} (F : SimpleGraph (Fin N₀)) [DecidableRel F.Adj]
    [DecidableRel (subdiv1Graph F).Adj] :
    (subdiv1Graph F).edgeFinset.card ≤ 2 * F.edgeFinset.card := by
  classical
  let eE : Fin F.edgeFinset.card ≃ {e : Sym2 (Fin N₀) // e ∈ F.edgeFinset} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe F.edgeFinset)).symm
  -- Every edge of `subdiv1Graph F` has one endpoint `< N₀` and one `≥ N₀`, so the total degree
  -- sum of `subdiv1Graph F` is `2 * ∑_{i : Fin |E|} deg(subv i) ≤ 4 * |E|`.
  have hsub_deg : ∀ i : Fin F.edgeFinset.card,
      (subdiv1Graph F).degree ⟨N₀ + i.val, by omega⟩ ≤ 2 := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    induction he : (eE i).1 using Sym2.ind with
    | _ x y =>
      have hsub : (subdiv1Graph F).neighborFinset ⟨N₀ + i.val, by omega⟩ ⊆
          {⟨x.val, by omega⟩, ⟨y.val, by omega⟩} := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rcases hw with ⟨h1, _, _⟩ | ⟨hw_lt, _, hmem⟩
        · dsimp only at h1; omega
        · have hidx : (⟨(⟨N₀ + i.val, by omega⟩ : Fin (N₀ + F.edgeFinset.card)).val - N₀,
              by omega⟩ : Fin F.edgeFinset.card) = i := Fin.ext (by dsimp only; omega)
          rw [hidx, he] at hmem
          rcases Sym2.mem_iff.mp hmem with hwx | hwy
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by simpa using congrArg Fin.val hwx)))
          · exact Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by simpa using congrArg Fin.val hwy))))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  -- Each edge of `subdiv1Graph F` is uniquely incident to a vertex `≥ N₀`.
  let fB : Fin F.edgeFinset.card → Finset (Sym2 (Fin (N₀ + F.edgeFinset.card))) := fun i =>
    ((subdiv1Graph F).neighborFinset ⟨N₀ + i.val, by omega⟩).image
      (fun w => s(⟨N₀ + i.val, by omega⟩, w))
  have hcard_le : (subdiv1Graph F).edgeFinset.card ≤
      ∑ i : Fin F.edgeFinset.card,
        ((subdiv1Graph F).neighborFinset ⟨N₀ + i.val, by omega⟩).card := by
    have hsub : (subdiv1Graph F).edgeFinset ⊆ Finset.univ.biUnion fB := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : (subdiv1Graph F).Adj u v := SimpleGraph.mem_edgeFinset.mp he
        rcases hadj with ⟨hu_lt, hv_ge, hmem⟩ | ⟨hv_lt, hu_ge, hmem⟩
        · let i : Fin F.edgeFinset.card := ⟨v.val - N₀, by omega⟩
          have hv_eq : (⟨N₀ + i.val, by omega⟩ : Fin (N₀ + F.edgeFinset.card)) = v :=
            Fin.ext (by dsimp only [i]; omega)
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨u, ?_, ?_⟩⟩
          · rw [SimpleGraph.mem_neighborFinset, hv_eq]
            exact Or.inr ⟨hu_lt, hv_ge, hmem⟩
          · rw [hv_eq, Sym2.eq_swap]
        · let i : Fin F.edgeFinset.card := ⟨u.val - N₀, by omega⟩
          have hu_eq : (⟨N₀ + i.val, by omega⟩ : Fin (N₀ + F.edgeFinset.card)) = u :=
            Fin.ext (by dsimp only [i]; omega)
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨v, ?_, ?_⟩⟩
          · rw [SimpleGraph.mem_neighborFinset, hu_eq]
            exact Or.inr ⟨hv_lt, hu_ge, hmem⟩
          · rw [hu_eq]
    calc (subdiv1Graph F).edgeFinset.card
        ≤ (Finset.univ.biUnion fB).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin F.edgeFinset.card, (fB i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin F.edgeFinset.card,
            ((subdiv1Graph F).neighborFinset ⟨N₀ + i.val, by omega⟩).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hdeg_eq : (∑ i : Fin F.edgeFinset.card,
        ((subdiv1Graph F).neighborFinset ⟨N₀ + i.val, by omega⟩).card) =
      ∑ i : Fin F.edgeFinset.card, (subdiv1Graph F).degree ⟨N₀ + i.val, by omega⟩ :=
    Finset.sum_congr rfl fun i _ => SimpleGraph.card_neighborFinset_eq_degree _ _
  calc (subdiv1Graph F).edgeFinset.card
      ≤ ∑ i : Fin F.edgeFinset.card,
          (subdiv1Graph F).degree ⟨N₀ + i.val, by omega⟩ := hcard_le.trans_eq hdeg_eq
    _ ≤ ∑ _i : Fin F.edgeFinset.card, 2 := Finset.sum_le_sum fun i _ => hsub_deg i
    _ = 2 * F.edgeFinset.card := by simp [mul_comm]

/-- Helper: every connected simple graph `F` on `Fin N₀` has unit-weight diameter `< N₀`. -/
private lemma vertexDist_ones_le_card {N₀ : ℕ} {F : SimpleGraph (Fin N₀)}
    (hconn : F.Connected) (x y : Fin N₀) :
    vertexDist F (fun _ => 1) x y ≤ (N₀ : ℝ) := by
  obtain ⟨p⟩ := hconn x y
  let q := p.toPath
  have hlen : q.1.length < N₀ := by
    have h1 := q.2.length_lt
    simpa [Fintype.card_fin] using h1
  calc vertexDist F (fun _ => 1) x y
      ≤ vertexPathLen (fun _ => 1) q.1 := vertexDist_le_walkLen F (fun _ => zero_le_one) q.1
    _ = (q.1.length : ℝ) := vertexPathLen_ones q.1
    _ ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hlen

/-- **Exact Isometric 1-Subdivision Embedding**:
if `F : SimpleGraph (Fin N₀)` (`2 ≤ N₀`, connected) satisfies `IsInducedMinorOf (subdiv1Graph F) Γ`,
then there exist a connected induced subgraph `Γ_U := Γ.comap ι` (`ι : Fin k ↪ Fin n`),
an injective representative map `rep : Fin N₀ → Fin k`, a projection `proj : Fin k → Fin N₀`,
and nonnegative vertex lengths `w : Fin k → ℝ` such that:
1. `∀ x y : Fin N₀, vertexDist Γ_U w (rep x) (rep y) = vertexDist F (fun _ => 1) x y`
   (EXACT isometry!), and
2. `∀ v : Fin k, vertexDist Γ_U w v (rep (proj v)) ≤ 1`. -/
theorem subdiv1_inducedMinor_isometric_embed {N₀ n : ℕ} (hN₀ : 2 ≤ N₀)
    {F : SimpleGraph (Fin N₀)} [DecidableRel F.Adj] (hconnF : F.Connected)
    {Γ : SimpleGraph (Fin n)} (hminor : IsInducedMinorOf (subdiv1Graph F) Γ) :
    ∃ (k : ℕ) (ι : Fin k ↪ Fin n) (rep : Fin N₀ → Fin k) (proj : Fin k → Fin N₀)
      (w : Fin k → ℝ),
      (Γ.comap ι).Connected ∧
      Function.Injective rep ∧
      (∀ v : Fin k, 0 ≤ w v) ∧
      (∀ x y : Fin N₀,
        vertexDist (Γ.comap ι) w (rep x) (rep y) = vertexDist F (fun _ => 1) x y) ∧
      (∀ v : Fin k, vertexDist (Γ.comap ι) w v (rep (proj v)) ≤ 1) := by
  classical
  let mF := F.edgeFinset.card
  let eE : Fin mF ≃ {e : Sym2 (Fin N₀) // e ∈ F.edgeFinset} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe F.edgeFinset)).symm
  obtain ⟨B, hB_ne, hB_disj, hB_conn, hB_adj⟩ := hminor
  let orig : Fin N₀ → Fin (N₀ + mF) := fun x => ⟨x.val, by omega⟩
  let subv : Fin mF → Fin (N₀ + mF) := fun i => ⟨N₀ + i.val, by omega⟩
  let Vset : Fin N₀ → Finset (Fin n) := fun x => B (orig x)
  let Eset : Fin mF → Finset (Fin n) := fun i => B (subv i)
  -- For each edge `i : Fin mF`, extract its two distinct endpoints `(ep1 i, ep2 i)` in `F`.
  have hep_ex : ∀ i : Fin mF, ∃ x y : Fin N₀, x ≠ y ∧ (eE i).1 = s(x, y) := fun i => by
    have hmem : (eE i).1 ∈ F.edgeFinset := (eE i).2
    induction he : (eE i).1 using Sym2.ind with
    | _ x y =>
      rw [he] at hmem
      have hadj : F.Adj x y := SimpleGraph.mem_edgeFinset.mp hmem
      exact ⟨x, y, hadj.ne, rfl⟩
  let ep1 : Fin mF → Fin N₀ := fun i => (hep_ex i).choose
  let ep2 : Fin mF → Fin N₀ := fun i => (hep_ex i).choose_spec.choose
  have hep_ne : ∀ i : Fin mF, ep1 i ≠ ep2 i := fun i => (hep_ex i).choose_spec.choose_spec.1
  have hep_eq : ∀ i : Fin mF, (eE i).1 = s(ep1 i, ep2 i) := fun i =>
    (hep_ex i).choose_spec.choose_spec.2
  have hep_adjF : ∀ i : Fin mF, F.Adj (ep1 i) (ep2 i) := fun i => by
    have hmem := (eE i).2
    rw [hep_eq i] at hmem
    exact SimpleGraph.mem_edgeFinset.mp hmem
  -- Exact adjacency between `Vset x` and `Eset i`.
  have hVE_adj : ∀ (x : Fin N₀) (i : Fin mF),
      (∃ u ∈ Vset x, ∃ v ∈ Eset i, Γ.Adj u v) ↔ (x = ep1 i ∨ x = ep2 i) := by
    intro x i
    have hne : orig x ≠ subv i := fun h => by
      have := congrArg Fin.val h; dsimp only [orig, subv] at this; omega
    rw [← hB_adj (orig x) (subv i) hne]
    constructor
    · rintro (⟨h1, h2, hmem⟩ | ⟨h1, h2, _⟩)
      · have hidx : (⟨(subv i).val - N₀, by dsimp only [subv]; omega⟩ : Fin mF) = i :=
          Fin.ext (by dsimp only [subv]; omega)
        rw [hidx, hep_eq i] at hmem
        exact Sym2.mem_iff.mp hmem
      · dsimp only [orig, subv] at h1 h2; omega
    · intro hxy
      refine Or.inl ⟨x.isLt, by dsimp only [subv]; omega, ?_⟩
      have hidx : (⟨(subv i).val - N₀, by dsimp only [subv]; omega⟩ : Fin mF) = i :=
        Fin.ext (by dsimp only [subv]; omega)
      rw [hidx, hep_eq i]
      exact Sym2.mem_iff.mpr hxy
  -- No edges between distinct `Vset x`, `Vset y` or distinct `Eset i`, `Eset j`.
  have hVV_no : ∀ x y : Fin N₀, x ≠ y → ∀ u ∈ Vset x, ∀ v ∈ Vset y, ¬ Γ.Adj u v := by
    intro x y hxy u hu v hv hadj
    have hne : orig x ≠ orig y := fun h => hxy (Fin.ext (by simpa [orig] using congrArg Fin.val h))
    have h1 := (hB_adj (orig x) (orig y) hne).mpr ⟨u, hu, v, hv, hadj⟩
    rcases h1 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> (dsimp only [orig] at h2; omega)
  have hEE_no : ∀ i j : Fin mF, i ≠ j → ∀ u ∈ Eset i, ∀ v ∈ Eset j, ¬ Γ.Adj u v := by
    intro i j hij u hu v hv hadj
    have hne : subv i ≠ subv j := fun h => hij (Fin.ext (by
      have := congrArg Fin.val h; dsimp only [subv] at this; omega))
    have h1 := (hB_adj (subv i) (subv j) hne).mpr ⟨u, hu, v, hv, hadj⟩
    rcases h1 with ⟨h1', _, _⟩ | ⟨h1', _, _⟩ <;> (dsimp only [subv] at h1'; omega)
  -- For each edge `i : Fin mF`, choose a MINIMUM-LENGTH walk `P_i` in `Γ.induce (Eset i)`
  -- between `N(Vset (ep1 i)) ∩ Eset i` and `N(Vset (ep2 i)) ∩ Eset i`!
  let end1 : Fin mF → Finset (Fin n) := fun i =>
    (Eset i).filter (fun v => ∃ u ∈ Vset (ep1 i), Γ.Adj u v)
  let end2 : Fin mF → Finset (Fin n) := fun i =>
    (Eset i).filter (fun v => ∃ u ∈ Vset (ep2 i), Γ.Adj u v)
  have hend1_ne : ∀ i, (end1 i).Nonempty := fun i => by
    obtain ⟨u, hu, v, hv, hadj⟩ := (hVE_adj (ep1 i) i).mpr (Or.inl rfl)
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, u, hu, hadj⟩⟩
  have hend2_ne : ∀ i, (end2 i).Nonempty := fun i => by
    obtain ⟨u, hu, v, hv, hadj⟩ := (hVE_adj (ep2 i) i).mpr (Or.inr rfl)
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, u, hu, hadj⟩⟩
  -- Existence of a shortest walk in `Γ.induce (Eset i)` from `end1 i` to `end2 i`.
  have hminWalk_ex : ∀ i : Fin mF,
      ∃ (a b : {v : Fin n // v ∈ Eset i})
        (p : (Γ.induce {v : Fin n | v ∈ Eset i}).Walk a b),
        a.1 ∈ end1 i ∧ b.1 ∈ end2 i ∧ p.IsPath ∧
        ∀ (a' b' : {v : Fin n // v ∈ Eset i})
          (q : (Γ.induce {v : Fin n | v ∈ Eset i}).Walk a' b'),
          a'.1 ∈ end1 i → b'.1 ∈ end2 i → p.length ≤ q.length := by
    intro i
    let P_lens : Set ℕ := { len : ℕ |
      ∃ (a b : {v : Fin n // v ∈ Eset i})
        (p : (Γ.induce {v : Fin n | v ∈ Eset i}).Walk a b),
        a.1 ∈ end1 i ∧ b.1 ∈ end2 i ∧ p.length = len }
    have hP_ne : P_lens.Nonempty := by
      obtain ⟨a0, ha0⟩ := hend1_ne i
      obtain ⟨b0, hb0⟩ := hend2_ne i
      have haE : a0 ∈ Eset i := (Finset.mem_filter.mp ha0).1
      have hbE : b0 ∈ Eset i := (Finset.mem_filter.mp hb0).1
      obtain ⟨p⟩ := hB_conn (subv i) ⟨a0, haE⟩ ⟨b0, hbE⟩
      exact ⟨p.length, ⟨a0, haE⟩, ⟨b0, hbE⟩, p, ha0, hb0, rfl⟩
    let Lmin := Nat.find hP_ne
    obtain ⟨a, b, p, ha, hb, hp_len⟩ := Nat.find_spec hP_ne
    let p' := p.bypass
    have hp'_le : p'.length ≤ p.length := SimpleGraph.Walk.length_bypass_le_length p
    have hp'_ge : Lmin ≤ p'.length := Nat.find_min' hP_ne ⟨a, b, p', ha, hb, rfl⟩
    have hp'_eq : p'.length = Lmin := le_antisymm (hp'_le.trans_eq hp_len) hp'_ge
    refine ⟨a, b, p', ha, hb, p.bypass_isPath, fun a' b' q ha' hb' => ?_⟩
    rw [hp'_eq]
    exact Nat.find_min' hP_ne ⟨a', b', q, ha', hb', rfl⟩
  let aP : ∀ i : Fin mF, {v : Fin n // v ∈ Eset i} := fun i => (hminWalk_ex i).choose
  let bP : ∀ i : Fin mF, {v : Fin n // v ∈ Eset i} := fun i => (hminWalk_ex i).choose_spec.choose
  let wP : ∀ i : Fin mF, (Γ.induce {v : Fin n | v ∈ Eset i}).Walk (aP i) (bP i) :=
    fun i => (hminWalk_ex i).choose_spec.choose_spec.choose
  have haP_mem : ∀ i, (aP i).1 ∈ end1 i :=
    fun i => (hminWalk_ex i).choose_spec.choose_spec.choose_spec.1
  have hbP_mem : ∀ i, (bP i).1 ∈ end2 i :=
    fun i => (hminWalk_ex i).choose_spec.choose_spec.choose_spec.2.1
  have hwP_path : ∀ i, (wP i).IsPath :=
    fun i => (hminWalk_ex i).choose_spec.choose_spec.choose_spec.2.2.1
  have hwP_min : ∀ i (a' b' : {v : Fin n // v ∈ Eset i})
      (q : (Γ.induce {v : Fin n | v ∈ Eset i}).Walk a' b'),
      a'.1 ∈ end1 i → b'.1 ∈ end2 i → (wP i).length ≤ q.length :=
    fun i => (hminWalk_ex i).choose_spec.choose_spec.choose_spec.2.2.2
  -- Vertex finset `Sset i ⊆ Eset i` of the shortest path `wP i`.
  let Sset : Fin mF → Finset (Fin n) := fun i =>
    ((wP i).support.map Subtype.val).toFinset
  have hSset_sub : ∀ i, Sset i ⊆ Eset i := fun i v hv => by
    rw [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w, _, rfl⟩ := hv; exact w.2
  have hSset_card : ∀ i, (Sset i).card = (wP i).length + 1 := fun i => by
    have hnodup : ((wP i).support.map Subtype.val).Nodup :=
      (hwP_path i).support_nodup.map Subtype.val_injective
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, SimpleGraph.Walk.length_support]
  have hSset_pos : ∀ i, 0 < (Sset i).card := fun i => by rw [hSset_card i]; omega
  -- Total induced vertex subset `U := (⋃_x Vset x) ∪ (⋃_i Sset i)`.
  let U : Finset (Fin n) :=
    (Finset.univ.biUnion Vset) ∪ (Finset.univ.biUnion Sset)
  let k : ℕ := U.card
  let eU : Fin k ≃ {v : Fin n // v ∈ U} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let ι : Fin k ↪ Fin n :=
    ⟨fun a => (eU a).1, fun a b h => eU.injective (Subtype.ext h)⟩
  let ΓU : SimpleGraph (Fin k) := Γ.comap ι
  -- Helper: lift any vertex `v ∈ U` back to `Fin k`.
  let toK : ∀ {v : Fin n}, v ∈ U → Fin k := fun {v} hv => eU.symm ⟨v, hv⟩
  have htoK_val : ∀ {v : Fin n} (hv : v ∈ U), ι (toK hv) = v := fun hv => by
    dsimp only [ι, toK, Function.Embedding.coeFn_mk]
    exact congrArg Subtype.val (eU.apply_symm_apply _)
  -- Disjointness between `Vset x` and `Sset i` (inherited from `hB_disj`).
  have hVS_disj : ∀ x i, Disjoint (Vset x) (Sset i) := fun x i =>
    (hB_disj (orig x) (subv i) (fun h => by
      have := congrArg Fin.val h; dsimp only [orig, subv] at this; omega)).mono_right (hSset_sub i)
  have hSS_disj : ∀ i j, i ≠ j → Disjoint (Sset i) (Sset j) := fun i j hij =>
    (hB_disj (subv i) (subv j) (fun h => hij (Fin.ext (by
      have := congrArg Fin.val h; dsimp only [subv] at this; omega)))).mono
      (hSset_sub i) (hSset_sub j)
  have hVV_disj : ∀ x y, x ≠ y → Disjoint (Vset x) (Vset y) := fun x y hxy =>
    hB_disj (orig x) (orig y) (fun h => hxy (Fin.ext (by
      have := congrArg Fin.val h; dsimp only [orig] at this; exact this)))
  -- Membership helpers in `U`.
  have hV_sub_U : ∀ x, Vset x ⊆ U := fun x =>
    (Finset.subset_biUnion_of_mem Vset (Finset.mem_univ x)).trans Finset.subset_union_left
  have hS_sub_U : ∀ i, Sset i ⊆ U := fun i =>
    (Finset.subset_biUnion_of_mem Sset (Finset.mem_univ i)).trans Finset.subset_union_right
  -- Vertex weight `w`: `0` on `Vset x`, `1 / (Sset i).card` on `Sset i`.
  let w : Fin k → ℝ := fun a =>
    if h : ∃ i : Fin mF, ι a ∈ Sset i then 1 / ((Sset h.choose).card : ℝ) else 0
  have hw_nn : ∀ a : Fin k, 0 ≤ w a := fun a => by
    dsimp only [w]; split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hw_V : ∀ (a : Fin k) (x : Fin N₀), ι a ∈ Vset x → w a = 0 := fun a x hx => by
    dsimp only [w]; rw [dif_neg]
    rintro ⟨i, hi⟩
    exact Finset.disjoint_left.mp (hVS_disj x i) hx hi
  have hw_S : ∀ (a : Fin k) (i : Fin mF), ι a ∈ Sset i → w a = 1 / ((Sset i).card : ℝ) := by
    intro a i hi
    dsimp only [w]; rw [dif_pos ⟨i, hi⟩]
    have heq : (Exists.choose (⟨i, hi⟩ : ∃ j : Fin mF, ι a ∈ Sset j)) = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hSS_disj _ i hne)
        (Exists.choose_spec (⟨i, hi⟩ : ∃ j : Fin mF, ι a ∈ Sset j)) hi
    rw [heq]
  -- Pick one representative `rep x : Fin k` in each `Vset x`.
  let rep : Fin N₀ → Fin k := fun x => toK (hV_sub_U x (hB_ne (orig x)).choose_spec)
  have hrep_mem : ∀ x : Fin N₀, ι (rep x) ∈ Vset x := fun x => by
    dsimp only [rep]; rw [htoK_val]; exact (hB_ne (orig x)).choose_spec
  have hrep_inj : Function.Injective rep := fun x y hxy => by
    by_contra hne
    exact Finset.disjoint_left.mp (hVV_disj x y hne) (hrep_mem x) (hxy ▸ hrep_mem y)
  -- Projection `proj : Fin k → Fin N₀`.
  let proj : Fin k → Fin N₀ := fun a =>
    if h : ∃ x : Fin N₀, ι a ∈ Vset x then h.choose
    else if h2 : ∃ i : Fin mF, ι a ∈ Sset i then ep1 h2.choose
    else ⟨0, by omega⟩
  -- Walk lifting inside `Vset x` (total `w`-length `= 0`!).
  have hV_walk0 : ∀ (x : Fin N₀) (a b : Fin k), ι a ∈ Vset x → ι b ∈ Vset x →
      ∃ p : ΓU.Walk a b, vertexPathLen w p = 0 := by
    intro x a b ha hb
    obtain ⟨q⟩ := hB_conn (orig x) ⟨ι a, ha⟩ ⟨ι b, hb⟩
    have hlift : ∀ {s t : {v : Fin n // v ∈ Vset x}}
        (r : (Γ.induce {v : Fin n | v ∈ Vset x}).Walk s t),
        ∃ p : ΓU.Walk (toK (hV_sub_U x s.2)) (toK (hV_sub_U x t.2)), vertexPathLen w p = 0 := by
      intro s t r
      induction r with
      | nil => exact ⟨.nil, rfl⟩
      | @cons s1 s2 s3 h12 r' ih =>
        obtain ⟨p', hp'⟩ := ih
        have hadjU : ΓU.Adj (toK (hV_sub_U x s1.2)) (toK (hV_sub_U x s2.2)) := by
          change Γ.Adj (ι (toK (hV_sub_U x s1.2))) (ι (toK (hV_sub_U x s2.2)))
          rw [htoK_val, htoK_val]; exact h12
        refine ⟨.cons hadjU p', ?_⟩
        unfold vertexPathLen
        rw [hw_V _ x (by rw [htoK_val]; exact s1.2),
            hw_V _ x (by rw [htoK_val]; exact s2.2), hp']
        ring
    obtain ⟨p, hp⟩ := hlift q
    have ha_eq : toK (hV_sub_U x ha) = a := ι.injective (htoK_val _)
    have hb_eq : toK (hV_sub_U x hb) = b := ι.injective (htoK_val _)
    have hcopy : ∀ {u1 u2 v1 v2 : Fin k}, u1 = u2 → v1 = v2 →
        (∃ r : ΓU.Walk u1 v1, vertexPathLen w r = 0) →
        ∃ r : ΓU.Walk u2 v2, vertexPathLen w r = 0 := by
      rintro _ _ _ _ rfl rfl h; exact h
    exact hcopy ha_eq hb_eq ⟨p, hp⟩
  -- Walk lifting along `wP i` (for any subwalk inside `Sset i`, `w`-length = `len / |Sset i|`).
  have hS_lift : ∀ (i : Fin mF) {s t : {v : Fin n // v ∈ Eset i}}
      (r : (Γ.induce {v : Fin n | v ∈ Eset i}).Walk s t)
      (hr : ∀ v ∈ r.support, v.1 ∈ Sset i),
      ∃ p : ΓU.Walk (toK (hS_sub_U i (hr s (SimpleGraph.Walk.start_mem_support r))))
        (toK (hS_sub_U i (hr t (SimpleGraph.Walk.end_mem_support r)))),
        vertexPathLen w p = (r.length : ℝ) / ((Sset i).card : ℝ) := by
    intro i s t r hr
    induction r with
    | nil => exact ⟨.nil, by simp [vertexPathLen]⟩
    | @cons s1 s2 s3 h12 r' ih =>
      have hs1 : s1.1 ∈ Sset i := hr s1 (SimpleGraph.Walk.start_mem_support _)
      have hr' : ∀ v ∈ r'.support, v.1 ∈ Sset i := fun v hv =>
        hr v (List.mem_cons_of_mem s1 hv)
      obtain ⟨p', hp'⟩ := ih hr'
      have hs2 : s2.1 ∈ Sset i := hr' s2 (SimpleGraph.Walk.start_mem_support r')
      have hadjU : ΓU.Adj (toK (hS_sub_U i hs1)) (toK (hS_sub_U i hs2)) := by
        change Γ.Adj (ι (toK (hS_sub_U i hs1))) (ι (toK (hS_sub_U i hs2)))
        rw [htoK_val, htoK_val]; exact h12
      refine ⟨.cons hadjU p', ?_⟩
      simp only [vertexPathLen]
      rw [hw_S _ i (by rw [htoK_val]; exact hs1),
          hw_S _ i (by rw [htoK_val]; exact hs2), hp']
      change (1 / ((Sset i).card : ℝ) + 1 / ((Sset i).card : ℝ)) / 2 +
          (r'.length : ℝ) / ((Sset i).card : ℝ) =
        ((r'.length + 1 : ℕ) : ℝ) / ((Sset i).card : ℝ)
      have hpos : ((Sset i).card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hSset_pos i))
      push_cast; field_simp [hpos]; ring
  -- Every edge `i : Fin mF` gives a walk from `rep (ep1 i)` to `rep (ep2 i)` of `w`-length `= 1`!
  have hedge_walk1 : ∀ i : Fin mF,
      ∃ p : ΓU.Walk (rep (ep1 i)) (rep (ep2 i)), vertexPathLen w p = 1 := by
    intro i
    obtain ⟨u1, hu1V, hu1a⟩ := (Finset.mem_filter.mp (haP_mem i)).2
    obtain ⟨u2, hu2V, hu2b⟩ := (Finset.mem_filter.mp (hbP_mem i)).2
    have hrS : ∀ v ∈ (wP i).support, v.1 ∈ Sset i := fun v hv =>
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
    obtain ⟨pS, hpS⟩ := hS_lift i (wP i) hrS
    let ka : Fin k := toK (hS_sub_U i (hrS (aP i) (SimpleGraph.Walk.start_mem_support _)))
    let kb : Fin k := toK (hS_sub_U i (hrS (bP i) (SimpleGraph.Walk.end_mem_support _)))
    let ku1 : Fin k := toK (hV_sub_U (ep1 i) hu1V)
    let ku2 : Fin k := toK (hV_sub_U (ep2 i) hu2V)
    obtain ⟨p1, hp1⟩ :=
      hV_walk0 (ep1 i) (rep (ep1 i)) ku1 (hrep_mem _) (by rw [htoK_val]; exact hu1V)
    obtain ⟨p2, hp2⟩ :=
      hV_walk0 (ep2 i) ku2 (rep (ep2 i)) (by rw [htoK_val]; exact hu2V) (hrep_mem _)
    have hstep1 : ΓU.Adj ku1 ka := by
      change Γ.Adj (ι ku1) (ι ka); dsimp only [ku1, ka]; rw [htoK_val, htoK_val]; exact hu1a
    have hstep2 : ΓU.Adj kb ku2 := by
      change Γ.Adj (ι kb) (ι ku2); dsimp only [kb, ku2]; rw [htoK_val, htoK_val]; exact hu2b.symm
    let p_all : ΓU.Walk (rep (ep1 i)) (rep (ep2 i)) :=
      p1.append (.cons hstep1 (pS.append (.cons hstep2 p2)))
    refine ⟨p_all, ?_⟩
    dsimp only [p_all]
    rw [vertexPathLen_append, hp1, zero_add]
    unfold vertexPathLen
    rw [vertexPathLen_append, hpS]
    unfold vertexPathLen
    have hka_S : ι ka ∈ Sset i := by
      dsimp only [ka]; rw [htoK_val]; exact hrS (aP i) (SimpleGraph.Walk.start_mem_support (wP i))
    have hkb_S : ι kb ∈ Sset i := by
      dsimp only [kb]; rw [htoK_val]; exact hrS (bP i) (SimpleGraph.Walk.end_mem_support (wP i))
    rw [hp2, add_zero,
        hw_V ku1 (ep1 i) (by dsimp only [ku1]; rw [htoK_val]; exact hu1V),
        hw_S ka i hka_S, hw_S kb i hkb_S,
        hw_V ku2 (ep2 i) (by dsimp only [ku2]; rw [htoK_val]; exact hu2V),
        hSset_card i]
    have hpos : (((wP i).length : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hpos]; ring
  -- Every vertex `a : Fin k` has a walk to `rep (proj a)` of `w`-length `≤ 1`!
  have hproj_walk : ∀ a : Fin k, ∃ p : ΓU.Walk a (rep (proj a)), vertexPathLen w p ≤ 1 := by
    intro a
    have haU : ι a ∈ U := (eU a).2
    by_cases hV : ∃ x : Fin N₀, ι a ∈ Vset x
    · have hproj_eq : proj a = hV.choose := by dsimp only [proj]; rw [dif_pos hV]
      rw [hproj_eq]
      obtain ⟨p, hp⟩ := hV_walk0 hV.choose a (rep hV.choose) hV.choose_spec (hrep_mem _)
      exact ⟨p, by linarith⟩
    · have hS : ∃ i : Fin mF, ι a ∈ Sset i := by
        rcases Finset.mem_union.mp haU with h1 | h2
        · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp h1; exact absurd ⟨x, hx⟩ hV
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h2; exact ⟨i, hi⟩
      have hproj_eq : proj a = ep1 hS.choose := by
        dsimp only [proj]; rw [dif_neg hV, dif_pos hS]
      rw [hproj_eq]
      set i := hS.choose
      have haSi : ι a ∈ Sset i := hS.choose_spec
      -- Split `wP i` at the vertex `⟨ι a, hSset_sub i haSi⟩` using `Walk.takeUntil`!
      have ha_supp : (⟨ι a, hSset_sub i haSi⟩ : {v : Fin n // v ∈ Eset i}) ∈ (wP i).support := by
        rw [List.mem_toFinset, List.mem_map] at haSi
        obtain ⟨v, hv, hval⟩ := haSi
        have heq : v = ⟨ι a, hSset_sub i haSi⟩ := Subtype.ext hval
        exact heq ▸ hv
      let pre := (wP i).takeUntil ⟨ι a, hSset_sub i haSi⟩ ha_supp
      have hpre_len : pre.length ≤ (wP i).length := by
        have h1 := SimpleGraph.Walk.take_spec (wP i) ha_supp
        have h2 := congrArg SimpleGraph.Walk.length h1
        rw [SimpleGraph.Walk.length_append] at h2
        change pre.length + _ = (wP i).length at h2
        omega
      have hpre_supp : ∀ v ∈ pre.support, v.1 ∈ Sset i := fun v hv =>
        List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨v, SimpleGraph.Walk.support_takeUntil_subset_support (wP i) ha_supp hv, rfl⟩)
      obtain ⟨pPre, hpPre⟩ := hS_lift i pre hpre_supp
      obtain ⟨u1, hu1V, hu1a⟩ := (Finset.mem_filter.mp (haP_mem i)).2
      let ka : Fin k := toK (hS_sub_U i (hpre_supp (aP i) (SimpleGraph.Walk.start_mem_support pre)))
      let ku1 : Fin k := toK (hV_sub_U (ep1 i) hu1V)
      obtain ⟨p1, hp1⟩ := hV_walk0 (ep1 i) ku1 (rep (ep1 i)) (by rw [htoK_val]; exact hu1V)
        (hrep_mem _)
      have hstep1 : ΓU.Adj ka ku1 := by
        change Γ.Adj (ι ka) (ι ku1); dsimp only [ka, ku1]; rw [htoK_val, htoK_val]; exact hu1a.symm
      have hend_eq : toK (hS_sub_U i (hpre_supp ⟨ι a, hSset_sub i haSi⟩
          (SimpleGraph.Walk.end_mem_support pre))) = a :=
        ι.injective (htoK_val _)
      let pBack : ΓU.Walk a ka := hend_eq ▸ pPre.reverse
      have hpBack : vertexPathLen w pBack = (pre.length : ℝ) / ((Sset i).card : ℝ) := by
        have htr : ∀ {u1 u2 v : Fin k} (he : u1 = u2) (r : ΓU.Walk u1 v),
            vertexPathLen w (he ▸ r) = vertexPathLen w r := by
          rintro _ _ _ rfl _; rfl
        dsimp only [pBack]
        rw [htr hend_eq pPre.reverse, vertexPathLen_reverse, hpPre]
      refine ⟨pBack.append (.cons hstep1 p1), ?_⟩
      rw [vertexPathLen_append, hpBack]
      simp only [vertexPathLen]
      have hka_S : ι ka ∈ Sset i := by
        dsimp only [ka]; rw [htoK_val]
        exact hpre_supp (aP i) (SimpleGraph.Walk.start_mem_support pre)
      rw [hp1, add_zero, hw_S ka i hka_S,
          hw_V ku1 (ep1 i) (by dsimp only [ku1]; rw [htoK_val]; exact hu1V)]
      have hpos : (0 : ℝ) < ((Sset i).card : ℝ) := by exact_mod_cast hSset_pos i
      have hle : (pre.length : ℝ) + 1 / 2 ≤ ((Sset i).card : ℝ) := by
        rw [hSset_card i]; push_cast
        have : (pre.length : ℝ) ≤ ((wP i).length : ℝ) := by exact_mod_cast hpre_len
        linarith
      rw [show (pre.length : ℝ) / ((Sset i).card : ℝ) + (1 / ((Sset i).card : ℝ) + 0) / 2 =
        ((pre.length : ℝ) + 1 / 2) / ((Sset i).card : ℝ) by ring, div_le_one hpos]
      exact hle
  -- Upper bound: `vertexDist ΓU w (rep x) (rep y) ≤ vertexDist F 1 x y` AND `ΓU.Connected`!
  have hrep_walk_le : ∀ x y : Fin N₀,
      ∃ p : ΓU.Walk (rep x) (rep y), vertexPathLen w p ≤ vertexDist F (fun _ => 1) x y := by
    intro x y
    obtain ⟨q, hq_len⟩ := exists_shortest_path_of_reachable (fun _ : Fin N₀ => zero_le_one)
      (hconnF x y)
    have hliftF : ∀ {s t : Fin N₀} (r : F.Walk s t),
        ∃ p : ΓU.Walk (rep s) (rep t), vertexPathLen w p ≤ vertexPathLen (fun _ => 1) r := by
      intro s t r
      induction r with
      | nil => exact ⟨.nil, le_rfl⟩
      | @cons s1 s2 s3 h12 r' ih =>
        obtain ⟨p', hp'⟩ := ih
        have hmemE : s(s1, s2) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h12
        let i : Fin mF := eE.symm ⟨s(s1, s2), hmemE⟩
        have heqi : s(ep1 i, ep2 i) = s(s1, s2) := by
          rw [← hep_eq i]; exact congrArg Subtype.val (eE.apply_symm_apply _)
        obtain ⟨pEdge, hpEdge⟩ := hedge_walk1 i
        have hstep_ex : ∃ pe : ΓU.Walk (rep s1) (rep s2), vertexPathLen w pe = 1 := by
          have hcopy : ∀ {u1 u2 v1 v2 : Fin k}, u1 = u2 → v1 = v2 →
              (∃ r : ΓU.Walk u1 v1, vertexPathLen w r = 1) →
              ∃ r : ΓU.Walk u2 v2, vertexPathLen w r = 1 := by
            rintro _ _ _ _ rfl rfl h; exact h
          rcases Sym2.eq_iff.mp heqi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hcopy (congrArg rep h1) (congrArg rep h2) ⟨pEdge, hpEdge⟩
          · exact hcopy (congrArg rep h2) (congrArg rep h1)
              ⟨pEdge.reverse, by rw [vertexPathLen_reverse, hpEdge]⟩
        obtain ⟨pe, hpe⟩ := hstep_ex
        refine ⟨pe.append p', ?_⟩
        rw [vertexPathLen_append, hpe]; simp only [vertexPathLen]; linarith
    obtain ⟨p, hp⟩ := hliftF q.1
    exact ⟨p, hp.trans_eq hq_len⟩
  have hconnU : ΓU.Connected := by
    have hneK : Nonempty (Fin k) := ⟨rep ⟨0, by omega⟩⟩
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) hneK
    obtain ⟨pa, _⟩ := hproj_walk a
    obtain ⟨pb, _⟩ := hproj_walk b
    obtain ⟨pm, _⟩ := hrep_walk_le (proj a) (proj b)
    exact ⟨(pa.append pm).append pb.reverse⟩
  -- Lower bound: for ANY walk `q : ΓU.Walk a b` with `ι a ∈ Vset x` and `ι b ∈ Vset y`,
  -- `vertexDist F 1 x y ≤ vertexPathLen w q`! (Strong induction on `q.length`.)
  have hwalk_lb : ∀ (L : ℕ) (a b : Fin k) (q : ΓU.Walk a b) (x y : Fin N₀),
      q.length ≤ L → ι a ∈ Vset x → ι b ∈ Vset y →
      vertexDist F (fun _ => 1) x y ≤ vertexPathLen w q := by
    intro L
    induction L with
    | zero =>
      intro a b q x y hlen ha hb
      cases q with
      | nil =>
        have hxy : x = y := by
          by_contra hne
          exact Finset.disjoint_left.mp (hVV_disj x y hne) ha hb
        subst hxy; rw [vertexDist_self F (fun _ => zero_le_one)]; exact vertexPathLen_nonneg hw_nn _
      | cons _ _ => simp at hlen
    | succ L ih =>
      intro a b q x y hlen ha hb
      by_cases hxy : x = y
      · subst hxy
        rw [vertexDist_self F (fun _ => zero_le_one)]
        exact vertexPathLen_nonneg hw_nn q
      · cases q with
        | nil => exact absurd (by
            by_contra hne; exact Finset.disjoint_left.mp (hVV_disj x y hne) ha hb) hxy
        | @cons _ c _ hac q' =>
          have hq'_len : q'.length ≤ L := by simp at hlen; omega
          -- Where does `c` lie? Since `Γ.Adj (ι a) (ι c)` and `ι a ∈ Vset x`,
          -- `ι c` MUST lie in `Vset x` or in some `Sset i` with `x ∈ {ep1 i, ep2 i}`!
          by_cases hcV : ι c ∈ Vset x
          · have h1 := ih c b q' x y hq'_len hcV hb
            unfold vertexPathLen
            linarith [hw_nn a, hw_nn c]
          · -- `ι c` cannot be in any other `Vset z` (by `hVV_no`), so `ι c ∈ Sset i`!
            have hcS : ∃ i : Fin mF, ι c ∈ Sset i := by
              rcases Finset.mem_union.mp (eU c).2 with h1 | h2
              · obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp h1
                have hxz : x ≠ z := fun heq => hcV (heq ▸ hz)
                exact absurd hac (hVV_no x z hxz (ι a) ha (ι c) hz)
              · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h2
                exact ⟨i, hi⟩
            obtain ⟨i, hci⟩ := hcS
            have hx_ep : x = ep1 i ∨ x = ep2 i :=
              (hVE_adj x i).mp ⟨ι a, ha, ι c, hSset_sub i hci, hac⟩
            -- Find the FIRST vertex of `q'` that leaves `Sset i` (exists since `ι b ∈ Vset y`).
            have hb_notS : ι b ∉ Sset i := fun hbs =>
              Finset.disjoint_left.mp (hVS_disj y i) hb hbs
            -- Helper: split any walk starting in `Sset i` and ending outside `Sset i` at its
            -- first exit edge `(u_exit ∈ Sset i, v_exit ∉ Sset i)`.
            have hexit : ∀ {s t : Fin k} (r : ΓU.Walk s t),
                ι s ∈ Sset i → ι t ∉ Sset i →
                ∃ (u_ex v_ex : Fin k) (huv : ΓU.Adj u_ex v_ex)
                  (r1 : ΓU.Walk s u_ex) (r2 : ΓU.Walk v_ex t),
                  (∀ z ∈ r1.support, ι z ∈ Sset i) ∧
                  ι u_ex ∈ Sset i ∧ ι v_ex ∉ Sset i ∧
                  r1.length + 1 + r2.length = r.length ∧
                  vertexPathLen w r =
                    vertexPathLen w r1 + (w u_ex + w v_ex) / 2 + vertexPathLen w r2 := by
              intro s t r
              induction r with
              | nil => intro hs hns; exact absurd hs hns
              | @cons s1 s2 s3 h12 r' ihr =>
                intro hs1 hns3
                by_cases hs2 : ι s2 ∈ Sset i
                · obtain ⟨u_ex, v_ex, huv, r1, r2, hsupp, huS, hvNS, hlen_eq, hw_eq⟩ :=
                    ihr hs2 hns3
                  refine ⟨u_ex, v_ex, huv, .cons h12 r1, r2, ?_, huS, hvNS, ?_, ?_⟩
                  · intro z hz
                    rcases List.mem_cons.mp hz with rfl | hz'
                    · exact hs1
                    · exact hsupp z hz'
                  · simp only [SimpleGraph.Walk.length_cons]; omega
                  · simp only [vertexPathLen]; linarith
                · refine ⟨s1, s2, h12, .nil, r', ?_, hs1, hs2, ?_, ?_⟩
                  · intro z hz
                    have : z = s1 := by simpa using hz
                    exact this ▸ hs1
                  · simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons]; omega
                  · simp only [vertexPathLen]; ring
            obtain ⟨u_ex, v_ex, huv, r1, r2, hr1_supp, huS, hvNS, hr_len, hr_w⟩ :=
              hexit q' hci hb_notS
            -- Since `u_ex ∈ Sset i ⊆ Eset i` and `v_ex ∉ Sset i` with `Γ.Adj (ι u_ex) (ι v_ex)`,
            -- `ι v_ex` CANNOT be in any `Sset j` (`j ≠ i` by `hEE_no`, `j = i` by `hvNS`),
            -- so `ι v_ex ∈ Vset z` for some `z ∈ {ep1 i, ep2 i}`!
            have hv_inV : ∃ z : Fin N₀, ι v_ex ∈ Vset z ∧ (z = ep1 i ∨ z = ep2 i) := by
              rcases Finset.mem_union.mp (eU v_ex).2 with h1 | h2
              · obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp h1
                exact ⟨z, hz, (hVE_adj z i).mp ⟨ι v_ex, hz, ι u_ex, hSset_sub i huS, huv.symm⟩⟩
              · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
                have hij : i ≠ j := fun heq => hvNS (heq ▸ hj)
                exact absurd huv
                  (hEE_no i j hij (ι u_ex) (hSset_sub i huS) (ι v_ex) (hSset_sub j hj))
            obtain ⟨z, hvz, hz_ep⟩ := hv_inV
            have hr2_len : r2.length ≤ L := by omega
            have hIH2 : vertexDist F (fun _ => 1) z y ≤ vertexPathLen w r2 :=
              ih v_ex b r2 z y hr2_len hvz hb
            by_cases hxz : x = z
            · -- Returned to `Vset x`: `r2` is strictly shorter from `Vset x` to `Vset y`!
              subst hxz
              have hw_all : vertexPathLen w (.cons hac q') =
                  (w a + w c) / 2 + vertexPathLen w r1 + (w u_ex + w v_ex) / 2 +
                    vertexPathLen w r2 := by
                simp only [vertexPathLen]; linarith
              have hnn1 : 0 ≤ (w a + w c) / 2 := by linarith [hw_nn a, hw_nn c]
              have hnn2 : 0 ≤ vertexPathLen w r1 := vertexPathLen_nonneg hw_nn r1
              have hnn3 : 0 ≤ (w u_ex + w v_ex) / 2 := by linarith [hw_nn u_ex, hw_nn v_ex]
              linarith
            · -- Crossed from `Vset x` to `Vset z` (`x ≠ z`, `{x, z} = {ep1 i, ep2 i}`):
              -- `r1` projects to a walk in `Γ.induce (Eset i)` between `end1 i` and `end2 i`,
              -- so `r1.length ≥ (wP i).length = (Sset i).card - 1`!
              have hr1_w : vertexPathLen w r1 = (r1.length : ℝ) / ((Sset i).card : ℝ) := by
                have hrecW : ∀ {s t : Fin k} (p : ΓU.Walk s t),
                    (∀ u ∈ p.support, ι u ∈ Sset i) →
                    vertexPathLen w p = (p.length : ℝ) / ((Sset i).card : ℝ) := by
                  intro s t p
                  induction p with
                  | nil => intro _; simp [vertexPathLen]
                  | @cons s1 s2 s3 _ p' ihp =>
                    intro hsupp
                    have h1 : ι s1 ∈ Sset i := hsupp s1 (SimpleGraph.Walk.start_mem_support _)
                    have hp' : ∀ u ∈ p'.support, ι u ∈ Sset i := fun u hu =>
                      hsupp u (List.mem_cons_of_mem s1 hu)
                    have h2 : ι s2 ∈ Sset i := hp' s2 (SimpleGraph.Walk.start_mem_support p')
                    unfold vertexPathLen
                    rw [hw_S s1 i h1, hw_S s2 i h2, ihp hp', SimpleGraph.Walk.length_cons]
                    have hpos : ((Sset i).card : ℝ) ≠ 0 := by
                      exact_mod_cast (ne_of_gt (hSset_pos i))
                    push_cast; field_simp [hpos]; ring
                exact hrecW r1 hr1_supp
              -- Lift `r1` into `Γ.induce (Eset i)` preserving length.
              have hr1_proj : ∀ {s t : Fin k} (p : ΓU.Walk s t)
                  (hsupp : ∀ u ∈ p.support, ι u ∈ Sset i),
                  ∃ pE : (Γ.induce {v : Fin n | v ∈ Eset i}).Walk
                    ⟨ι s, hSset_sub i (hsupp s (SimpleGraph.Walk.start_mem_support p))⟩
                    ⟨ι t, hSset_sub i (hsupp t (SimpleGraph.Walk.end_mem_support p))⟩,
                    pE.length = p.length := by
                intro s t p
                induction p with
                | nil => intro _; exact ⟨.nil, rfl⟩
                | @cons s1 s2 s3 h12 p' ihp =>
                  intro hsupp
                  have hp' : ∀ u ∈ p'.support, ι u ∈ Sset i := fun u hu =>
                    hsupp u (List.mem_cons_of_mem s1 hu)
                  obtain ⟨pE', hpE'⟩ := ihp hp'
                  have h12E : (Γ.induce {v : Fin n | v ∈ Eset i}).Adj
                      ⟨ι s1, hSset_sub i (hsupp s1 (SimpleGraph.Walk.start_mem_support _))⟩
                      ⟨ι s2, hSset_sub i (hp' s2 (SimpleGraph.Walk.start_mem_support p'))⟩ := h12
                  exact ⟨.cons h12E pE', by simp only [SimpleGraph.Walk.length_cons, hpE']⟩
              obtain ⟨pE, hpE_len⟩ := hr1_proj r1 hr1_supp
              have hr1_ge : (wP i).length ≤ r1.length := by
                rw [← hpE_len]
                rcases hx_ep with rfl | rfl
                · rcases hz_ep with hEq | rfl
                  · exact absurd hEq.symm hxz
                  · exact hwP_min i _ _ pE
                      (Finset.mem_filter.mpr ⟨hSset_sub i hci, ι a, ha, hac⟩)
                      (Finset.mem_filter.mpr ⟨hSset_sub i huS, ι v_ex, hvz, huv.symm⟩)
                · rcases hz_ep with rfl | hEq
                  · rw [← pE.length_reverse]
                    exact hwP_min i _ _ pE.reverse
                      (Finset.mem_filter.mpr ⟨hSset_sub i huS, ι v_ex, hvz, huv.symm⟩)
                      (Finset.mem_filter.mpr ⟨hSset_sub i hci, ι a, ha, hac⟩)
                  · exact absurd hEq.symm hxz
              have hcross_ge1 : (1 : ℝ) ≤
                  (w a + w c) / 2 + vertexPathLen w r1 + (w u_ex + w v_ex) / 2 := by
                rw [hw_V a x ha, hw_S c i hci, hr1_w, hw_S u_ex i huS, hw_V v_ex z hvz]
                have hpos : (0 : ℝ) < ((Sset i).card : ℝ) := by exact_mod_cast hSset_pos i
                have hnum : ((Sset i).card : ℝ) ≤ (r1.length : ℝ) + 1 := by
                  rw [hSset_card i]; exact_mod_cast Nat.add_le_add_right hr1_ge 1
                have hrew : (0 + 1 / ((Sset i).card : ℝ)) / 2 +
                    (r1.length : ℝ) / ((Sset i).card : ℝ) +
                    (1 / ((Sset i).card : ℝ) + 0) / 2 =
                    ((r1.length : ℝ) + 1) / ((Sset i).card : ℝ) := by ring
                rw [hrew, one_le_div hpos]
                exact hnum
              have hF_adj : F.Adj x z := by
                rcases hx_ep with rfl | rfl <;> rcases hz_ep with rfl | rfl
                · exact absurd rfl hxz
                · exact hep_adjF i
                · exact (hep_adjF i).symm
                · exact absurd rfl hxz
              have hdxz : vertexDist F (fun _ => 1) x z ≤ 1 := by
                have h1 := vertexDist_le_adj F (fun _ => zero_le_one) hF_adj
                linarith
              have htri := vertexDist_triangle F (fun _ => zero_le_one) (hconnF x z) (hconnF z y)
              have hw_all : vertexPathLen w (.cons hac q') =
                  (w a + w c) / 2 + vertexPathLen w r1 + (w u_ex + w v_ex) / 2 +
                    vertexPathLen w r2 := by
                simp only [vertexPathLen]; linarith
              linarith
  -- Assemble all 5 guarantees!
  refine ⟨k, ι, rep, proj, w, hconnU, hrep_inj, hw_nn, ?_, ?_⟩
  · intro x y
    apply le_antisymm
    · obtain ⟨p, hp⟩ := hrep_walk_le x y
      exact (vertexDist_le_walkLen ΓU hw_nn p).trans hp
    · obtain ⟨p₀⟩ := hconnU (rep x) (rep y)
      unfold vertexDist
      refine le_csInf ⟨vertexPathLen w p₀, p₀, rfl⟩ ?_
      rintro _ ⟨p, rfl⟩
      exact hwalk_lb p.length (rep x) (rep y) p x y le_rfl (hrep_mem x) (hrep_mem y)
  · intro a
    obtain ⟨p, hp⟩ := hproj_walk a
    exact (vertexDist_le_walkLen ΓU hw_nn p).trans hp

/-- **1-Subdivision Induced-Minor Obstruction under Hereditary `L₁` Average Distortion**:
if `Γ` satisfies `HasHereditaryL1AvgDistortion Γ D` (`1 ≤ D`), then for
`N₀ := Nat.ceil (2 * Real.exp (2065 * D)) + 2` and the bounded-degree expander `F` on `Fin N₀`
from `exists_boundedDeg_expander`, `Γ` MUST exclude `subdiv1Graph F` as an induced minor! -/
theorem subdiv1_inducedMinor_contradicts_L1AvgDistortion {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {D : ℝ} (hD : 1 ≤ D) (hL1 : HasHereditaryL1AvgDistortion Γ D)
    {N₀ : ℕ} (hN₀ : 2 ≤ N₀) (hN₀_big : 2 * Real.exp (2065 * D) < (N₀ : ℝ))
    {F : SimpleGraph (Fin N₀)} [DecidableRel F.Adj]
    (hconnF : F.Connected) (hdegF : ∀ u : Fin N₀, F.degree u ≤ 32)
    (hexpF : ∀ S : Finset (Fin N₀), S.card ≤ N₀ / 2 →
      (S.card : ℝ) / 4 ≤
        ((Finset.univ.filter (fun p : Fin N₀ × Fin N₀ =>
          p.1 ∈ S ∧ p.2 ∉ S ∧ F.Adj p.1 p.2)).card : ℝ)) :
    IsInducedMinorFree (subdiv1Graph F) Γ := by
  classical
  intro hminor
  obtain ⟨k, ι, rep, proj, w, hconnU, hrep_inj, hw_nn, hisom, hproj_dist⟩ :=
    subdiv1_inducedMinor_isometric_embed hN₀ hconnF hminor
  let ΓU : SimpleGraph (Fin k) := Γ.comap ι
  let R : Finset (Fin k) := Finset.univ.image rep
  have hR_card : R.card = N₀ := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
  have hN₀_le_k : N₀ ≤ k := by
    rw [← hR_card]; exact (Finset.card_le_univ R).trans_eq (Fintype.card_fin k)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  -- Construct strictly positive `μ : ProbMeasure k` placing `1 - ε` mass uniformly on `R`
  -- and `ε` uniformly on `Rᶜ`, where `ε := if Rᶜ.Nonempty then 1 / (4 * N₀) else 0`.
  let ε : ℝ := if Rᶜ.Nonempty then 1 / (4 * (N₀ : ℝ)) else 0
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; split_ifs <;> positivity
  have hε_le : ε ≤ 1 / (4 * (N₀ : ℝ)) := by
    dsimp only [ε]; split_ifs
    · exact le_rfl
    · positivity
  have h1mε_ge : (3 / 4 : ℝ) ≤ 1 - ε := by
    have h4 : (1 / (4 * (N₀ : ℝ))) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      have : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀)
      linarith
    linarith
  have hμ_pos : ∀ a : Fin k,
      0 < (if a ∈ R then (1 - ε) / (N₀ : ℝ) else ε / (Rᶜ.card : ℝ)) := by
    intro a; split_ifs with ha
    · exact div_pos (by linarith) hN₀_pos
    · have hRc_ne : Rᶜ.Nonempty := ⟨a, Finset.mem_compl.mpr ha⟩
      have hRc_pos : (0 : ℝ) < (Rᶜ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hRc_ne
      dsimp only [ε]; rw [if_pos hRc_ne]; positivity
  have hμ_sum : ∑ a : Fin k, (if a ∈ R then (1 - ε) / (N₀ : ℝ) else ε / (Rᶜ.card : ℝ)) = 1 := by
    have hsp : (∑ a : Fin k, if a ∈ R then (1 - ε) / (N₀ : ℝ) else ε / (Rᶜ.card : ℝ)) =
        (∑ _a ∈ R, (1 - ε) / (N₀ : ℝ)) + ∑ _a ∈ Rᶜ, ε / (Rᶜ.card : ℝ) := by
      have h1 : ∀ a ∈ R, (if a ∈ R then (1 - ε) / (N₀ : ℝ) else ε / (Rᶜ.card : ℝ)) =
          (1 - ε) / (N₀ : ℝ) := fun a ha => if_pos ha
      have h2 : ∀ a ∈ Rᶜ, (if a ∈ R then (1 - ε) / (N₀ : ℝ) else ε / (Rᶜ.card : ℝ)) =
          ε / (Rᶜ.card : ℝ) := fun a ha => if_neg (Finset.mem_compl.mp ha)
      have hun := Finset.sum_union (s₁ := R) (s₂ := Rᶜ) (f := fun a =>
        if a ∈ R then (1 - ε) / (N₀ : ℝ) else ε / (Rᶜ.card : ℝ)) disjoint_compl_right
      rw [Finset.union_compl] at hun
      rw [hun, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    rw [hsp, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hR_card,
      mul_div_cancel₀ _ (ne_of_gt hN₀_pos)]
    by_cases hne : Rᶜ.Nonempty
    · have hRc_pos : (0 : ℝ) < (Rᶜ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      rw [mul_div_cancel₀ _ (ne_of_gt hRc_pos)]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul,
        add_zero]
      dsimp only [ε]; rw [if_neg hne, sub_zero]
  let μ : ProbMeasure k := ⟨fun a => if a ∈ R then (1 - ε) / (N₀ : ℝ) else ε / (Rᶜ.card : ℝ),
    hμ_pos, hμ_sum⟩
  have hμ_rep : ∀ x : Fin N₀, μ (rep x) = (1 - ε) / (N₀ : ℝ) := fun x =>
    if_pos (Finset.mem_image_of_mem rep (Finset.mem_univ x))
  have hμ_Rc : μ.measure Rᶜ = ε := by
    unfold ProbMeasure.measure
    have hcongr : ∑ a ∈ Rᶜ, μ a = ∑ _a ∈ Rᶜ, ε / (Rᶜ.card : ℝ) :=
      Finset.sum_congr rfl fun a ha => if_neg (Finset.mem_compl.mp ha)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    by_cases hne : Rᶜ.Nonempty
    · have hRc_pos : (0 : ℝ) < (Rᶜ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      exact mul_div_cancel₀ _ (ne_of_gt hRc_pos)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
      dsimp only [ε]; rw [if_neg hne]
  -- Apply `HasHereditaryL1AvgDistortion Γ D` to `(ΓU, μ, w)`.
  obtain ⟨d, φ, hφ_lip, hφ_dist⟩ := hL1 k ι μ w hconnU hw_nn
  -- Pull back `φ` to `F`: `φF x := φ (rep x)` is `IsL1EdgeVertexLip F 1 φF`!
  let φF : Fin N₀ → Fin d → ℝ := fun x => φ (rep x)
  have hφF_lip : IsL1EdgeVertexLip F (fun _ => 1) φF := by
    intro x y hxy
    have h1 := l1Dist_le_vertexDist hφ_lip (hconnU (rep x) (rep y))
    rw [hisom x y] at h1
    have h2 := vertexDist_le_adj F (fun _ => zero_le_one) hxy
    dsimp only [φF]; linarith
  obtain ⟨havgF_ge, hsprF_le⟩ := expander_L1_avgDistortion_ge hN₀ hconnF hdegF hexpF
  -- Lower bound on `avgVertexDist ΓU μ w`:
  have havgU_ge : Real.log ((N₀ : ℝ) / 2) / 16 ≤ avgVertexDist ΓU μ w := by
    let μ_unif := uniformProb N₀ (by omega)
    have hsub : (1 - ε) ^ 2 * avgVertexDist F μ_unif (fun _ => 1) ≤ avgVertexDist ΓU μ w := by
      have hR_sum : (∑ u ∈ R, ∑ v ∈ R, μ u * μ v * vertexDist ΓU w u v) =
          (1 - ε) ^ 2 * avgVertexDist F μ_unif (fun _ => 1) := by
        unfold avgVertexDist μ_unif uniformProb
        change (∑ u ∈ R, ∑ v ∈ R, μ u * μ v * vertexDist ΓU w u v) =
          (1 - ε) ^ 2 * ∑ x : Fin N₀, ∑ y : Fin N₀,
            (1 / (N₀ : ℝ)) * (1 / (N₀ : ℝ)) * vertexDist F (fun _ => 1) x y
        dsimp only [R]
        rw [Finset.sum_image (fun x _ y _ h => hrep_inj h)]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_image (fun a _ b _ h => hrep_inj h), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        rw [hμ_rep x, hμ_rep y, hisom x y]; ring
      rw [← hR_sum]
      calc ∑ u ∈ R, ∑ v ∈ R, μ u * μ v * vertexDist ΓU w u v
          ≤ ∑ u ∈ R, ∑ v : Fin k, μ u * μ v * vertexDist ΓU w u v :=
            Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
                (fun v _ _ => mul_nonneg (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v)))
                  (vertexDist_nonneg ΓU hw_nn u v))
        _ ≤ ∑ u : Fin k, ∑ v : Fin k, μ u * μ v * vertexDist ΓU w u v :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
              (fun u _ _ => Finset.sum_nonneg fun v _ =>
                mul_nonneg (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v)))
                  (vertexDist_nonneg ΓU hw_nn u v))
    have h12 : (1 / 2 : ℝ) ≤ (1 - ε) ^ 2 := by nlinarith
    have hlog_nn : 0 ≤ Real.log ((N₀ : ℝ) / 2) :=
      Real.log_nonneg (by rw [one_le_div (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast hN₀)
    have h1 : (1 / 2 : ℝ) * (Real.log ((N₀ : ℝ) / 2) / 8) ≤
        (1 - ε) ^ 2 * avgVertexDist F μ_unif (fun _ => 1) :=
      mul_le_mul h12 havgF_ge (by positivity) (by positivity)
    linarith
  -- Upper bound on `l1Spread μ φ`: `≤ 129`!
  have hsprU_le : l1Spread μ φ ≤ 129 := by
    let μ_unif := uniformProb N₀ (by omega)
    have hpair_le : ∀ u v : Fin k, ∑ j : Fin d, |φ u j - φ v j| ≤ (N₀ : ℝ) + 2 := by
      intro u v
      have h1 := l1Dist_le_vertexDist hφ_lip (hconnU u v)
      have h2 := vertexDist_triangle ΓU hw_nn (hconnU u (rep (proj u))) (hconnU (rep (proj u)) v)
      have h3 := vertexDist_triangle ΓU hw_nn (hconnU (rep (proj u)) (rep (proj v)))
        (hconnU (rep (proj v)) v)
      have h4 := hproj_dist u
      have h5 : vertexDist ΓU w (rep (proj v)) v ≤ 1 := by
        rw [vertexDist_symm]; exact hproj_dist v
      have h6 : vertexDist ΓU w (rep (proj u)) (rep (proj v)) ≤ (N₀ : ℝ) := by
        rw [hisom]; exact vertexDist_ones_le_card hconnF (proj u) (proj v)
      linarith
    -- Split `l1Spread μ φ` into `R × R`, `R × Rᶜ`, and `Rᶜ × Fin k`.
    have hsplit : l1Spread μ φ =
        (∑ u ∈ R, ∑ v ∈ R, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|) +
        (∑ u ∈ R, ∑ v ∈ Rᶜ, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|) +
        (∑ u ∈ Rᶜ, ∑ v : Fin k, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|) := by
      unfold l1Spread
      have h1 : ∀ f : Fin k → ℝ, ∑ u : Fin k, f u = (∑ u ∈ R, f u) + ∑ u ∈ Rᶜ, f u := fun f => by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      rw [h1]
      have h2 : ∑ u ∈ R, ∑ v : Fin k, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j| =
          (∑ u ∈ R, ∑ v ∈ R, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|) +
          (∑ u ∈ R, ∑ v ∈ Rᶜ, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => h1 _
      linarith
    have hRR : (∑ u ∈ R, ∑ v ∈ R, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|) ≤ 128 := by
      have heq : (∑ u ∈ R, ∑ v ∈ R, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|) =
          (1 - ε) ^ 2 * l1Spread μ_unif φF := by
        unfold l1Spread μ_unif uniformProb
        change (∑ u ∈ R, ∑ v ∈ R, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|) =
          (1 - ε) ^ 2 * ∑ x : Fin N₀, ∑ y : Fin N₀,
            (1 / (N₀ : ℝ)) * (1 / (N₀ : ℝ)) * ∑ j : Fin d, |φF x j - φF y j|
        dsimp only [R]
        rw [Finset.sum_image (fun x _ y _ h => hrep_inj h), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_image (fun a _ b _ h => hrep_inj h), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        rw [hμ_rep x, hμ_rep y]; dsimp only [φF]; ring
      rw [heq]
      have h1mε_le1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
      have hnn : 0 ≤ l1Spread μ_unif φF := Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (le_of_lt (μ_unif.pos _))
          (le_of_lt (μ_unif.pos _))) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      nlinarith [hsprF_le d φF hφF_lip]
    have hRRc : (∑ u ∈ R, ∑ v ∈ Rᶜ, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|) ≤
        ε * ((N₀ : ℝ) + 2) := by
      calc ∑ u ∈ R, ∑ v ∈ Rᶜ, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|
          ≤ ∑ u ∈ R, ∑ v ∈ Rᶜ, μ u * μ v * ((N₀ : ℝ) + 2) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hpair_le u v)
                (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v)))
        _ = μ.measure R * μ.measure Rᶜ * ((N₀ : ℝ) + 2) := by
            unfold ProbMeasure.measure
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ 1 * ε * ((N₀ : ℝ) + 2) := by
            rw [hμ_Rc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (μ.measure_le_one R) hε_nn) (by positivity)
        _ = ε * ((N₀ : ℝ) + 2) := by ring
    have hRcAll : (∑ u ∈ Rᶜ, ∑ v : Fin k, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|) ≤
        ε * ((N₀ : ℝ) + 2) := by
      calc ∑ u ∈ Rᶜ, ∑ v : Fin k, μ u * μ v * ∑ j : Fin d, |φ u j - φ v j|
          ≤ ∑ u ∈ Rᶜ, ∑ v : Fin k, μ u * μ v * ((N₀ : ℝ) + 2) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hpair_le u v)
                (mul_nonneg (le_of_lt (μ.pos u)) (le_of_lt (μ.pos v)))
        _ = μ.measure Rᶜ * 1 * ((N₀ : ℝ) + 2) := by
            unfold ProbMeasure.measure
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, μ.sum_eq_one, ← Finset.sum_mul]
        _ = ε * ((N₀ : ℝ) + 2) := by rw [hμ_Rc, mul_one]
    have htail : 2 * (ε * ((N₀ : ℝ) + 2)) ≤ 1 := by
      have h1 : 2 * (ε * ((N₀ : ℝ) + 2)) ≤ 2 * ((1 / (4 * (N₀ : ℝ))) * ((N₀ : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_le (by positivity)) (by norm_num)
      have h2 : 2 * ((1 / (4 * (N₀ : ℝ))) * ((N₀ : ℝ) + 2)) = 1 / 2 + 1 / (N₀ : ℝ) := by
        field_simp [ne_of_gt hN₀_pos]; ring
      have h3 : 1 / (N₀ : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN₀)
      linarith
    linarith
  -- Contradiction: `2065 * D < log(N₀ / 2) ≤ 16 * 129 * D = 2064 * D`!
  have hD_pos : 0 < D := by linarith
  have hlog_le : Real.log ((N₀ : ℝ) / 2) ≤ 2064 * D := by
    have h1 : Real.log ((N₀ : ℝ) / 2) / 16 / D ≤ 129 :=
      (div_le_div_of_nonneg_right havgU_ge (le_of_lt hD_pos)).trans (hφ_dist.trans hsprU_le)
    rw [div_div, div_le_iff₀ (by positivity : (0 : ℝ) < 16 * D)] at h1
    linarith
  have hlog_gt : 2065 * D < Real.log ((N₀ : ℝ) / 2) := by
    have h1 : Real.exp (2065 * D) < (N₀ : ℝ) / 2 := by linarith
    calc 2065 * D = Real.log (Real.exp (2065 * D)) := (Real.log_exp _).symm
      _ < Real.log ((N₀ : ℝ) / 2) := Real.log_lt_log (Real.exp_pos _) h1
  linarith

end Subdiv1Isometry

/-! ## Section 4: Generic Part III Rounding for Hereditary `L₁` / `ℝ` Average Distortion -/

section GenericRounding

/-- **Generic Part III Rounding Theorem (Hereditary `L₁` Average Distortion ⇒ `O(D · L)` Separator,
ZERO `√(log m)` Factor!)**:
for ANY connected graph `Γ` satisfying `HasHereditaryL1AvgDistortion Γ D` (`1 ≤ D`), ANY
probability measure `π`, and ANY `κ`-balanced edge-Lipschitz embedding `f` (`1 ≤ κ`, centred,
`3 / 4 ≤ normSq π f`, `∀ v, vecNormSq (f v) ≤ κ`, `‖f u - f v‖₂ ≤ (ℓ u + ℓ v) / 2`),
`FarSets` + threshold sweep yields a `(1 - 1 / (8 * κ))`-component separator of size at most
`397632 * D * ∑ v, ℓ v`! -/
theorem L1AvgDistortion_farSets_round_sep {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {D : ℝ} (hD : 1 ≤ D) (hL1 : HasHereditaryL1AvgDistortion Γ D)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm : (3 / 4 : ℝ) ≤ normSq π f) (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    HasComponentSeparator Γ π (397632 * D * ∑ v : Fin n, ℓ v) (1 - 1 / (8 * κ)) := by
  classical
  let N₀ : ℕ := Nat.ceil (2 * Real.exp (2065 * D)) + 2
  have hN₀_ge2 : 2 ≤ N₀ := by omega
  have hN₀_big : 2 * Real.exp (2065 * D) < (N₀ : ℝ) := by
    dsimp only [N₀]; push_cast
    linarith [Nat.le_ceil (2 * Real.exp (2065 * D))]
  obtain ⟨F, instF, hconnF, hdegF, hedgeF, _, hexpF⟩ := exists_boundedDeg_expander N₀ hN₀_ge2
  letI : DecidableRel F.Adj := instF
  have hfree : IsInducedMinorFree (subdiv1Graph F) Γ :=
    subdiv1_inducedMinor_contradicts_L1AvgDistortion hD hL1 hN₀_ge2 hN₀_big hconnF hdegF hexpF
  -- Bound `Real.log (4 * max |V(subdiv1Graph F)| (max |E(subdiv1Graph F)| 2)) ≤ 2071 * D`.
  have hV_le : ((N₀ + F.edgeFinset.card : ℕ) : ℝ) ≤ 32 * (N₀ : ℝ) := by
    have : N₀ + F.edgeFinset.card ≤ 32 * N₀ := by omega
    exact_mod_cast this
  have hE_le : ((subdiv1Graph F).edgeFinset.card : ℝ) ≤ 32 * (N₀ : ℝ) := by
    have h1 := subdiv1Graph_edgeFinset_card_le F
    have : (subdiv1Graph F).edgeFinset.card ≤ 32 * N₀ := by omega
    exact_mod_cast this
  have h2_le : (2 : ℝ) ≤ 32 * (N₀ : ℝ) := by
    have : 2 ≤ 32 * N₀ := by omega
    exact_mod_cast this
  have hmax_le : max ((N₀ + F.edgeFinset.card : ℕ) : ℝ)
      (max ((subdiv1Graph F).edgeFinset.card : ℝ) 2) ≤ 32 * (N₀ : ℝ) :=
    max_le hV_le (max_le hE_le h2_le)
  have hN₀_ub : (N₀ : ℝ) ≤ 3 * Real.exp (2065 * D) := by
    dsimp only [N₀]; push_cast
    have hceil : (Nat.ceil (2 * Real.exp (2065 * D)) : ℝ) < 2 * Real.exp (2065 * D) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hexp_ge3 : (3 : ℝ) ≤ Real.exp (2065 * D) := by
      have h1 : 1 + 2065 * D ≤ Real.exp (2065 * D) := by
        linarith [Real.add_one_le_exp (2065 * D)]
      linarith
    linarith
  have he6_ge : (384 : ℝ) ≤ Real.exp 6 := by
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    have hpow : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he1 6
    nlinarith [show (2.7 : ℝ) ^ 6 = 387.420489 by norm_num]
  have h4M_le : 4 * max ((N₀ + F.edgeFinset.card : ℕ) : ℝ)
      (max ((subdiv1Graph F).edgeFinset.card : ℝ) 2) ≤ Real.exp (2071 * D) := by
    calc 4 * max ((N₀ + F.edgeFinset.card : ℕ) : ℝ)
          (max ((subdiv1Graph F).edgeFinset.card : ℝ) 2)
        ≤ 4 * (32 * (N₀ : ℝ)) := by linarith
      _ ≤ 4 * (32 * (3 * Real.exp (2065 * D))) := by linarith
      _ = 384 * Real.exp (2065 * D) := by ring
      _ ≤ Real.exp 6 * Real.exp (2065 * D) :=
          mul_le_mul_of_nonneg_right he6_ge (le_of_lt (Real.exp_pos _))
      _ = Real.exp (6 + 2065 * D) := (Real.exp_add 6 (2065 * D)).symm
      _ ≤ Real.exp (2071 * D) := Real.exp_le_exp.mpr (by linarith)
  have hlog_le : Real.log (4 * max ((N₀ + F.edgeFinset.card : ℕ) : ℝ)
      (max ((subdiv1Graph F).edgeFinset.card : ℝ) 2)) ≤ 2071 * D := by
    have hpos : 0 < 4 * max ((N₀ + F.edgeFinset.card : ℕ) : ℝ)
        (max ((subdiv1Graph F).edgeFinset.card : ℝ) 2) := by
      have : (2 : ℝ) ≤ max ((N₀ + F.edgeFinset.card : ℕ) : ℝ)
          (max ((subdiv1Graph F).edgeFinset.card : ℝ) 2) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    calc Real.log (4 * max ((N₀ + F.edgeFinset.card : ℕ) : ℝ)
            (max ((subdiv1Graph F).edgeFinset.card : ℝ) 2))
        ≤ Real.log (Real.exp (2071 * D)) := Real.log_le_log hpos h4M_le
      _ = 2071 * D := Real.log_exp _
  obtain ⟨Z, hZc, hZcomp⟩ :=
    inducedMinorFree_farSets_round_sep hconn hfree π hκ hcent hnorm hbound hℓ hf_lip
  have hL_nn : 0 ≤ ∑ v : Fin n, ℓ v := Finset.sum_nonneg fun v _ => hℓ v
  refine ⟨Z, hZc.trans ?_, hZcomp⟩
  have hcoef : 192 * Real.log (4 * max ((N₀ + F.edgeFinset.card : ℕ) : ℝ)
      (max ((subdiv1Graph F).edgeFinset.card : ℝ) 2)) ≤ 397632 * D := by linarith
  exact mul_le_mul_of_nonneg_right hcoef hL_nn

/-- **Generic Part III Rounding Theorem (Hereditary Line (`ℝ`) Average Distortion Corollary)**:
for ANY connected graph `Γ` satisfying `HasHereditaryLineAvgDistortion Γ D` (`1 ≤ D`),
`FarSets` + threshold sweep yields a `(1 - 1 / (8 * κ))`-component separator of size at most
`397632 * D * ∑ v, ℓ v` (ZERO `√(log m)` factor). -/
theorem lineAvgDistortion_farSets_round_sep {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {D : ℝ} (hD : 1 ≤ D) (hline : HasHereditaryLineAvgDistortion Γ D)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm : (3 / 4 : ℝ) ≤ normSq π f) (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    HasComponentSeparator Γ π (397632 * D * ∑ v : Fin n, ℓ v) (1 - 1 / (8 * κ)) :=
  L1AvgDistortion_farSets_round_sep hconn hD hline.toL1 π hκ hcent hnorm hbound hℓ hf_lip

/-- Companion `O(κ * D * L)` / `(1 - 1 / (8 * κ²))`-balance statement matching Theorem 2 of
`INDUCED_MINOR_PLAN.md` (strictly implied by `L1AvgDistortion_farSets_round_sep` since `1 ≤ κ`). -/
theorem L1AvgDistortion_farSets_round_sep_kappaSq {n k : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : Γ.Connected) {D : ℝ} (hD : 1 ≤ D) (hL1 : HasHereditaryL1AvgDistortion Γ D)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hcent : IsCentred π f)
    (hnorm : (3 / 4 : ℝ) ≤ normSq π f) (hbound : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    (hf_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    HasComponentSeparator Γ π (397632 * κ * D * ∑ v : Fin n, ℓ v) (1 - 1 / (8 * κ ^ 2)) := by
  obtain ⟨Z, hZc, hZcomp⟩ :=
    L1AvgDistortion_farSets_round_sep hconn hD hL1 π hκ hcent hnorm hbound hℓ hf_lip
  have hL_nn : 0 ≤ ∑ v : Fin n, ℓ v := Finset.sum_nonneg fun v _ => hℓ v
  have hbal : 1 / (8 * κ ^ 2) ≤ 1 / (8 * κ) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine ⟨Z, hZc.trans ?_, fun c => (hZcomp c).trans (by linarith)⟩
  exact mul_le_mul_of_nonneg_right (by nlinarith) hL_nn

end GenericRounding

end Formalgo.Algorithms.DirectedSpectralCuts.Math

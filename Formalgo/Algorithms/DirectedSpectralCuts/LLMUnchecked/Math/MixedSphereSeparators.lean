import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallGraphGaussianSep

set_option linter.all false

/-!
# Optimal Gaussian Separators for Mixed Ball–Sphere Graphs and Sphere Graphs

Self-contained `2/3`-component vertex separator theorems for mixed ball–sphere graphs and
hollow sphere graphs in arbitrary Euclidean dimension `d ≥ 2`, with explicit absolute
constants and ZERO hidden dimension-dependent factors:

1. **`mixedBallSphere_nested_hasComponentSeparator_optimal`**: for any `L`-nested mixed
   ball–sphere graph in `ℝ^d` (`2 ≤ d`, `1 ≤ L`),
   `HasComponentSeparator Γ μ (6144 √d L^{1/d} (∑ v, (deg Γ v + 1))^{1/d} n^{1 - 2/d}) (2/3)`.
2. **`mixedBallSphere_unconditional_peeling_sep`**: for ANY mixed ball–sphere graph in `ℝ^d`
   (`2 ≤ d`, NO nesting bound and NO ply bound) and ANY threshold `L ≥ 2`, peeling high-degree
   vertices and recursively peeling low-expansion sphere neighborhoods via Jordan sphere
   separation (`sphere_closedNbhd_separates`) and `seq_geometric_growth_min` yields a
   `2/3`-component separator of size
   `≤ 3 D^{1/d} n^{1 - 2/d} + ((8 ln D + 8) / L) D + 6144 √d L^{1/d} D^{1/d} n^{1 - 2/d}`
   where `D = ∑ v, (deg Γ v + 1)`.
3. **`mixedBallSphere_unconditional_hasComponentSeparator`** and
   **`sphereGraph_unconditional_hasComponentSeparator`**: optimizing `L` yields the closed-form
   unconditional `2/3`-component separator bound
   `12296 * (d^{d/(2(d+1))} D^{2/(d+1)} n^{(d-2)/(d+1)} (ln D + 1)^{1/(d+1)} +`
   `√d D^{1/d} n^{1-2/d})`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open scoped BigOperators RealInnerProductSpace

/-! ## Section 1: Stereographic Cap Lift & `L`-Nested Optimal Separator -/

/-- Surjectivity of `stereoProj : ℝ^d → S^d \ {northPole}`: every unit vector
`q ∈ S^d ⊂ ℝ^{d+1}` with `q (Fin.last d) < 1` lies in the image of `stereoProj`. -/
private theorem stereoProj_surj_of_last_lt_one' {d : ℕ}
    {q : EuclideanSpace ℝ (Fin (d + 1))} (hq : ‖q‖ = 1)
    (hlast : q.ofLp (Fin.last d) < 1) :
    ∃ x : EuclideanSpace ℝ (Fin d), stereoProj x = q := by
  set u : ℝ := q.ofLp (Fin.last d)
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_ne : 1 - u ≠ 0 := ne_of_gt h1u_pos
  let x : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d => q.ofLp (Fin.castSucc i) / (1 - u))
  have hq_sq : (∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2) + u ^ 2 = 1 := by
    have h1 : ‖q‖ ^ 2 = 1 := by rw [hq]; norm_num
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h1
    simpa [Real.norm_eq_abs, sq_abs, u] using h1
  have hx_sq : ‖x‖ ^ 2 = (1 + u) / (1 - u) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 =
        (∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2) / (1 - u) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp [x, Real.norm_eq_abs, sq_abs, div_pow]
    rw [hsum]
    have hnum : ∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2 = 1 - u ^ 2 := by linarith
    rw [hnum]
    field_simp [h1u_ne]
    ring
  have hx1 : ‖x‖ ^ 2 + 1 = 2 / (1 - u) := by
    rw [hx_sq]
    field_simp [h1u_ne]
    ring
  refine ⟨x, ?_⟩
  ext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [stereoProj, Fin.snoc_last]
    rw [hx_sq]
    field_simp [h1u_ne]
    ring
  · simp only [stereoProj, Fin.snoc_castSucc]
    rw [hx1]
    simp only [x]
    field_simp [h1u_ne]

/-- No open spherical cap arising from a bounded Euclidean ball `B(c, r)` via
`stereoProj_mem_ball_iff` contains the north pole `(0, ..., 0, 1) ∈ S^d`. -/
private theorem stereoProj_cap_not_mem_northPole' {d : ℕ} (hd : 1 ≤ d)
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (_hr : 0 < r)
    {a : EuclideanSpace ℝ (Fin (d + 1))} {ρ : ℝ}
    (hiff : ∀ v : EuclideanSpace ℝ (Fin d), dist v c < r ↔ ‖stereoProj v - a‖ < ρ)
    {q : EuclideanSpace ℝ (Fin (d + 1))} (hq : ‖q‖ = 1)
    (hlast : 1 ≤ q.ofLp (Fin.last d)) :
    ¬ ‖q - a‖ < ρ := by
  have hq_sq :
      (∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2) + (q.ofLp (Fin.last d)) ^ 2 = 1 := by
    have h1 : ‖q‖ ^ 2 = 1 := by rw [hq]; norm_num
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hq_last1 : q.ofLp (Fin.last d) = 1 := by
    have hnn : 0 ≤ ∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith
  have hq_zero : ∀ i : Fin d, q.ofLp (Fin.castSucc i) = 0 := by
    have hsum0 : ∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2 = 0 := by nlinarith
    intro i
    have hle := Finset.single_le_sum (f := fun j : Fin d => (q.ofLp (Fin.castSucc j)) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq0 : (q.ofLp (Fin.castSucc i)) ^ 2 = 0 :=
      le_antisymm (hle.trans (le_of_eq hsum0)) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  intro hlt
  set δ : ℝ := ρ - ‖q - a‖
  have hδ : 0 < δ := by linarith
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  set R : ℝ := max (‖c‖ + r + 1) (2 / δ + 1)
  have hR_pos : 0 < R :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / δ + 1) (le_max_right _ _)
  let v : EuclideanSpace ℝ (Fin d) := R • e0
  have hv_norm : ‖v‖ = R := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, he0_norm, mul_one]
  have hv_far : r ≤ dist v c := by
    rw [dist_eq_norm]
    have h1 : ‖v‖ - ‖c‖ ≤ ‖v - c‖ := norm_sub_norm_le v c
    have h2 : ‖c‖ + r + 1 ≤ R := le_max_left _ _
    linarith
  have hv_not_cap : ρ ≤ ‖stereoProj v - a‖ :=
    le_of_not_gt (mt (hiff v).mpr (not_lt_of_ge hv_far))
  have hdist_sq : ‖stereoProj v - q‖ ^ 2 = 4 / (R ^ 2 + 1) := by
    rw [norm_sub_sq_real, stereoProj_norm_sq, show ‖q‖ ^ 2 = 1 by rw [hq]; norm_num]
    have hinner : ⟪stereoProj v, q⟫ = (R ^ 2 - 1) / (R ^ 2 + 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      have h0 :
          ∑ i : Fin d, q.ofLp (Fin.castSucc i) * (stereoProj v).ofLp (Fin.castSucc i) = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hq_zero i, zero_mul])
      simp only [RCLike.inner_apply, conj_trivial]
      rw [h0, zero_add, hq_last1, one_mul]
      simp [stereoProj, hv_norm]
    rw [hinner]
    have hden : R ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hdist_lt : ‖stereoProj v - q‖ < δ := by
    have hR_ge : 2 / δ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hsq : 4 / (R ^ 2 + 1) < δ ^ 2 := by
      rw [div_lt_iff₀ (by positivity : 0 < R ^ 2 + 1)]
      have h1 : 2 < δ * R := by
        have := (div_lt_iff₀ hδ).mp hR_ge
        linarith
      have h2 : 4 < (δ * R) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hδ]
    have hnsq : ‖stereoProj v - q‖ ^ 2 < δ ^ 2 := by linarith
    nlinarith [norm_nonneg (stereoProj v - q)]
  have htri : ‖stereoProj v - a‖ ≤ ‖stereoProj v - q‖ + ‖q - a‖ := by
    calc
      ‖stereoProj v - a‖ = ‖(stereoProj v - q) + (q - a)‖ := by congr 1; abel
      _ ≤ ‖stereoProj v - q‖ + ‖q - a‖ := norm_add_le _ _
  linarith

/-- **Optimal `2/3`-component separator for `L`-nested mixed ball–sphere graphs** in ALL
dimensions `d ≥ 2` (with explicit absolute constant `6144` and ZERO hidden `d`-dependence):
`|Z| ≤ 6144 * √d * L^{1/d} * (∑ v, (deg Γ v + 1))^{1/d} * n^{1 - 2/d}`. -/
theorem mixedBallSphere_nested_hasComponentSeparator_optimal {d n L : ℕ}
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔ u ≠ v ∧
      (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L) :
    HasComponentSeparator Γ μ
      (6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
        (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
      (2 / 3) := by
  classical
  have hcap_ex : ∀ v : Fin n,
      ∃ (a : EuclideanSpace ℝ (Fin (d + 1))) (ρ : ℝ),
        ‖a‖ = 1 ∧ 0 < ρ ∧ ρ < 2 ∧
        (∀ x : EuclideanSpace ℝ (Fin d), dist x (c v) < r v ↔ ‖stereoProj x - a‖ < ρ) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), dist x (c v) ≤ r v ↔ ‖stereoProj x - a‖ ≤ ρ) := by
    intro v
    obtain ⟨a, ρ, ha, hρ0, hρ2, hlt, hle, _⟩ := stereoProj_mem_ball_iff (c v) (hr v)
    exact ⟨a, ρ, ha, hρ0, hρ2, hlt, hle⟩
  let a : Fin n → EuclideanSpace ℝ (Fin (d + 1)) := fun v => Classical.choose (hcap_ex v)
  let ρ : Fin n → ℝ := fun v => Classical.choose (Classical.choose_spec (hcap_ex v))
  have hcap : ∀ v : Fin n,
      ‖a v‖ = 1 ∧ 0 < ρ v ∧ ρ v < 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin d), dist x (c v) < r v ↔ ‖stereoProj x - a v‖ < ρ v) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), dist x (c v) ≤ r v ↔ ‖stereoProj x - a v‖ ≤ ρ v) :=
    fun v => Classical.choose_spec (Classical.choose_spec (hcap_ex v))
  have hadj_cap : ∀ u v : Fin n, Γ.Adj u v →
      ∃ q : EuclideanSpace ℝ (Fin (d + 1)),
        ‖q‖ = 1 ∧ ‖q - a u‖ ≤ ρ u ∧ ‖q - a v‖ ≤ ρ v := by
    intro u v huv
    obtain ⟨x, hxu, hxv⟩ := ((hadj u v).mp huv).2
    have hxu' : dist x (c u) ≤ r u :=
      Metric.mem_closedBall.mp (mixedObj_subset_closedBall _ _ _ hxu)
    have hxv' : dist x (c v) ≤ r v :=
      Metric.mem_closedBall.mp (mixedObj_subset_closedBall _ _ _ hxv)
    exact ⟨stereoProj x, stereoProj_norm_eq_one x,
      ((hcap u).2.2.2.2 x).mp hxu', ((hcap v).2.2.2.2 x).mp hxv'⟩
  have hply_L : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (∑ v ∈ Finset.univ.filter (fun v => ‖q - a v‖ < ρ v),
        1 / ((deg Γ v : ℝ) + 1)) ≤ (L : ℝ) := by
    intro q hq
    by_cases hlast : q.ofLp (Fin.last d) < 1
    · obtain ⟨x, rfl⟩ := stereoProj_surj_of_last_lt_one' hq hlast
      have hfilt : Finset.univ.filter (fun v : Fin n => ‖stereoProj x - a v‖ < ρ v) =
          Finset.univ.filter (fun v : Fin n => dist x (c v) < r v) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((hcap v).2.2.2.1 x).symm
      rw [hfilt]
      exact mirsky_fractionalPly_mixed hd hL hr hadj hh x
    · push Not at hlast
      have hemp : Finset.univ.filter (fun v : Fin n => ‖q - a v‖ < ρ v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _
        exact stereoProj_cap_not_mem_northPole' (by omega) (hr v) (hcap v).2.2.2.1 hq hlast
      rw [hemp, Finset.sum_empty]
      exact Nat.cast_nonneg L
  exact fractionalPly_hasComponentSeparator_optimal hd Γ μ
    (fun v => (hcap v).1) (fun v => (hcap v).2.1) (fun v => (hcap v).2.2.1)
    hadj_cap (Nat.cast_nonneg L) hply_L

/-! ## Section 2: Component-Isolation Helpers for Recursive Sphere Peeling -/

/-- If `A` and `B` cover `Finset.univ \ Z` with no edges of `Γ` between `A` and `B`,
then every connected component of `Γ - Z` is contained in `A` or in `B`. -/
private theorem compVerts_subset_of_noEdge {n : ℕ}
    (Γ : SimpleGraph (Fin n)) (Z A B : Finset (Fin n))
    (hcov : ∀ v : Fin n, v ∉ Z → v ∈ A ∨ v ∈ B)
    (hnoEdge : ∀ u ∈ A, ∀ v ∈ B, ¬ Γ.Adj u v)
    (c : (Γ.induce {v : Fin n | v ∉ Z}).ConnectedComponent) :
    compVerts Γ Z c ⊆ A ∨ compVerts Γ Z c ⊆ B := by
  classical
  let H := Γ.induce {v : Fin n | v ∉ Z}
  have hwalk : ∀ {x y : {v : Fin n // v ∉ Z}}, H.Walk x y →
      (x.1 ∈ A → y.1 ∈ A) ∧ (x.1 ∈ B → y.1 ∈ B) := by
    intro x y w
    induction w with
    | nil => exact ⟨id, id⟩
    | @cons u v z huv _ ih =>
      constructor
      · intro huA
        rcases hcov v.1 v.2 with hvA | hvB
        · exact ih.1 hvA
        · exact False.elim (hnoEdge u.1 huA v.1 hvB huv)
      · intro huB
        rcases hcov v.1 v.2 with hvA | hvB
        · exact False.elim (hnoEdge v.1 hvA u.1 huB huv.symm)
        · exact ih.2 hvB
  by_cases hne : (compVerts Γ Z c).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨hv₀Z, hc₀⟩ := (Finset.mem_filter.mp hv₀).2
    rcases hcov v₀ hv₀Z with hv₀A | hv₀B
    · left
      intro u hu
      obtain ⟨huZ, hcu⟩ := (Finset.mem_filter.mp hu).2
      have hreach : H.Reachable ⟨v₀, hv₀Z⟩ ⟨u, huZ⟩ :=
        SimpleGraph.ConnectedComponent.exact (hc₀.trans hcu.symm)
      exact hreach.elim (fun w => (hwalk w).1 hv₀A)
    · right
      intro u hu
      obtain ⟨huZ, hcu⟩ := (Finset.mem_filter.mp hu).2
      have hreach : H.Reachable ⟨v₀, hv₀Z⟩ ⟨u, huZ⟩ :=
        SimpleGraph.ConnectedComponent.exact (hc₀.trans hcu.symm)
      exact hreach.elim (fun w => (hwalk w).2 hv₀B)
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Finset.empty_subset A

/-- Peeling step for connected components: if `C \ B` splits into `A₁` and `A₂` with no
edges between `A₁` and `A₂`, and `Z' ⊆ A₂`, then every connected component `c` of
`Γ - (Cᶜ ∪ (B ∪ Z'))` either satisfies `compVerts ⊆ A₁`, is empty, or is contained in a
connected component of `Γ - (A₂ᶜ ∪ Z')`. -/
private theorem compVerts_peel_step {n : ℕ} (Γ : SimpleGraph (Fin n))
    (C B A₁ A₂ Z' : Finset (Fin n))
    (hcov : ∀ v ∈ C, v ∉ B → v ∈ A₁ ∨ v ∈ A₂)
    (hnoEdge : ∀ u ∈ A₁, ∀ v ∈ A₂, ¬ Γ.Adj u v)
    (c : (Γ.induce {v : Fin n | v ∉ Cᶜ ∪ (B ∪ Z')}).ConnectedComponent) :
    compVerts Γ (Cᶜ ∪ (B ∪ Z')) c ⊆ A₁ ∨
      ∃ c' : (Γ.induce {v : Fin n | v ∉ A₂ᶜ ∪ Z'}).ConnectedComponent,
        compVerts Γ (Cᶜ ∪ (B ∪ Z')) c ⊆ compVerts Γ (A₂ᶜ ∪ Z') c' := by
  classical
  let Z_all := Cᶜ ∪ (B ∪ Z')
  let A₂' := A₂ \ Z'
  have hcov' : ∀ v : Fin n, v ∉ Z_all → v ∈ A₁ ∨ v ∈ A₂' := by
    intro v hv
    simp only [Z_all, Finset.mem_union, Finset.mem_compl, not_or, not_not] at hv
    rcases hcov v hv.1 hv.2.1 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨h2, hv.2.2⟩)
  have hnoEdge' : ∀ u ∈ A₁, ∀ v ∈ A₂', ¬ Γ.Adj u v :=
    fun u hu v hv => hnoEdge u hu v (Finset.mem_sdiff.mp hv).1
  rcases compVerts_subset_of_noEdge Γ Z_all A₁ A₂' hcov' hnoEdge' c with hsub1 | hsub2
  · exact Or.inl hsub1
  · by_cases hne : (compVerts Γ Z_all c).Nonempty
    · right
      obtain ⟨v₀, hv₀⟩ := hne
      obtain ⟨hv₀Z, hc₀⟩ := (Finset.mem_filter.mp hv₀).2
      have hv₀_mem : v₀ ∉ A₂ᶜ ∪ Z' := by
        have h := Finset.mem_sdiff.mp (hsub2 hv₀)
        simp [h.1, h.2]
      let H₁ := Γ.induce {v : Fin n | v ∉ Z_all}
      let H₂ := Γ.induce {v : Fin n | v ∉ A₂ᶜ ∪ Z'}
      have hwalk_lift : ∀ {x y : {v : Fin n // v ∉ Z_all}},
          H₁.Walk x y → H₁.connectedComponentMk x = c →
          ∃ (hx : x.1 ∉ A₂ᶜ ∪ Z') (hy : y.1 ∉ A₂ᶜ ∪ Z'),
            H₂.Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro x y w hcx
        induction w with
        | @nil u =>
          have hu_c : u.1 ∈ compVerts Γ Z_all c :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hcx⟩
          have hu_m : u.1 ∉ A₂ᶜ ∪ Z' := by
            have h := Finset.mem_sdiff.mp (hsub2 hu_c)
            simp [h.1, h.2]
          exact ⟨hu_m, hu_m, SimpleGraph.Reachable.refl _⟩
        | @cons u v z huv _ ih =>
          have hcv : H₁.connectedComponentMk v = c :=
            (SimpleGraph.ConnectedComponent.sound huv.reachable).symm.trans hcx
          obtain ⟨hv_m, hz_m, hr⟩ := ih hcv
          have hu_c : u.1 ∈ compVerts Γ Z_all c :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hcx⟩
          have hu_m : u.1 ∉ A₂ᶜ ∪ Z' := by
            have h := Finset.mem_sdiff.mp (hsub2 hu_c)
            simp [h.1, h.2]
          exact ⟨hu_m, hz_m,
            (SimpleGraph.Adj.reachable (G := H₂)
              (show H₂.Adj ⟨u.1, hu_m⟩ ⟨v.1, hv_m⟩ from huv)).trans hr⟩
      refine ⟨H₂.connectedComponentMk ⟨v₀, hv₀_mem⟩, ?_⟩
      intro u hu
      obtain ⟨huZ, hcu⟩ := (Finset.mem_filter.mp hu).2
      have hreach : H₁.Reachable ⟨v₀, hv₀Z⟩ ⟨u, huZ⟩ :=
        SimpleGraph.ConnectedComponent.exact (hc₀.trans hcu.symm)
      obtain ⟨hv₀', hu', hreach₂⟩ := hreach.elim (fun w => hwalk_lift w hc₀)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu', ?_⟩
      exact (SimpleGraph.ConnectedComponent.sound hreach₂).symm
    · left
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Finset.empty_subset A₁

/-- Pullback of connected components from `Γ - (Cᶜ ∪ Z_C.map ι)` to `Γ.comap ι - Z_C`
where `ι : Fin k ↪ Fin n` enumerates `C`. -/
private theorem compVerts_comap_pullback {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (ι : Fin k ↪ Fin n)
    (hι_range : ∀ v : Fin n, v ∈ C ↔ ∃ i : Fin k, ι i = v)
    (Z_C : Finset (Fin k))
    (c : (Γ.induce {v : Fin n | v ∉ Cᶜ ∪ Z_C.map ι}).ConnectedComponent) :
    (compVerts Γ (Cᶜ ∪ Z_C.map ι) c = ∅) ∨
      ∃ c' : ((Γ.comap ι).induce {i : Fin k | i ∉ Z_C}).ConnectedComponent,
        compVerts Γ (Cᶜ ∪ Z_C.map ι) c ⊆ (compVerts (Γ.comap ι) Z_C c').map ι := by
  classical
  let Z := Cᶜ ∪ Z_C.map ι
  by_cases hne : (compVerts Γ Z c).Nonempty
  · right
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨hv₀Z, hc₀⟩ := (Finset.mem_filter.mp hv₀).2
    have hv₀C : v₀ ∈ C := by
      by_contra h
      exact hv₀Z (Finset.mem_union_left _ (Finset.mem_compl.mpr h))
    obtain ⟨i₀, hi₀⟩ := (hι_range v₀).mp hv₀C
    have hi₀Z : i₀ ∉ Z_C := by
      intro hmem
      apply hv₀Z
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i₀, hmem, hi₀⟩)
    let H₁ := Γ.induce {v : Fin n | v ∉ Z}
    let H₂ := (Γ.comap ι).induce {i : Fin k | i ∉ Z_C}
    have hpre_elem : ∀ x : {v : Fin n // v ∉ Z},
        ∃ i : {j : Fin k // j ∉ Z_C}, ι i.1 = x.1 := by
      intro x
      have hxC : x.1 ∈ C := by
        by_contra h
        exact x.2 (Finset.mem_union_left _ (Finset.mem_compl.mpr h))
      obtain ⟨i, hi⟩ := (hι_range x.1).mp hxC
      have hiZ : i ∉ Z_C := by
        intro hmem
        exact x.2 (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, hmem, hi⟩))
      exact ⟨⟨i, hiZ⟩, hi⟩
    have hwalk_pull : ∀ {x y : {v : Fin n // v ∉ Z}}, H₁.Walk x y →
        ∀ (ix iy : {j : Fin k // j ∉ Z_C}), ι ix.1 = x.1 → ι iy.1 = y.1 →
          H₂.Reachable ix iy := by
      intro x y w
      induction w with
      | nil =>
        intro ix iy hix hiy
        have heq : ix = iy := Subtype.ext (ι.injective (hix.trans hiy.symm))
        subst heq
        exact SimpleGraph.Reachable.refl _
      | @cons u v z huv _ ih =>
        intro iu iz hiu hiz
        obtain ⟨iv, hiv⟩ := hpre_elem v
        have hadj₂ : H₂.Adj iu iv := by
          change Γ.Adj (ι iu.1) (ι iv.1)
          rw [hiu, hiv]
          exact huv
        exact (SimpleGraph.Adj.reachable hadj₂).trans (ih iv iz hiv hiz)
    refine ⟨H₂.connectedComponentMk ⟨i₀, hi₀Z⟩, ?_⟩
    intro u hu
    obtain ⟨huZ, hcu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨iu, hiu⟩ := hpre_elem ⟨u, huZ⟩
    have hreach₁ : H₁.Reachable ⟨v₀, hv₀Z⟩ ⟨u, huZ⟩ :=
      SimpleGraph.ConnectedComponent.exact (hc₀.trans hcu.symm)
    have hreach₂ : H₂.Reachable ⟨i₀, hi₀Z⟩ iu :=
      hreach₁.elim (fun w => hwalk_pull w ⟨i₀, hi₀Z⟩ iu hi₀ hiu)
    refine Finset.mem_map.mpr ⟨iu.1, ?_, hiu⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ iu.1, iu.2, ?_⟩
    exact (SimpleGraph.ConnectedComponent.sound hreach₂).symm
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Degree sum of an induced subgraph on `C` is at most the degree sum of `Γ` over `C`. -/
private theorem sum_deg_comap_le {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (ι : Fin k ↪ Fin n)
    (hι_range : ∀ v : Fin n, v ∈ C ↔ ∃ i : Fin k, ι i = v) :
    (∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1)) ≤
      ∑ v ∈ C, ((deg Γ v : ℝ) + 1) := by
  classical
  have hdeg_le : ∀ i : Fin k, deg (Γ.comap ι) i ≤ deg Γ (ι i) := by
    intro i
    unfold deg
    refine Finset.card_le_card_of_injOn ι ?_ (fun _ _ _ _ h => ι.injective h)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  have hmap_eq : Finset.univ.map ι = C := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact (hι_range v).symm
  calc
    ∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1)
        ≤ ∑ i : Fin k, ((deg Γ (ι i) : ℝ) + 1) :=
          Finset.sum_le_sum (fun i _ => by exact_mod_cast Nat.add_le_add_right (hdeg_le i) 1)
    _ = ∑ v ∈ Finset.univ.map ι, ((deg Γ v : ℝ) + 1) :=
          (Finset.sum_map Finset.univ ι (fun v => ((deg Γ v : ℝ) + 1))).symm
    _ = ∑ v ∈ C, ((deg Γ v : ℝ) + 1) := by rw [hmap_eq]

/-- In a mixed ball–sphere realization, a vertex strictly nested inside a sphere `v` is neither
equal nor adjacent to `v`. -/
private theorem nestLT_not_eq_and_not_adj {n d : ℕ} (hd : 1 ≤ d)
    {Γ : SimpleGraph (Fin n)}
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔ u ≠ v ∧
      (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {u v : Fin n} (huv : NestLT isBall c r u v) :
    u ≠ v ∧ ¬ Γ.Adj u v := by
  refine ⟨fun h => by subst h; exact nestLT_irrefl hd hr u huv, fun hadj_uv => ?_⟩
  obtain ⟨z, hzu, hzv⟩ := ((hadj u v).mp hadj_uv).2
  have hz_ball : dist z (c v) < r v :=
    Metric.mem_ball.mp (huv.2 (mixedObj_subset_closedBall _ _ _ hzu))
  have hz_sph : dist z (c v) = r v := by
    unfold mixedObj at hzv
    rw [huv.1] at hzv
    exact Metric.mem_sphere.mp (by simpa using hzv)
  linarith

/-! ## Section 3: Unconditional Parametric Peeling Separator -/

/-- Strong-induction peeling core on a subset `C ⊆ Hᶜ` of low-degree vertices (`deg v + 1 < s`):
either `C` has mass `≤ 2/3`, or `C` is `L`-nested (apply Mirsky + Gaussian separator once), or
a long `NestLT`-chain exists and we either cut at a balanced sphere (cost `≤ s`, once) or peel
a geometrically small sphere neighborhood (cost telescopes against `∑_{v ∈ C \ C'} (deg v + 1)`). -/
private theorem mixedBallSphere_peeling_core {d n L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔ u ≠ v ∧
      (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {s : ℝ} (hs : 1 ≤ s) :
    let D : ℝ := ∑ v : Fin n, ((deg Γ v : ℝ) + 1)
    let S_gauss : ℝ := 6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
      D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
    ∀ (m : ℕ) (C : Finset (Fin n)), C.card ≤ m →
      (∀ v ∈ C, ((deg Γ v : ℝ) + 1) < s) →
      ∃ Z : Finset (Fin n), Z ⊆ C ∧
        (Z.card : ℝ) ≤
          s + ((8 * Real.log D + 8) / (L : ℝ)) * (∑ v ∈ C, ((deg Γ v : ℝ) + 1)) + S_gauss ∧
        ∀ comp : (Γ.induce {v : Fin n | v ∉ Cᶜ ∪ Z}).ConnectedComponent,
          μ.measure (compVerts Γ (Cᶜ ∪ Z) comp) ≤ 2 / 3 := by
  classical
  intro D S_gauss m
  have hd1 : 1 ≤ d := by omega
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hD_ge1 : 1 ≤ D := by
    have hmem : (⟨0, μ.pos_n⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have h1 : (1 : ℝ) ≤ (deg Γ ⟨0, μ.pos_n⟩ : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (deg Γ ⟨0, μ.pos_n⟩)]
    exact h1.trans (Finset.single_le_sum (f := fun v : Fin n => ((deg Γ v : ℝ) + 1))
      (fun v _ => by positivity) hmem)
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  have hpeel_coeff_nn : 0 ≤ (8 * Real.log D + 8) / (L : ℝ) := by positivity
  have hS_gauss_nn : 0 ≤ S_gauss := by
    dsimp only [S_gauss]
    have hD_nn : 0 ≤ D := by linarith
    positivity
  induction m with
  | zero =>
    intro C hcard _
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine ⟨∅, Finset.empty_subset C, ?_, fun comp => ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero, hC0, Finset.sum_empty, mul_zero, add_zero]
      linarith
    · have hemp : compVerts Γ (Cᶜ ∪ ∅) comp = ∅ := by
        ext v
        simp [compVerts, hC0]
      rw [hemp]
      unfold ProbMeasure.measure
      rw [Finset.sum_empty]
      norm_num
  | succ m ih =>
    intro C hcard hlow
    by_cases hsmall : μ.measure C ≤ 2 / 3
    · refine ⟨∅, Finset.empty_subset C, ?_, fun comp => ?_⟩
      · have hsum_nn : 0 ≤ ∑ v ∈ C, ((deg Γ v : ℝ) + 1) :=
          Finset.sum_nonneg (fun v _ => by positivity)
        have hmul_nn : 0 ≤ ((8 * Real.log D + 8) / (L : ℝ)) * ∑ v ∈ C, ((deg Γ v : ℝ) + 1) :=
          mul_nonneg hpeel_coeff_nn hsum_nn
        simp only [Finset.card_empty, Nat.cast_zero]
        linarith
      · have hsub : compVerts Γ (Cᶜ ∪ ∅) comp ⊆ C := by
          intro v hv
          have hvZ := (Finset.mem_filter.mp hv).2.1
          simpa using hvZ
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun v _ _ => le_of_lt (μ.pos v))).trans hsmall
    · push Not at hsmall
      have hC_pos : 0 < μ.measure C := by linarith
      -- Enumerate `C` via `ι : Fin C.card ↪ Fin n`
      let eC : Fin C.card ≃ {v // v ∈ C} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
      let ι : Fin C.card ↪ Fin n :=
        ⟨fun i => (eC i).1, fun i j hij => eC.injective (Subtype.ext hij)⟩
      have hι_range : ∀ v : Fin n, v ∈ C ↔ ∃ i : Fin C.card, ι i = v := by
        intro v
        constructor
        · intro hv; exact ⟨eC.symm ⟨v, hv⟩, by simp [ι]⟩
        · rintro ⟨i, rfl⟩; exact (eC i).2
      let isBallC : Fin C.card → Bool := fun i => isBall (ι i)
      let cC : Fin C.card → EuclideanSpace ℝ (Fin d) := fun i => c (ι i)
      let rC : Fin C.card → ℝ := fun i => r (ι i)
      by_cases hnest : HasNestingHeight isBallC cC rC L
      · -- Case 1: `C` is `L`-nested; apply Mirsky + Gaussian separator once.
        let μC : ProbMeasure C.card :=
          { weight := fun i => μ (ι i) / μ.measure C
            pos := fun i => div_pos (μ.pos (ι i)) hC_pos
            sum_eq_one := by
              rw [← Finset.sum_div]
              have hmap : Finset.univ.map ι = C := by
                ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and]
                exact (hι_range v).symm
              have hsum : ∑ i : Fin C.card, μ (ι i) = μ.measure C := by
                calc
                  ∑ i : Fin C.card, μ (ι i) = ∑ v ∈ Finset.univ.map ι, μ v :=
                    (Finset.sum_map Finset.univ ι (fun v => μ v)).symm
                  _ = μ.measure C := by rw [hmap]; rfl
              rw [hsum, div_self (ne_of_gt hC_pos)] }
        have hadjC : ∀ i j : Fin C.card, (Γ.comap ι).Adj i j ↔ i ≠ j ∧
            (mixedObj (isBallC i) (cC i) (rC i) ∩
              mixedObj (isBallC j) (cC j) (rC j)).Nonempty := by
          intro i j
          change Γ.Adj (ι i) (ι j) ↔ _
          rw [hadj (ι i) (ι j), ι.injective.ne_iff]
        obtain ⟨Z_C, hZ_C_card, hZ_C_comp⟩ :=
          mixedBallSphere_nested_hasComponentSeparator_optimal hd hL1 (Γ.comap ι) μC
            (fun i => hr (ι i)) hadjC hnest
        let Z : Finset (Fin n) := Z_C.map ι
        have hZ_sub : Z ⊆ C := by
          intro v hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
          exact (eC i).2
        have hZ_le_gauss : (Z.card : ℝ) ≤ S_gauss := by
          have hcard_eq : Z.card = Z_C.card := Finset.card_map ι
          rw [hcard_eq]
          have hDC_le : ∑ i : Fin C.card, ((deg (Γ.comap ι) i : ℝ) + 1) ≤ D :=
            (sum_deg_comap_le Γ C ι hι_range).trans
              (Finset.sum_le_univ_sum_of_nonneg (fun v => by positivity))
          have hk_le : (C.card : ℝ) ≤ (n : ℝ) := by
            have : C.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ C
            exact_mod_cast this
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hp1 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
          have hp2 : (0 : ℝ) ≤ 1 - 2 / (d : ℝ) := by
            rw [sub_nonneg, div_le_one hd_pos]
            exact_mod_cast hd
          have hDC_nn : 0 ≤ ∑ i : Fin C.card, ((deg (Γ.comap ι) i : ℝ) + 1) :=
            Finset.sum_nonneg (fun i _ => by positivity)
          have h1 : (∑ i : Fin C.card, ((deg (Γ.comap ι) i : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) ≤
              D ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_le_rpow hDC_nn hDC_le hp1
          have h2 : (C.card : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) ≤ (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le hp2
          have hfac : 0 ≤ 6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
            positivity
          have h3 := mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Real.rpow_nonneg (by linarith) _)
          have h4 := mul_le_mul_of_nonneg_left h3 hfac
          dsimp only [S_gauss]
          linarith [hZ_C_card, show
            6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
              ((∑ i : Fin C.card, ((deg (Γ.comap ι) i : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
                (C.card : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))) =
            6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
              (∑ i : Fin C.card, ((deg (Γ.comap ι) i : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
              (C.card : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) by ring,
            show 6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
              (D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))) =
            6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
              D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) by ring]
        refine ⟨Z, hZ_sub, ?_, fun comp => ?_⟩
        · have hsum_nn : 0 ≤ ∑ v ∈ C, ((deg Γ v : ℝ) + 1) :=
            Finset.sum_nonneg (fun v _ => by positivity)
          have hmul_nn : 0 ≤ ((8 * Real.log D + 8) / (L : ℝ)) * ∑ v ∈ C, ((deg Γ v : ℝ) + 1) :=
            mul_nonneg hpeel_coeff_nn hsum_nn
          linarith
        · rcases compVerts_comap_pullback Γ C ι hι_range Z_C comp with hemp | ⟨c', hsub⟩
          · rw [hemp]; unfold ProbMeasure.measure; rw [Finset.sum_empty]; norm_num
          · have hle_map : μ.measure (compVerts Γ (Cᶜ ∪ Z) comp) ≤
                μ.measure ((compVerts (Γ.comap ι) Z_C c').map ι) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (μ.pos v))
            have hmap_meas : μ.measure ((compVerts (Γ.comap ι) Z_C c').map ι) =
                μ.measure C * μC.measure (compVerts (Γ.comap ι) Z_C c') := by
              unfold ProbMeasure.measure
              rw [Finset.sum_map, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              dsimp only [μC]
              field_simp [ne_of_gt hC_pos]
              rfl
            have hC_le1 : μ.measure C ≤ 1 := μ.measure_le_one C
            have hcomp_le := hZ_C_comp c'
            have hμC_nn : 0 ≤ μC.measure (compVerts (Γ.comap ι) Z_C c') :=
              Finset.sum_nonneg (fun i _ => le_of_lt (μC.pos i))
            nlinarith
      · -- Case 2: a strictly ascending `NestLT`-chain of length `L + 1` exists in `C`.
        unfold HasNestingHeight at hnest
        push Not at hnest
        obtain ⟨len, f₀, hf₀_mono, hlen_gt⟩ := hnest
        -- Shift by 1 to obtain a chain of `L` SPHERES `g : Fin L → Fin n` inside `C`.
        let g : Fin L → Fin n := fun i => ι (f₀ ⟨i.val + 1, by omega⟩)
        have hg_mem : ∀ i : Fin L, g i ∈ C := fun i => (eC (f₀ ⟨i.val + 1, by omega⟩)).2
        have hg_mono : ∀ i j : Fin L, i < j → NestLT isBall c r (g i) (g j) := fun i j hij =>
          hf₀_mono ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by exact Nat.add_lt_add_right hij 1)
        have hg_sph : ∀ i : Fin L, isBall (g i) = false := fun i =>
          (hf₀_mono ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ (by simp [Fin.lt_def])).1
        have hg_inj : Function.Injective g := by
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h := hg_mono i j hlt
            rw [hij] at h
            exact nestLT_irrefl hd1 hr (g j) h
          · have h := hg_mono j i hgt
            rw [hij] at h
            exact nestLT_irrefl hd1 hr (g j) h
        -- For each `i : Fin L`, partition `C` into `IntC i`, `NC i`, and `ExtC i`.
        let IntC : Fin L → Finset (Fin n) := fun i =>
          C.filter (fun u => NestLT isBall c r u (g i))
        let NC : Fin L → Finset (Fin n) := fun i =>
          C.filter (fun u => u = g i ∨ Γ.Adj u (g i))
        let ExtC : Fin L → Finset (Fin n) := fun i =>
          C.filter (fun u => u ≠ g i ∧ ¬ Γ.Adj u (g i) ∧ ¬ NestLT isBall c r u (g i))
        have hNC_card : ∀ i : Fin L, ((NC i).card : ℝ) ≤ (deg Γ (g i) : ℝ) + 1 := by
          intro i
          have hsub : NC i ⊆ insert (g i) (Finset.univ.filter (fun u => Γ.Adj (g i) u)) := by
            intro u hu
            rcases (Finset.mem_filter.mp hu).2 with rfl | hadj_u
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                ⟨Finset.mem_univ u, hadj_u.symm⟩)
          have hcard_le : (NC i).card ≤ deg Γ (g i) + 1 :=
            (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          exact_mod_cast hcard_le
        have hcov_i : ∀ i : Fin L, ∀ v ∈ C, v ∉ NC i → v ∈ IntC i ∨ v ∈ ExtC i := by
          intro i v hvC hvN
          have hnot : ¬ (v = g i ∨ Γ.Adj v (g i)) := fun h =>
            hvN (Finset.mem_filter.mpr ⟨hvC, h⟩)
          push Not at hnot
          by_cases hnest_v : NestLT isBall c r v (g i)
          · exact Or.inl (Finset.mem_filter.mpr ⟨hvC, hnest_v⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hvC, hnot.1, hnot.2, hnest_v⟩)
        have hnoEdge_i : ∀ i : Fin L, ∀ u ∈ IntC i, ∀ w ∈ ExtC i, ¬ Γ.Adj u w := by
          intro i u hu w hw
          have hu_in : NestLT isBall c r u (g i) := (Finset.mem_filter.mp hu).2
          have hw_out := (Finset.mem_filter.mp hw).2
          exact sphere_closedNbhd_separates hd hr hadj (hg_sph i) hu_in
            hw_out.1 hw_out.2.1 hw_out.2.2
        have hInt_Ext_disj : ∀ i : Fin L, Disjoint (IntC i) (ExtC i) := by
          intro i
          rw [Finset.disjoint_left]
          intro u hu hw
          exact (Finset.mem_filter.mp hw).2.2.2 (Finset.mem_filter.mp hu).2
        have hInt_mono : ∀ i j : Fin L, i ≤ j → IntC i ⊆ IntC j := by
          intro i j hij u hu
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact hu
          · have hu_m := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨hu_m.1, nestLT_trans hu_m.2 (hg_mono i j hlt)⟩
        -- Subcase 2a: some sphere `g i` already balances `IntC i` and `ExtC i` (`≤ 2/3` each).
        by_cases hbal : ∃ i : Fin L, μ.measure (IntC i) ≤ 2 / 3 ∧ μ.measure (ExtC i) ≤ 2 / 3
        · obtain ⟨i, hInt_le, hExt_le⟩ := hbal
          refine ⟨NC i, Finset.filter_subset _ C, ?_, fun comp => ?_⟩
          · have hNC_le_s : ((NC i).card : ℝ) ≤ s :=
              (hNC_card i).trans (le_of_lt (hlow (g i) (hg_mem i)))
            have hsum_nn : 0 ≤ ∑ v ∈ C, ((deg Γ v : ℝ) + 1) :=
              Finset.sum_nonneg (fun v _ => by positivity)
            have hmul_nn : 0 ≤ ((8 * Real.log D + 8) / (L : ℝ)) *
                ∑ v ∈ C, ((deg Γ v : ℝ) + 1) := mul_nonneg hpeel_coeff_nn hsum_nn
            linarith
          · have hcov_all : ∀ v : Fin n, v ∉ Cᶜ ∪ NC i → v ∈ IntC i ∨ v ∈ ExtC i := by
              intro v hv
              simp only [Finset.mem_union, Finset.mem_compl, not_or, not_not] at hv
              exact hcov_i i v hv.1 hv.2
            rcases compVerts_subset_of_noEdge Γ (Cᶜ ∪ NC i) (IntC i) (ExtC i)
                hcov_all (hnoEdge_i i) comp with hsub1 | hsub2
            · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub1
                (fun v _ _ => le_of_lt (μ.pos v))).trans hInt_le
            · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub2
                (fun v _ _ => le_of_lt (μ.pos v))).trans hExt_le
        · -- Subcase 2b: every `i : Fin L` has either `μ(IntC i) > 2/3` or `μ(ExtC i) > 2/3`.
          push Not at hbal
          have hExt_of_Int : ∀ i : Fin L, μ.measure (IntC i) ≤ 2 / 3 →
              2 / 3 < μ.measure (ExtC i) := fun i h => hbal i h
          have hExt_le_of_Int_gt : ∀ i : Fin L, 2 / 3 < μ.measure (IntC i) →
              μ.measure (ExtC i) ≤ 2 / 3 := by
            intro i hgt
            have hsum1 : μ.measure (IntC i) + μ.measure (ExtC i) ≤ 1 := by
              unfold ProbMeasure.measure
              rw [← Finset.sum_union (hInt_Ext_disj i)]
              exact μ.measure_le_one _
            linarith
          -- Find threshold `k ∈ {0, ..., L}` separating `μ(IntC i) ≤ 2/3` from `μ(IntC i) > 2/3`.
          let S_big : Finset (Fin L) := Finset.univ.filter (fun i => 2 / 3 < μ.measure (IntC i))
          have hthresh : ∃ k : ℕ, k ≤ L ∧
              (∀ i : Fin L, i.val < k → μ.measure (IntC i) ≤ 2 / 3) ∧
              (∀ i : Fin L, k ≤ i.val → μ.measure (ExtC i) ≤ 2 / 3) := by
            by_cases hne : S_big.Nonempty
            · let i_min := S_big.min' hne
              refine ⟨i_min.val, le_of_lt i_min.isLt, fun i hi => ?_, fun i hi => ?_⟩
              · by_contra hgt; push Not at hgt
                have hmem : i ∈ S_big := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
                have hle : i_min ≤ i := Finset.min'_le S_big i hmem
                exact not_le_of_gt hi hle
              · have hmin_gt : 2 / 3 < μ.measure (IntC i_min) :=
                  (Finset.mem_filter.mp (Finset.min'_mem S_big hne)).2
                have hi_gt : 2 / 3 < μ.measure (IntC i) :=
                  lt_of_lt_of_le hmin_gt
                    (Finset.sum_le_sum_of_subset_of_nonneg (hInt_mono i_min i hi)
                      (fun v _ _ => le_of_lt (μ.pos v)))
                exact hExt_le_of_Int_gt i hi_gt
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              refine ⟨L, le_refl L, fun i _ => ?_, fun i hi => absurd hi (not_le_of_gt i.isLt)⟩
              by_contra hgt; push Not at hgt
              have hmem : i ∈ S_big := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
              rw [hne] at hmem
              exact Finset.notMem_empty i hmem
          obtain ⟨k, hk_le, hlow_k, hhigh_k⟩ := hthresh
          by_cases hleft : L ≤ 2 * k
          · -- Half A: `k ≥ L / 2` spheres have `μ(IntC i) ≤ 2/3`; peel `NC i₀` and keep `ExtC i₀`.
            have hk1 : 1 ≤ k := by omega
            let a : Fin k → ℝ := fun j => (deg Γ (g ⟨j.val, by omega⟩) : ℝ) + 1
            have ha1 : ∀ j : Fin k, 1 ≤ a j := fun j => by
              dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) (deg Γ (g ⟨j.val, by omega⟩))]
            let g_sub : Fin k ↪ Fin n :=
              ⟨fun j => g ⟨j.val, by omega⟩, fun j₁ j₂ h =>
                Fin.ext (congrArg (Fin.val (n := L)) (hg_inj h))⟩
            have ha_sum : ∑ j : Fin k, a j ≤ D := by
              have heq : ∑ j : Fin k, a j = ∑ v ∈ Finset.univ.map g_sub, ((deg Γ v : ℝ) + 1) := by
                rw [Finset.sum_map]; rfl
              rw [heq]
              exact Finset.sum_le_univ_sum_of_nonneg (fun v => by positivity)
            obtain ⟨j₀, hj₀⟩ := seq_geometric_growth_min hk1 hD_ge1 a ha1 ha_sum
            let i₀ : Fin L := ⟨j₀.val, by omega⟩
            let C' : Finset (Fin n) := ExtC i₀
            have hC'_sub : C' ⊆ C := Finset.filter_subset _ C
            have hC'_lt : C'.card < C.card := by
              refine Finset.card_lt_card ⟨hC'_sub, ?_⟩
              intro hsub
              have hmem : g i₀ ∈ C' := hsub (hg_mem i₀)
              exact (Finset.mem_filter.mp hmem).2.1 rfl
            have hC'_card_le : C'.card ≤ m := by omega
            have hC'_low : ∀ v ∈ C', ((deg Γ v : ℝ) + 1) < s :=
              fun v hv => hlow v (hC'_sub hv)
            obtain ⟨Z', hZ'_sub, hZ'_card, hZ'_comp⟩ := ih C' hC'_card_le hC'_low
            -- Prefix vertices `g 0, ..., g j₀` all lie in `C \ C'`.
            let prefIdx : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.val ≤ j₀.val)
            have hpref_sub : prefIdx.map g_sub ⊆ C \ C' := by
              intro v hv
              obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
              have hj_le : j.val ≤ j₀.val := (Finset.mem_filter.mp hj).2
              refine Finset.mem_sdiff.mpr ⟨hg_mem ⟨j.val, by omega⟩, fun hmem => ?_⟩
              have hcond := (Finset.mem_filter.mp hmem).2
              rcases eq_or_lt_of_le hj_le with heq | hlt
              · exact hcond.1 (by dsimp only [g_sub, i₀]; exact congrArg g (Fin.ext heq))
              · exact hcond.2.2 (hg_mono ⟨j.val, by omega⟩ i₀ hlt)
            have hpref_le : (∑ j ∈ prefIdx, a j) ≤ ∑ v ∈ C \ C', ((deg Γ v : ℝ) + 1) := by
              have heq : ∑ j ∈ prefIdx, a j = ∑ v ∈ prefIdx.map g_sub, ((deg Γ v : ℝ) + 1) := by
                rw [Finset.sum_map]; rfl
              rw [heq]
              exact Finset.sum_le_sum_of_subset_of_nonneg hpref_sub (fun v _ _ => by positivity)
            have hcoeff_le : (2 * Real.log D + 2) / (k : ℝ) ≤ (8 * Real.log D + 8) / (L : ℝ) := by
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
              have hLk : (L : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hleft
              rw [div_le_div_iff₀ hk_pos hL_pos]
              nlinarith
            have hNC_le_peel : ((NC i₀).card : ℝ) ≤
                ((8 * Real.log D + 8) / (L : ℝ)) * ∑ v ∈ C \ C', ((deg Γ v : ℝ) + 1) := by
              have h1 : ((NC i₀).card : ℝ) ≤ a j₀ := hNC_card i₀
              have h2 : ((2 * Real.log D + 2) / (k : ℝ)) * (∑ j ∈ prefIdx, a j) ≤
                  ((8 * Real.log D + 8) / (L : ℝ)) * ∑ v ∈ C \ C', ((deg Γ v : ℝ) + 1) :=
                mul_le_mul hcoeff_le hpref_le
                  (Finset.sum_nonneg (fun j _ => by linarith [ha1 j])) hpeel_coeff_nn
              exact h1.trans (hj₀.trans h2)
            refine ⟨NC i₀ ∪ Z', Finset.union_subset (Finset.filter_subset _ C)
              (hZ'_sub.trans hC'_sub), ?_, fun comp => ?_⟩
            · have hcard_u : ((NC i₀ ∪ Z').card : ℝ) ≤ ((NC i₀).card : ℝ) + (Z'.card : ℝ) := by
                exact_mod_cast Finset.card_union_le (NC i₀) Z'
              have hsum_split : (∑ v ∈ C \ C', ((deg Γ v : ℝ) + 1)) +
                  (∑ v ∈ C', ((deg Γ v : ℝ) + 1)) = ∑ v ∈ C, ((deg Γ v : ℝ) + 1) := by
                rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hC'_sub]
              have hcomb : ((8 * Real.log D + 8) / (L : ℝ)) *
                    (∑ v ∈ C \ C', ((deg Γ v : ℝ) + 1)) +
                  ((8 * Real.log D + 8) / (L : ℝ)) * (∑ v ∈ C', ((deg Γ v : ℝ) + 1)) =
                  ((8 * Real.log D + 8) / (L : ℝ)) * ∑ v ∈ C, ((deg Γ v : ℝ) + 1) := by
                rw [← mul_add, hsum_split]
              linarith
            · rcases compVerts_peel_step Γ C (NC i₀) (IntC i₀) C' Z'
                (hcov_i i₀) (hnoEdge_i i₀) comp with hsub1 | ⟨c', hsub2⟩
              · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub1
                  (fun v _ _ => le_of_lt (μ.pos v))).trans (hlow_k i₀ j₀.isLt)
              · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub2
                  (fun v _ _ => le_of_lt (μ.pos v))).trans (hZ'_comp c')
          · -- Half B: `L - k ≥ L / 2` spheres have `μ(ExtC i) ≤ 2/3`; reverse order, keep `IntC`.
            let rLen : ℕ := L - k
            have hrLen_ge : L ≤ 2 * rLen := by omega
            have hrLen1 : 1 ≤ rLen := by omega
            let revIdx : Fin rLen → Fin L := fun j => ⟨L - 1 - j.val, by omega⟩
            have hrev_inj : Function.Injective revIdx := by
              intro j₁ j₂ h
              have hv := congrArg Fin.val h
              dsimp only [revIdx] at hv
              exact Fin.ext (by omega)
            let a : Fin rLen → ℝ := fun j => (deg Γ (g (revIdx j)) : ℝ) + 1
            have ha1 : ∀ j : Fin rLen, 1 ≤ a j := fun j => by
              dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) (deg Γ (g (revIdx j)))]
            let g_sub : Fin rLen ↪ Fin n :=
              ⟨fun j => g (revIdx j), fun j₁ j₂ h => hrev_inj (hg_inj h)⟩
            have ha_sum : ∑ j : Fin rLen, a j ≤ D := by
              have heq : ∑ j : Fin rLen, a j =
                  ∑ v ∈ Finset.univ.map g_sub, ((deg Γ v : ℝ) + 1) := by
                rw [Finset.sum_map]; rfl
              rw [heq]
              exact Finset.sum_le_univ_sum_of_nonneg (fun v => by positivity)
            obtain ⟨j₀, hj₀⟩ := seq_geometric_growth_min hrLen1 hD_ge1 a ha1 ha_sum
            let i₀ : Fin L := revIdx j₀
            let C' : Finset (Fin n) := IntC i₀
            have hC'_sub : C' ⊆ C := Finset.filter_subset _ C
            have hC'_lt : C'.card < C.card := by
              refine Finset.card_lt_card ⟨hC'_sub, ?_⟩
              intro hsub
              have hmem : g i₀ ∈ C' := hsub (hg_mem i₀)
              exact nestLT_irrefl hd1 hr (g i₀) (Finset.mem_filter.mp hmem).2
            have hC'_card_le : C'.card ≤ m := by omega
            have hC'_low : ∀ v ∈ C', ((deg Γ v : ℝ) + 1) < s :=
              fun v hv => hlow v (hC'_sub hv)
            obtain ⟨Z', hZ'_sub, hZ'_card, hZ'_comp⟩ := ih C' hC'_card_le hC'_low
            -- Reversed prefix vertices `g (L-1), ..., g (L-1-j₀)` all lie in `C \ IntC i₀`.
            let prefIdx : Finset (Fin rLen) :=
              Finset.univ.filter (fun j : Fin rLen => j.val ≤ j₀.val)
            have hpref_sub : prefIdx.map g_sub ⊆ C \ C' := by
              intro v hv
              obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
              have hj_le : j.val ≤ j₀.val := (Finset.mem_filter.mp hj).2
              refine Finset.mem_sdiff.mpr ⟨hg_mem (revIdx j), fun hmem => ?_⟩
              have hnest_j : NestLT isBall c r (g (revIdx j)) (g i₀) :=
                (Finset.mem_filter.mp hmem).2
              rcases eq_or_lt_of_le hj_le with heq | hlt
              · have heq' : revIdx j = i₀ := by
                  apply Fin.ext; simp only [i₀, revIdx]; omega
                rw [heq'] at hnest_j
                exact nestLT_irrefl hd1 hr (g i₀) hnest_j
              · have hlt' : i₀ < revIdx j := by
                  simp only [i₀, revIdx, Fin.lt_def]; omega
                exact nestLT_irrefl hd1 hr (g i₀)
                  (nestLT_trans (hg_mono i₀ (revIdx j) hlt') hnest_j)
            have hpref_le : (∑ j ∈ prefIdx, a j) ≤ ∑ v ∈ C \ C', ((deg Γ v : ℝ) + 1) := by
              have heq : ∑ j ∈ prefIdx, a j = ∑ v ∈ prefIdx.map g_sub, ((deg Γ v : ℝ) + 1) := by
                rw [Finset.sum_map]; rfl
              rw [heq]
              exact Finset.sum_le_sum_of_subset_of_nonneg hpref_sub (fun v _ _ => by positivity)
            have hcoeff_le :
                (2 * Real.log D + 2) / (rLen : ℝ) ≤ (8 * Real.log D + 8) / (L : ℝ) := by
              have hr_pos : (0 : ℝ) < (rLen : ℝ) := by exact_mod_cast (by omega : 0 < rLen)
              have hLr : (L : ℝ) ≤ 2 * (rLen : ℝ) := by exact_mod_cast hrLen_ge
              rw [div_le_div_iff₀ hr_pos hL_pos]
              nlinarith
            have hNC_le_peel : ((NC i₀).card : ℝ) ≤
                ((8 * Real.log D + 8) / (L : ℝ)) * ∑ v ∈ C \ C', ((deg Γ v : ℝ) + 1) := by
              have h1 : ((NC i₀).card : ℝ) ≤ a j₀ := hNC_card i₀
              have h2 : ((2 * Real.log D + 2) / (rLen : ℝ)) * (∑ j ∈ prefIdx, a j) ≤
                  ((8 * Real.log D + 8) / (L : ℝ)) * ∑ v ∈ C \ C', ((deg Γ v : ℝ) + 1) :=
                mul_le_mul hcoeff_le hpref_le
                  (Finset.sum_nonneg (fun j _ => by linarith [ha1 j])) hpeel_coeff_nn
              exact h1.trans (hj₀.trans h2)
            refine ⟨NC i₀ ∪ Z', Finset.union_subset (Finset.filter_subset _ C)
              (hZ'_sub.trans hC'_sub), ?_, fun comp => ?_⟩
            · have hcard_u : ((NC i₀ ∪ Z').card : ℝ) ≤ ((NC i₀).card : ℝ) + (Z'.card : ℝ) := by
                exact_mod_cast Finset.card_union_le (NC i₀) Z'
              have hsum_split : (∑ v ∈ C \ C', ((deg Γ v : ℝ) + 1)) +
                  (∑ v ∈ C', ((deg Γ v : ℝ) + 1)) = ∑ v ∈ C, ((deg Γ v : ℝ) + 1) := by
                rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hC'_sub]
              have hcomb : ((8 * Real.log D + 8) / (L : ℝ)) *
                    (∑ v ∈ C \ C', ((deg Γ v : ℝ) + 1)) +
                  ((8 * Real.log D + 8) / (L : ℝ)) * (∑ v ∈ C', ((deg Γ v : ℝ) + 1)) =
                  ((8 * Real.log D + 8) / (L : ℝ)) * ∑ v ∈ C, ((deg Γ v : ℝ) + 1) := by
                rw [← mul_add, hsum_split]
              linarith
            · have hcov_swap : ∀ v ∈ C, v ∉ NC i₀ → v ∈ ExtC i₀ ∨ v ∈ C' :=
                fun v hvC hvN => (hcov_i i₀ v hvC hvN).symm
              have hnoEdge_swap : ∀ u ∈ ExtC i₀, ∀ v ∈ C', ¬ Γ.Adj u v :=
                fun u hu v hv huv => hnoEdge_i i₀ v hv u hu huv.symm
              rcases compVerts_peel_step Γ C (NC i₀) (ExtC i₀) C' Z'
                hcov_swap hnoEdge_swap comp with hsub1 | ⟨c', hsub2⟩
              · have hi₀_ge : k ≤ i₀.val := by dsimp only [i₀, revIdx]; omega
                exact (Finset.sum_le_sum_of_subset_of_nonneg hsub1
                  (fun v _ _ => le_of_lt (μ.pos v))).trans (hhigh_k i₀ hi₀_ge)
              · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub2
                  (fun v _ _ => le_of_lt (μ.pos v))).trans (hZ'_comp c')

/-- **Parametric unconditional peeling separator for mixed ball–sphere graphs** (`2 ≤ d`,
ANY `L ≥ 2`, NO nesting bound and NO ply bound):
`|Z| ≤ 3 D^{1/d} n^{1 - 2/d} + ((8 ln D + 8) / L) D + 6144 √d L^{1/d} D^{1/d} n^{1 - 2/d}`,
where `D = ∑ v, (deg Γ v + 1)`. -/
theorem mixedBallSphere_unconditional_peeling_sep {d n : ℕ} (hd : 2 ≤ d) (L : ℕ) (hL : 2 ≤ L)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n) (hmix : IsMixedBallSphereGraph d Γ) :
    HasComponentSeparator Γ μ
      (3 * (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) +
        ((8 * Real.log (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) + 8) / (L : ℝ)) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) +
        6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
      (2 / 3) := by
  classical
  obtain ⟨_, isBall, c, r, hr, hadj⟩ := hmix
  set D : ℝ := ∑ v : Fin n, ((deg Γ v : ℝ) + 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast μ.pos_n
  have hD_ge1 : 1 ≤ D := by
    have hmem : (⟨0, μ.pos_n⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have h1 : (1 : ℝ) ≤ (deg Γ ⟨0, μ.pos_n⟩ : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (deg Γ ⟨0, μ.pos_n⟩)]
    exact h1.trans (Finset.single_le_sum (f := fun v : Fin n => ((deg Γ v : ℝ) + 1))
      (fun v _ => by positivity) hmem)
  have hD_le_nsq : D ≤ (n : ℝ) ^ 2 := by
    have hdeg_le : ∀ v : Fin n, ((deg Γ v : ℝ) + 1) ≤ (n : ℝ) := by
      intro v
      have hsub : Finset.univ.filter (fun u : Fin n => Γ.Adj v u) ⊆ Finset.univ.erase v := by
        intro u hu
        have hadj_vu : Γ.Adj v u := (Finset.mem_filter.mp hu).2
        exact Finset.mem_erase.mpr ⟨hadj_vu.ne.symm, Finset.mem_univ u⟩
      have h1 : deg Γ v ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      have h2 : (Finset.univ.erase v).card + 1 = n := by
        simpa [Fintype.card_fin] using Finset.card_erase_add_one (Finset.mem_univ v)
      exact_mod_cast (by omega : deg Γ v + 1 ≤ n)
    calc
      D ≤ ∑ _v : Fin n, (n : ℝ) := Finset.sum_le_sum (fun v _ => hdeg_le v)
      _ = (n : ℝ) ^ 2 := by simp [sq]
  set s : ℝ := D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
  have hp1 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hp2 : (0 : ℝ) ≤ 1 - 2 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd_pos]
    exact hd_ge2
  have hs_ge1 : 1 ≤ s := by
    have h1 : 1 ≤ D ^ ((1 : ℝ) / (d : ℝ)) := Real.one_le_rpow hD_ge1 hp1
    have h2 : 1 ≤ (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := Real.one_le_rpow hn_ge1 hp2
    nlinarith
  have hs_pos : 0 < s := by linarith
  -- Peel high-degree vertices `H := {v | s ≤ deg Γ v + 1}`.
  let H : Finset (Fin n) := Finset.univ.filter (fun v => s ≤ (deg Γ v : ℝ) + 1)
  have hH_card : (H.card : ℝ) ≤ s := by
    have hsum_H : s * (H.card : ℝ) ≤ D := by
      calc
        s * (H.card : ℝ) = ∑ _v ∈ H, s := by simp [mul_comm]
        _ ≤ ∑ v ∈ H, ((deg Γ v : ℝ) + 1) :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
        _ ≤ D := Finset.sum_le_univ_sum_of_nonneg (fun v => by positivity)
    have hD_le_s2 : D ≤ s ^ 2 := by
      have h1 : D ^ (1 - (2 : ℝ) / (d : ℝ)) ≤ ((n : ℝ) ^ 2) ^ (1 - (2 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow (by linarith) hD_le_nsq hp2
      have h2 : D = D ^ ((2 : ℝ) / (d : ℝ)) * D ^ (1 - (2 : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_add (by linarith),
          show (2 : ℝ) / (d : ℝ) + (1 - (2 : ℝ) / (d : ℝ)) = 1 by ring, Real.rpow_one]
      have h3 : s ^ 2 = D ^ ((2 : ℝ) / (d : ℝ)) * ((n : ℝ) ^ 2) ^ (1 - (2 : ℝ) / (d : ℝ)) := by
        dsimp only [s]
        rw [mul_pow, ← Real.rpow_natCast (D ^ _) 2, ← Real.rpow_natCast ((n : ℝ) ^ _) 2,
          ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by linarith)]
        congr 1
        · congr 1; norm_num; ring
        · congr 1; norm_num; ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)
    nlinarith
  have hlow_Hc : ∀ v ∈ Hᶜ, ((deg Γ v : ℝ) + 1) < s := by
    intro v hv
    have hv' : v ∉ H := Finset.mem_compl.mp hv
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv'
    exact hv'
  obtain ⟨Z, _, hZ_card, hZ_comp⟩ :=
    mixedBallSphere_peeling_core hd hL Γ μ hr hadj hs_ge1 (Hᶜ).card Hᶜ (le_refl _) hlow_Hc
  have hHc_compl : (Hᶜ)ᶜ ∪ Z = H ∪ Z := by simp
  refine ⟨H ∪ Z, ?_, fun comp => ?_⟩
  · have hcard_u : ((H ∪ Z).card : ℝ) ≤ (H.card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast Finset.card_union_le H Z
    have hsum_Hc : ∑ v ∈ Hᶜ, ((deg Γ v : ℝ) + 1) ≤ D :=
      Finset.sum_le_univ_sum_of_nonneg (fun v => by positivity)
    have hcoeff_nn : 0 ≤ (8 * Real.log D + 8) / (L : ℝ) := by
      have hlog_nn : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
      positivity
    have hpeel_le : ((8 * Real.log D + 8) / (L : ℝ)) * ∑ v ∈ Hᶜ, ((deg Γ v : ℝ) + 1) ≤
        ((8 * Real.log D + 8) / (L : ℝ)) * D :=
      mul_le_mul_of_nonneg_left hsum_Hc hcoeff_nn
    have h3s : 3 * D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) = 3 * s := by
      dsimp only [s]; ring
    rw [h3s]
    linarith
  · have hcast : ∀ (S₁ S₂ : Finset (Fin n)), S₁ = S₂ →
        (∀ c, μ.measure (compVerts Γ S₁ c) ≤ 2 / 3) →
        ∀ c, μ.measure (compVerts Γ S₂ c) ≤ 2 / 3 := by
      rintro S₁ _ rfl h; exact h
    exact hcast _ _ hHc_compl hZ_comp comp

/-! ## Section 4: Closed-Form Unconditional Separators for Mixed & Hollow Sphere Graphs -/

/-- **Unconditional `2/3`-component separator for arbitrary mixed ball–sphere graphs** in ALL
dimensions `d ≥ 2` (NO nesting bound, NO ply bound, ZERO hidden `d`-dependent constants):
`|Z| ≤ 12296 * (d^{d/(2(d+1))} D^{2/(d+1)} n^{(d-2)/(d+1)} (ln D + 1)^{1/(d+1)}`
`+ √d D^{1/d} n^{1-2/d})`
where `D = ∑ v, (deg Γ v + 1)`. -/
theorem mixedBallSphere_unconditional_hasComponentSeparator {d n : ℕ} (hd : 2 ≤ d)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    (hmix : IsMixedBallSphereGraph d Γ) :
    HasComponentSeparator Γ μ
      (12296 *
        ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
          (n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
          (Real.log (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
        Real.sqrt (d : ℝ) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))))
      (2 / 3) := by
  set D : ℝ := ∑ v : Fin n, ((deg Γ v : ℝ) + 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast μ.pos_n
  have hD_ge1 : 1 ≤ D := by
    have hmem : (⟨0, μ.pos_n⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have h1 : (1 : ℝ) ≤ (deg Γ ⟨0, μ.pos_n⟩ : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (deg Γ ⟨0, μ.pos_n⟩)]
    exact h1.trans (Finset.single_le_sum (f := fun v : Fin n => ((deg Γ v : ℝ) + 1))
      (fun v _ => by positivity) hmem)
  have hD_pos : 0 < D := by linarith
  have hlog1_pos : 0 < Real.log D + 1 := by linarith [Real.log_nonneg hD_ge1]
  set s : ℝ := D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
  have hs_pos : 0 < s :=
    mul_pos (Real.rpow_pos_of_pos hD_pos _) (Real.rpow_pos_of_pos hn_pos _)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  set A : ℝ := (Real.log D + 1) * D
  set B : ℝ := Real.sqrt (d : ℝ) * s
  have hA_pos : 0 < A := mul_pos hlog1_pos hD_pos
  have hB_pos : 0 < B := mul_pos hsqrt_pos hs_pos
  set L_real : ℝ := (A / B) ^ ((d : ℝ) / ((d : ℝ) + 1))
  have hLr_pos : 0 < L_real := Real.rpow_pos_of_pos (div_pos hA_pos hB_pos) _
  -- Compute the balanced value `B_bal = A / L_real = B * L_real^(1/d)`.
  set B_bal : ℝ :=
    (d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
      D ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
      (n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
      (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1))
  have hB_bal_eq : A ^ ((1 : ℝ) / ((d : ℝ) + 1)) * B ^ ((d : ℝ) / ((d : ℝ) + 1)) = B_bal := by
    have hA_pow : A ^ ((1 : ℝ) / ((d : ℝ) + 1)) =
        (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) * D ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
      Real.mul_rpow (le_of_lt hlog1_pos) (le_of_lt hD_pos)
    have hB_pow : B ^ ((d : ℝ) / ((d : ℝ) + 1)) =
        (d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
          D ^ ((1 : ℝ) / ((d : ℝ) + 1)) *
          (n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) := by
      dsimp only [B, s]
      rw [Real.mul_rpow (le_of_lt hsqrt_pos) (le_of_lt hs_pos),
        Real.mul_rpow (Real.rpow_nonneg (le_of_lt hD_pos) _)
          (Real.rpow_nonneg (le_of_lt hn_pos) _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hd_pos),
        ← Real.rpow_mul (le_of_lt hD_pos), ← Real.rpow_mul (le_of_lt hn_pos)]
      have e1 : (1 / 2 : ℝ) * ((d : ℝ) / ((d : ℝ) + 1)) = (d : ℝ) / (2 * ((d : ℝ) + 1)) := by
        field_simp [ne_of_gt hd1_pos]
      have e2 : (1 / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) = 1 / ((d : ℝ) + 1) := by
        field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
      have e3 : (1 - 2 / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) =
          ((d : ℝ) - 2) / ((d : ℝ) + 1) := by
        field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
      rw [e1, e2, e3, mul_assoc]
    rw [hA_pow, hB_pow]
    have hD_comb : D ^ ((1 : ℝ) / ((d : ℝ) + 1)) * D ^ ((1 : ℝ) / ((d : ℝ) + 1)) =
        D ^ ((2 : ℝ) / ((d : ℝ) + 1)) := by
      rw [← Real.rpow_add hD_pos]
      congr 1; ring
    dsimp only [B_bal]
    calc
      (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) * D ^ ((1 : ℝ) / ((d : ℝ) + 1)) *
          ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) * D ^ ((1 : ℝ) / ((d : ℝ) + 1)) *
            (n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)))
          = (d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
              (D ^ ((1 : ℝ) / ((d : ℝ) + 1)) * D ^ ((1 : ℝ) / ((d : ℝ) + 1))) *
              (n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
              (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by ring
      _ = _ := by rw [hD_comb]
  have hA_div_Lr : A / L_real = B_bal := by
    rw [← hB_bal_eq]
    dsimp only [L_real]
    rw [Real.div_rpow (le_of_lt hA_pos) (le_of_lt hB_pos), div_div_eq_mul_div,
      mul_div_right_comm]
    have hA_sub : A / A ^ ((d : ℝ) / ((d : ℝ) + 1)) = A ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
      calc
        A / A ^ ((d : ℝ) / ((d : ℝ) + 1))
            = A ^ (1 : ℝ) / A ^ ((d : ℝ) / ((d : ℝ) + 1)) := by rw [Real.rpow_one]
        _ = A ^ (1 - (d : ℝ) / ((d : ℝ) + 1)) := (Real.rpow_sub hA_pos _ _).symm
        _ = A ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
            congr 1; field_simp [ne_of_gt hd1_pos]; ring
    rw [hA_sub]
  have hB_mul_Lr : B * L_real ^ ((1 : ℝ) / (d : ℝ)) = B_bal := by
    rw [← hB_bal_eq]
    dsimp only [L_real]
    rw [← Real.rpow_mul (le_of_lt (div_pos hA_pos hB_pos)),
      show (d : ℝ) / ((d : ℝ) + 1) * (1 / (d : ℝ)) = 1 / ((d : ℝ) + 1) by
        field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos],
      Real.div_rpow (le_of_lt hA_pos) (le_of_lt hB_pos),
      mul_div_left_comm]
    have hB_sub : B / B ^ ((1 : ℝ) / ((d : ℝ) + 1)) = B ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
      calc
        B / B ^ ((1 : ℝ) / ((d : ℝ) + 1))
            = B ^ (1 : ℝ) / B ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by rw [Real.rpow_one]
        _ = B ^ (1 - (1 : ℝ) / ((d : ℝ) + 1)) := (Real.rpow_sub hB_pos _ _).symm
        _ = B ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
            congr 1; field_simp [ne_of_gt hd1_pos]; ring
    rw [hB_sub, mul_comm]
  let L : ℕ := max 2 (Nat.ceil L_real)
  have hL2 : 2 ≤ L := le_max_left 2 _
  have hLr_le_L : L_real ≤ (L : ℝ) :=
    (Nat.le_ceil L_real).trans (by exact_mod_cast le_max_right 2 (Nat.ceil L_real))
  have h2_rpow : (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 := by
    calc
      (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          ((div_le_one hd_pos).mpr (by linarith))
      _ = 2 := Real.rpow_one 2
  have hterm_peel : ((8 * Real.log D + 8) / (L : ℝ)) * D ≤ 8 * B_bal := by
    have heq : ((8 * Real.log D + 8) / (L : ℝ)) * D = 8 * (A / (L : ℝ)) := by
      dsimp only [A]; ring
    rw [heq, ← hA_div_Lr]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (le_of_lt hA_pos) hLr_pos hLr_le_L) (by norm_num)
  have hterm_gauss :
      6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * s ≤
        12288 * B_bal + 12288 * B := by
    have hB_bal_nn : 0 ≤ B_bal := by rw [← hA_div_Lr]; positivity
    have hrew : 6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * s =
        6144 * (B * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by dsimp only [B]; ring
    rw [hrew]
    by_cases hceil : Nat.ceil L_real ≤ 2
    · have hL_eq : L = 2 := max_eq_left hceil
      rw [hL_eq, Nat.cast_ofNat]
      have h1 : B * (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 * B := by
        have := mul_le_mul_of_nonneg_left h2_rpow (le_of_lt hB_pos)
        linarith
      linarith
    · push Not at hceil
      have hL_eq : L = Nat.ceil L_real := max_eq_right (le_of_lt hceil)
      have hLr_gt1 : 1 < L_real := by
        by_contra hle; push Not at hle
        have : Nat.ceil L_real ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
        omega
      have hL_le : (L : ℝ) ≤ 2 * L_real := by
        rw [hL_eq]
        have hlt : (Nat.ceil L_real : ℝ) < L_real + 1 := Nat.ceil_lt_add_one (le_of_lt hLr_pos)
        linarith
      have hL_rpow : (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 * L_real ^ ((1 : ℝ) / (d : ℝ)) := by
        calc
          (L : ℝ) ^ ((1 : ℝ) / (d : ℝ))
              ≤ (2 * L_real) ^ ((1 : ℝ) / (d : ℝ)) :=
                Real.rpow_le_rpow (Nat.cast_nonneg L) hL_le (by positivity)
          _ = (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * L_real ^ ((1 : ℝ) / (d : ℝ)) :=
                Real.mul_rpow (by norm_num) (le_of_lt hLr_pos)
          _ ≤ 2 * L_real ^ ((1 : ℝ) / (d : ℝ)) :=
                mul_le_mul_of_nonneg_right h2_rpow (Real.rpow_nonneg (le_of_lt hLr_pos) _)
      have h1 : B * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 * B_bal := by
        calc
          B * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ))
              ≤ B * (2 * L_real ^ ((1 : ℝ) / (d : ℝ))) :=
                mul_le_mul_of_nonneg_left hL_rpow (le_of_lt hB_pos)
          _ = 2 * (B * L_real ^ ((1 : ℝ) / (d : ℝ))) := by ring
          _ = 2 * B_bal := by rw [hB_mul_Lr]
      linarith
  obtain ⟨Z, hZ_card, hZ_comp⟩ := mixedBallSphere_unconditional_peeling_sep hd L hL2 Γ μ hmix
  refine ⟨Z, ?_, hZ_comp⟩
  have h3s_le : 3 * D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) ≤ 3 * B := by
    have heq : 3 * D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) = 3 * s := by
      dsimp only [s]; ring
    rw [heq]
    dsimp only [B]
    nlinarith
  have hgauss_rew :
      6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) =
        6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * s := by
    dsimp only [s]; ring
  have hgoal_rew :
      12296 * (B_bal + Real.sqrt (d : ℝ) * D ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))) =
        12296 * (B_bal + B) := by
    dsimp only [B, s]; ring
  change (Z.card : ℝ) ≤ 12296 * (B_bal + Real.sqrt (d : ℝ) * D ^ ((1 : ℝ) / (d : ℝ)) *
    (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
  rw [hgoal_rew]
  change (Z.card : ℝ) ≤ 3 * D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) +
      ((8 * Real.log D + 8) / (L : ℝ)) * D +
      6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
        D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) at hZ_card
  rw [hgauss_rew] at hZ_card
  linarith

/-- **Unconditional `2/3`-component separator for arbitrary hollow sphere graphs** in ALL
dimensions `d ≥ 2` (NO nesting bound, NO ply bound, ZERO hidden `d`-dependent constants). -/
theorem sphereGraph_unconditional_hasComponentSeparator {d n : ℕ} (hd : 2 ≤ d)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    (hsph : IsSphereGraph d Γ) :
    HasComponentSeparator Γ μ
      (12296 *
        ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
          (n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
          (Real.log (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
        Real.sqrt (d : ℝ) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ)) *
          (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))))
      (2 / 3) :=
  mixedBallSphere_unconditional_hasComponentSeparator hd Γ μ hsph.isMixedBallSphereGraph

/-! ## Section 5: Word-RAM `TDirectedSpectralCut` Separator Guarantees (All `d ≥ 2`) -/

section WordRAMSeparators

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-- Monotonicity of `HasComponentSeparator` in the separator size bound. -/
private theorem hasComponentSeparator_mono {k : ℕ} {Γ : SimpleGraph (Fin k)} {μ : ProbMeasure k}
    {s₁ s₂ θ : ℝ} (hle : s₁ ≤ s₂) (hsep : HasComponentSeparator Γ μ s₁ θ) :
    HasComponentSeparator Γ μ s₂ θ := by
  obtain ⟨Z, hZcard, hZcomp⟩ := hsep
  exact ⟨Z, hZcard.trans hle, hZcomp⟩

/-- Induced-subgraph degree-sum and vertex-count bounds from a global edge bound
`∑ v, deg Γ v ≤ 2 * m_undir`. -/
private theorem comap_degSum_and_card_le {n k : ℕ} (Γ : SimpleGraph (Fin n))
    (ι : Fin k ↪ Fin n) {m_undir : ℝ}
    (hedge : (∑ v : Fin n, (deg Γ v : ℝ)) ≤ 2 * m_undir) :
    (∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1)) ≤ 2 * m_undir + (n : ℝ) ∧
      (k : ℝ) ≤ (n : ℝ) := by
  classical
  have h1 : (∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1)) ≤
      ∑ v ∈ Finset.univ.map ι, ((deg Γ v : ℝ) + 1) :=
    sum_deg_comap_le Γ (Finset.univ.map ι) ι (fun v => by simp [eq_comm])
  have h2 : ∑ v ∈ Finset.univ.map ι, ((deg Γ v : ℝ) + 1) ≤
      ∑ v : Fin n, ((deg Γ v : ℝ) + 1) :=
    Finset.sum_le_univ_sum_of_nonneg (fun v => by positivity)
  have h3 : ∑ v : Fin n, ((deg Γ v : ℝ) + 1) = (∑ v : Fin n, (deg Γ v : ℝ)) + (n : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hcard : k ≤ n := by
    have h4 : (Finset.univ.map ι).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.map ι)
    simpa [Finset.card_map, Fintype.card_fin] using h4
  exact ⟨by linarith, by exact_mod_cast hcard⟩

/-- Master bridge from hereditary `2/3`-component separators of size `s` to `DirectedCutInput`
acceptance bounds (balance, directed vertex expansion, and out-boundary cardinality). -/
private theorem accepts_of_hereditary_componentSeparator
    (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {s : ℝ} (hs : 0 ≤ s)
    (hsep : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      HasComponentSeparator (Γ.comap ι) μ s (2 / 3)) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        10 * cutExpansionConst *
          Real.sqrt (s * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        10 * cutExpansionConst *
          Real.sqrt (s * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by
    rw [hπ v]
    have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
    exact one_div_le_one_div_of_le (by norm_num) h2
  set lam : ℝ := 24 * s / (x.1.n : ℝ)
  have hlam_nn : 0 ≤ lam := by positivity
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) → lambda2Star (Γ.comap ι) μ ≤ lam := by
    intro k ι μ hμ
    have hM : ∀ i : Fin k, μ i ≤ 2 / (x.1.n : ℝ) := fun i => by
      have h1 := hμ i
      rw [hπ (ι i), mul_one_div] at h1
      exact h1
    have h1 := lambda2Star_le_of_componentSeparator (Γ.comap ι) μ hs (hsep k ι μ) hM
    dsimp only [lam]
    linarith [show 12 * s * (2 / (x.1.n : ℝ)) = 24 * s / (x.1.n : ℝ) by ring]
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ hlam_nn hhered
  set B : ℝ := 2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hnn : 0 ≤ 2 * m_undir / (x.1.n : ℝ) := by positivity
    linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + 2 * m_undir / (x.1.n : ℝ))]
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤ B := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    have hedge' : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
        2 * (m_undir / (x.1.n : ℝ)) * (x.1.n : ℝ) := by
      have heq : 2 * (m_undir / (x.1.n : ℝ)) * (x.1.n : ℝ) = 2 * m_undir := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have h1 := ballEntropyProfile_uniform_le_two_add_log hn2 hπ Γ (by positivity) hedge'
    have harg : 1 + 2 * (m_undir / (x.1.n : ℝ)) = 1 + 2 * m_undir / (x.1.n : ℝ) := by ring
    rwa [harg] at h1
  have hsqrt_le :
      2 * Real.sqrt (lam * ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        10 * Real.sqrt (s * B / (x.1.n : ℝ)) := by
    have hprod : lam * ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
        25 * (s * B / (x.1.n : ℝ)) := by
      have h1 : lam * ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤ lam * B :=
        mul_le_mul_of_nonneg_left hXi_le hlam_nn
      have h2 : lam * B = 24 * (s * B / (x.1.n : ℝ)) := by dsimp only [lam]; ring
      have h3 : 0 ≤ s * B / (x.1.n : ℝ) := by positivity
      linarith
    have hsq : Real.sqrt (25 * (s * B / (x.1.n : ℝ))) = 5 * Real.sqrt (s * B / (x.1.n : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
    have hle := Real.sqrt_le_sqrt hprod
    rw [hsq] at hle
    linarith
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  have hexp' : directedVertexExpansion G π S ≤
      10 * cutExpansionConst * Real.sqrt (s * B / (x.1.n : ℝ)) + cutExpansionConst * x.1.δ := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hc_nn
    linarith [hexp, show 2 * cutExpansionConst *
      Real.sqrt (lam * ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) =
      cutExpansionConst * (2 * Real.sqrt (lam *
        ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))) by ring,
      show cutExpansionConst * (10 * Real.sqrt (s * B / (x.1.n : ℝ))) =
      10 * cutExpansionConst * Real.sqrt (s * B / (x.1.n : ℝ)) by ring]
  have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) := by
    have hpos : (0 : ℝ) < 3 / (5 * cutBalanceConst) := by norm_num [cutBalanceConst]
    exact lt_of_lt_of_le hpos hbal
  have hout := min_outBoundary_card_le_of_directedVertexExpansion hπ S hexp' hbal_pos
  have hn_sqrt : (x.1.n : ℝ) * Real.sqrt (s * B / (x.1.n : ℝ)) =
      Real.sqrt (s * B * (x.1.n : ℝ)) := by
    calc
      (x.1.n : ℝ) * Real.sqrt (s * B / (x.1.n : ℝ))
          = Real.sqrt ((x.1.n : ℝ) ^ 2) * Real.sqrt (s * B / (x.1.n : ℝ)) := by
            rw [Real.sqrt_sq (le_of_lt hn_pos)]
      _ = Real.sqrt ((x.1.n : ℝ) ^ 2 * (s * B / (x.1.n : ℝ))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (s * B * (x.1.n : ℝ)) := by
            congr 1; field_simp [ne_of_gt hn_pos]
  have hout' : min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
      10 * cutExpansionConst * Real.sqrt (s * B * (x.1.n : ℝ)) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
    have hrew : (x.1.n : ℝ) * (10 * cutExpansionConst * Real.sqrt (s * B / (x.1.n : ℝ)) +
        cutExpansionConst * x.1.δ) =
        10 * cutExpansionConst * ((x.1.n : ℝ) * Real.sqrt (s * B / (x.1.n : ℝ))) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by ring
    rw [hrew, hn_sqrt] at hout
    exact hout
  exact ⟨hbal, hexp', hout'⟩

/-- Monotonicity of the unconditional mixed ball–sphere separator bound in `(D, n)`. -/
private theorem uncond_sep_bound_mono {d : ℕ} (hd : 2 ≤ d)
    {D₁ D₂ n₁ n₂ : ℝ} (hD₁ : 1 ≤ D₁) (hD_le : D₁ ≤ D₂)
    (hn₁ : 0 ≤ n₁) (hn_le : n₁ ≤ n₂) :
    12296 *
        ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
          D₁ ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
          n₁ ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
          (Real.log D₁ + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
        Real.sqrt (d : ℝ) *
          D₁ ^ ((1 : ℝ) / (d : ℝ)) *
          n₁ ^ (1 - (2 : ℝ) / (d : ℝ))) ≤
      12296 *
        ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
          D₂ ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
          n₂ ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
          (Real.log D₂ + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
        Real.sqrt (d : ℝ) *
          D₂ ^ ((1 : ℝ) / (d : ℝ)) *
          n₂ ^ (1 - (2 : ℝ) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hD₁_pos : 0 < D₁ := by linarith
  have hD₂_nn : 0 ≤ D₂ := by linarith
  have hn₂_nn : 0 ≤ n₂ := hn₁.trans hn_le
  have hlog₁_nn : 0 ≤ Real.log D₁ + 1 := by linarith [Real.log_nonneg hD₁]
  have hlog_le : Real.log D₁ + 1 ≤ Real.log D₂ + 1 := by
    linarith [Real.log_le_log hD₁_pos hD_le]
  have hp_d1 : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := by positivity
  have hp_2d1 : (0 : ℝ) ≤ 2 / ((d : ℝ) + 1) := by positivity
  have hp_dm2 : (0 : ℝ) ≤ ((d : ℝ) - 2) / ((d : ℝ) + 1) :=
    div_nonneg (by linarith) (le_of_lt hd1_pos)
  have hp_1d : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hp_1m2d : (0 : ℝ) ≤ 1 - 2 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd_pos]; exact hd_ge2
  have h1 : D₁ ^ ((2 : ℝ) / ((d : ℝ) + 1)) ≤ D₂ ^ ((2 : ℝ) / ((d : ℝ) + 1)) :=
    Real.rpow_le_rpow (by linarith) hD_le hp_2d1
  have h2 : n₁ ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) ≤ n₂ ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) :=
    Real.rpow_le_rpow hn₁ hn_le hp_dm2
  have h3 : (Real.log D₁ + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) ≤
      (Real.log D₂ + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
    Real.rpow_le_rpow hlog₁_nn hlog_le hp_d1
  have h4 : D₁ ^ ((1 : ℝ) / (d : ℝ)) ≤ D₂ ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (by linarith) hD_le hp_1d
  have h5 : n₁ ^ (1 - (2 : ℝ) / (d : ℝ)) ≤ n₂ ^ (1 - (2 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow hn₁ hn_le hp_1m2d
  have ht1 :
      (d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) * D₁ ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
          n₁ ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
          (Real.log D₁ + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) ≤
        (d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) * D₂ ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
          n₂ ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
          (Real.log D₂ + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
    have hd_pow_nn : 0 ≤ (d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) :=
      Real.rpow_nonneg (le_of_lt hd_pos) _
    have ha := mul_le_mul_of_nonneg_left h1 hd_pow_nn
    have hb := mul_le_mul ha h2 (Real.rpow_nonneg hn₁ _)
      (mul_nonneg hd_pow_nn (Real.rpow_nonneg hD₂_nn _))
    exact mul_le_mul hb h3 (Real.rpow_nonneg hlog₁_nn _)
      (mul_nonneg (mul_nonneg hd_pow_nn (Real.rpow_nonneg hD₂_nn _))
        (Real.rpow_nonneg hn₂_nn _))
  have ht2 :
      Real.sqrt (d : ℝ) * D₁ ^ ((1 : ℝ) / (d : ℝ)) * n₁ ^ (1 - (2 : ℝ) / (d : ℝ)) ≤
        Real.sqrt (d : ℝ) * D₂ ^ ((1 : ℝ) / (d : ℝ)) * n₂ ^ (1 - (2 : ℝ) / (d : ℝ)) := by
    have ha := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (d : ℝ))
    exact mul_le_mul ha h5 (Real.rpow_nonneg hn₁ _)
      (mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (Real.rpow_nonneg hD₂_nn _))
  linarith

/-- Monotonicity of `c * D^{1/d} * n^{1 - 2/d}` in `(D, n)` for `2 ≤ d` and `0 ≤ c`. -/
private theorem ball_sep_bound_mono {d : ℕ} (hd : 2 ≤ d) {c D₁ D₂ n₁ n₂ : ℝ}
    (hc : 0 ≤ c) (hD₁ : 0 ≤ D₁) (hD_le : D₁ ≤ D₂) (hn₁ : 0 ≤ n₁) (hn_le : n₁ ≤ n₂) :
    c * D₁ ^ ((1 : ℝ) / (d : ℝ)) * n₁ ^ (1 - (2 : ℝ) / (d : ℝ)) ≤
      c * D₂ ^ ((1 : ℝ) / (d : ℝ)) * n₂ ^ (1 - (2 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : D₁ ^ ((1 : ℝ) / (d : ℝ)) ≤ D₂ ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow hD₁ hD_le (by positivity)
  have h2 : n₁ ^ (1 - (2 : ℝ) / (d : ℝ)) ≤ n₂ ^ (1 - (2 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow hn₁ hn_le (by rw [sub_nonneg, div_le_one hd_pos]; exact hd_ge2)
  have ha := mul_le_mul_of_nonneg_left h1 hc
  exact mul_le_mul ha h2 (Real.rpow_nonneg hn₁ _)
    (mul_nonneg hc (Real.rpow_nonneg (hD₁.trans hD_le) _))

/-! ### 1. Unconditional Mixed Ball–Sphere Graphs (All `d ≥ 2`, No Nesting/Ply Bound) -/

/-- Acceptance-to-separator guarantee for **arbitrary mixed ball–sphere graphs** in `ℝ^d`
(`2 ≤ d`, NO nesting bound, NO ply bound, ZERO hidden `d`-dependent constants). -/
theorem accepts_mixedBallSphere_unconditional_separator
    (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d : ℕ} (hd : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hmix : IsMixedBallSphereGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let D := 2 * m_undir + (x.1.n : ℝ)
    let s_uncond := 12296 *
      ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
        D ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
        (x.1.n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
        (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
      Real.sqrt (d : ℝ) *
        D ^ ((1 : ℝ) / (d : ℝ)) *
        (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        10 * cutExpansionConst *
          Real.sqrt (s_uncond * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        10 * cutExpansionConst *
          Real.sqrt (s_uncond * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set D : ℝ := 2 * m_undir + (x.1.n : ℝ)
  set s_uncond : ℝ := 12296 *
    ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
      D ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
      (x.1.n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
      (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
    Real.sqrt (d : ℝ) *
      D ^ ((1 : ℝ) / (d : ℝ)) *
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
  have hD_ge1 : 1 ≤ D := by
    have hn2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast x.2.n_ge_two
    dsimp only [D]; linarith
  have hs_nn : 0 ≤ s_uncond := by
    dsimp only [s_uncond]
    have hlog_nn : 0 ≤ Real.log D + 1 := by linarith [Real.log_nonneg hD_ge1]
    have hD_nn : 0 ≤ D := by linarith
    positivity
  refine accepts_of_hereditary_componentSeparator x y hacc hbi hm_nn hedge hπ hc hk hκ hs_nn
    (fun k ι μ => ?_)
  have hsep_k := mixedBallSphere_unconditional_hasComponentSeparator hd (Γ.comap ι) μ
    (hmix.comap ι)
  obtain ⟨hDk_le, hk_le⟩ := comap_degSum_and_card_le Γ ι hedge
  have hDk_ge1 : 1 ≤ ∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1) := by
    have hmem : (⟨0, μ.pos_n⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    have h1 : (1 : ℝ) ≤ (deg (Γ.comap ι) ⟨0, μ.pos_n⟩ : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (deg (Γ.comap ι) ⟨0, μ.pos_n⟩)]
    exact h1.trans (Finset.single_le_sum (f := fun i : Fin k => ((deg (Γ.comap ι) i : ℝ) + 1))
      (fun i _ => by positivity) hmem)
  exact hasComponentSeparator_mono
    (uncond_sep_bound_mono hd hDk_ge1 hDk_le (Nat.cast_nonneg k) hk_le) hsep_k

/-- Near-linear word-RAM balanced vertex separator guarantee for `tDirectedSpectralCut` on
**arbitrary mixed ball–sphere graphs** in `ℝ^d` (`2 ≤ d`, NO nesting bound, NO ply bound,
ZERO hidden `d`-dependent constants). -/
theorem tDirectedSpectralCut_mixedBallSphere_unconditional_separator (a : ℕ)
    (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          let D := 2 * m_undir + (x.1.n : ℝ)
          let s_uncond := 12296 *
            ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
              D ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
              (x.1.n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
              (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
            Real.sqrt (d : ℝ) *
              D ^ ((1 : ℝ) / (d : ℝ)) *
              (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              10 * cutExpansionConst *
                Real.sqrt (s_uncond *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              10 * cutExpansionConst *
                Real.sqrt (s_uncond *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  h.mono fun x y hacc =>
    ⟨hacc, fun {_} hd {_} hbi hmix {_} hm_nn hedge hπ hc hk hκ =>
      accepts_mixedBallSphere_unconditional_separator x y hacc hd hbi hmix
        hm_nn hedge hπ hc hk hκ⟩

/-! ### 2. Unconditional Hollow Sphere Graphs (All `d ≥ 2`, No Nesting/Ply Bound) -/

/-- Acceptance-to-separator guarantee for **arbitrary hollow sphere graphs** in `ℝ^d`
(`2 ≤ d`, NO nesting bound, NO ply bound, ZERO hidden `d`-dependent constants). -/
theorem accepts_sphereGraph_unconditional_separator
    (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d : ℕ} (hd : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hsph : IsSphereGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let D := 2 * m_undir + (x.1.n : ℝ)
    let s_uncond := 12296 *
      ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
        D ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
        (x.1.n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
        (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
      Real.sqrt (d : ℝ) *
        D ^ ((1 : ℝ) / (d : ℝ)) *
        (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        10 * cutExpansionConst *
          Real.sqrt (s_uncond * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        10 * cutExpansionConst *
          Real.sqrt (s_uncond * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ :=
  accepts_mixedBallSphere_unconditional_separator x y hacc hd hbi
    hsph.isMixedBallSphereGraph hm_nn hedge hπ hc hk hκ

/-- Near-linear word-RAM balanced vertex separator guarantee for `tDirectedSpectralCut` on
**arbitrary hollow sphere graphs** in `ℝ^d` (`2 ≤ d`, NO nesting bound, NO ply bound,
ZERO hidden `d`-dependent constants). -/
theorem tDirectedSpectralCut_sphereGraph_unconditional_separator (a : ℕ)
    (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        IsSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          let D := 2 * m_undir + (x.1.n : ℝ)
          let s_uncond := 12296 *
            ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
              D ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
              (x.1.n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
              (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
            Real.sqrt (d : ℝ) *
              D ^ ((1 : ℝ) / (d : ℝ)) *
              (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              10 * cutExpansionConst *
                Real.sqrt (s_uncond *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              10 * cutExpansionConst *
                Real.sqrt (s_uncond *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  h.mono fun x y hacc =>
    ⟨hacc, fun {_} hd {_} hbi hsph {_} hm_nn hedge hπ hc hk hκ =>
      accepts_sphereGraph_unconditional_separator x y hacc hd hbi hsph
        hm_nn hedge hπ hc hk hκ⟩

/-! ### 3. Arbitrary Euclidean Ball Graphs (All `d ≥ 2`, No Ply Bound) -/

/-- Acceptance-to-separator guarantee for **arbitrary Euclidean ball intersection graphs**
in ALL dimensions `2 ≤ d` (covering `d = 2, 3` as well as `d ≥ 4`, NO ply bound, ZERO hidden
`d`-dependent constants). -/
theorem accepts_ballGraph_allDim_separator
    (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d : ℕ} (hd : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hball : IsBallGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let s_ball := 6144 * Real.sqrt (d : ℝ) *
      (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        10 * cutExpansionConst *
          Real.sqrt (s_ball * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        10 * cutExpansionConst *
          Real.sqrt (s_ball * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set s_ball : ℝ := 6144 * Real.sqrt (d : ℝ) *
    (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
    (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
  have hs_nn : 0 ≤ s_ball := by dsimp only [s_ball]; positivity
  refine accepts_of_hereditary_componentSeparator x y hacc hbi hm_nn hedge hπ hc hk hκ hs_nn
    (fun k ι μ => ?_)
  have hsep_k := ballGraph_hasComponentSeparator_optimal hd (Γ.comap ι) μ (hball.comap ι).2
  obtain ⟨hDk_le, hk_le⟩ := comap_degSum_and_card_le Γ ι hedge
  have hDk_nn : 0 ≤ ∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  exact hasComponentSeparator_mono
    (ball_sep_bound_mono hd (by positivity) hDk_nn hDk_le (Nat.cast_nonneg k) hk_le) hsep_k

/-- Near-linear word-RAM balanced vertex separator guarantee for `tDirectedSpectralCut` on
**arbitrary Euclidean ball graphs** in ALL dimensions `2 ≤ d` (NO ply bound, ZERO hidden
`d`-dependent constants). -/
theorem tDirectedSpectralCut_ballGraph_allDim_separator (a : ℕ)
    (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        IsBallGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          let s_ball := 6144 * Real.sqrt (d : ℝ) *
            (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              10 * cutExpansionConst *
                Real.sqrt (s_ball *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              10 * cutExpansionConst *
                Real.sqrt (s_ball *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  h.mono fun x y hacc =>
    ⟨hacc, fun {_} hd {_} hbi hball {_} hm_nn hedge hπ hc hk hκ =>
      accepts_ballGraph_allDim_separator x y hacc hd hbi hball
        hm_nn hedge hπ hc hk hκ⟩

/-! ### 4. `L`-Nested Mixed Ball–Sphere Graphs (All `d ≥ 2`, No Ply Bound) -/

/-- Acceptance-to-separator guarantee for **`L`-nested mixed ball–sphere graphs** in ALL
dimensions `2 ≤ d` (`1 ≤ L`, NO ply bound, ZERO hidden `d`-dependent constants). -/
theorem accepts_mixedBallSphere_nested_allDim_separator
    (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
    {r : Fin x.1.n → ℝ} (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔ u ≠ v ∧
      (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let s_nest := 6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
      (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        10 * cutExpansionConst *
          Real.sqrt (s_nest * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        10 * cutExpansionConst *
          Real.sqrt (s_nest * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set s_nest : ℝ := 6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
    (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
    (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
  have hs_nn : 0 ≤ s_nest := by dsimp only [s_nest]; positivity
  refine accepts_of_hereditary_componentSeparator x y hacc hbi hm_nn hedge hπ hc hk hκ hs_nn
    (fun k ι μ => ?_)
  have hadj_k : ∀ i j : Fin k, (Γ.comap ι).Adj i j ↔ i ≠ j ∧
      (mixedObj (isBall (ι i)) (c (ι i)) (r (ι i)) ∩
        mixedObj (isBall (ι j)) (c (ι j)) (r (ι j))).Nonempty := by
    intro i j
    change Γ.Adj (ι i) (ι j) ↔ _
    rw [hadj (ι i) (ι j), ι.injective.ne_iff]
  have hsep_k := mixedBallSphere_nested_hasComponentSeparator_optimal hd hL (Γ.comap ι) μ
    (fun i => hr (ι i)) hadj_k (hh.comap ι)
  obtain ⟨hDk_le, hk_le⟩ := comap_degSum_and_card_le Γ ι hedge
  have hDk_nn : 0 ≤ ∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  exact hasComponentSeparator_mono
    (ball_sep_bound_mono hd (by positivity) hDk_nn hDk_le (Nat.cast_nonneg k) hk_le) hsep_k

/-- Near-linear word-RAM balanced vertex separator guarantee for `tDirectedSpectralCut` on
**`L`-nested mixed ball–sphere graphs** in ALL dimensions `2 ≤ d` (`1 ≤ L`, NO ply bound,
ZERO hidden `d`-dependent constants). -/
theorem tDirectedSpectralCut_mixedBallSphere_nested_allDim_separator (a : ℕ)
    (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d L : ℕ}, 2 ≤ d → 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          ∀ {m_undir : ℝ}, 0 ≤ m_undir →
            (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
            (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
            x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
            x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
            let G := x.1.toDigraph
            let π := x.1.toMeasure x.2
            let S : Finset (Fin x.1.n) := Output.cutSet y
            let s_nest := 6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
              (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
              (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
            3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
              directedVertexExpansion G π S ≤
                10 * cutExpansionConst *
                  Real.sqrt (s_nest *
                    (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
                  cutExpansionConst * x.1.δ ∧
              min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
                10 * cutExpansionConst *
                  Real.sqrt (s_nest *
                    (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
                  cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  h.mono fun x y hacc =>
    ⟨hacc, fun {_ _} hd hL {_} hbi {_ _ _} hr hadj hh {_} hm_nn hedge hπ hc hk hκ =>
      accepts_mixedBallSphere_nested_allDim_separator x y hacc hd hL hbi hr hadj hh
        hm_nn hedge hπ hc hk hκ⟩

end WordRAMSeparators

/-! ## Section 6: Unconditional Optimal `d ≥ 2` Mixed Ball–Sphere Separators (ZERO `L`!)

Using the universal poset greedy-antichain lemma (`LightCapSetup.sphere_antichain_pack`) and
Gaussian great-sphere separation (`gaussian_hyperplane_cut_prob_le` +
`gaussian_hyperplane_sign_diff_prob`), we completely eliminate the nesting height `L` from the
optimal separator bound for ALL `d ≥ 2` mixed ball–sphere graphs and hollow sphere graphs:
`HasComponentSeparator Γ μ (49152 * √d * (∑ v, (deg Γ v + 1))^(1/d) * n^(1 - 2/d)) (2 / 3)`! -/

section UnconditionalOptimalMixedSep

open MeasureTheory ProbabilityTheory

/-- Weighted three-term Hölder (and `d = 2` Cauchy–Schwarz) bound for cap radii:
if `2 ≤ d`, `0 ≤ f i ≤ 1`, `0 < a i`, `0 ≤ ρ i`, `∑_{i ∈ A} a i ≤ D`, `|A| ≤ n`, and
`∑_{i ∈ A} (1 / a i) * f i * (ρ i)^d ≤ 48 * 16^d`, then
`∑_{i ∈ A} f i * ρ i ≤ 128 * D^(1/d) * n^(1 - 2/d)`. -/
private theorem holder_threeTerm_d2_rad {ι : Type*} {d n : ℕ} (hd : 2 ≤ d)
    (A : Finset ι) {f a ρ : ι → ℝ} {D : ℝ}
    (hf0 : ∀ i ∈ A, 0 ≤ f i) (hf1 : ∀ i ∈ A, f i ≤ 1)
    (ha_pos : ∀ i ∈ A, 0 < a i) (hρ0 : ∀ i ∈ A, 0 ≤ ρ i)
    (hD_pos : 0 < D) (hn_pos : 0 < n)
    (hsum_a : ∑ i ∈ A, a i ≤ D)
    (hcard : A.card ≤ n)
    (hpack : ∑ i ∈ A, (1 / a i) * f i * (ρ i) ^ d ≤ 48 * (16 : ℝ) ^ d) :
    ∑ i ∈ A, f i * ρ i ≤ 128 * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set C : ℝ := 128 ^ d
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hpack_C : ∑ i ∈ A, (1 / a i) * f i * (ρ i) ^ d ≤ C := by
    refine hpack.trans ?_
    have h48 : (48 : ℝ) ≤ (8 : ℝ) ^ d := by
      have h1 : (48 : ℝ) ≤ (8 : ℝ) ^ 2 := by norm_num
      have h2 : (8 : ℝ) ^ 2 ≤ (8 : ℝ) ^ d :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hd
      linarith
    have hmul : (8 : ℝ) ^ d * (16 : ℝ) ^ d = (128 : ℝ) ^ d := by
      rw [← mul_pow]; norm_num
    dsimp only [C]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) d]
  have hC_rpow : C ^ ((1 : ℝ) / d) = 128 := by
    dsimp only [C]
    rw [← Real.rpow_natCast (128 : ℝ) d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 128),
      mul_one_div_cancel hd_ne, Real.rpow_one]
  set K : ℝ := 128 * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hf_le_rpow : ∀ i ∈ A, f i ≤ (f i) ^ ((1 : ℝ) / d) := fun i hi => by
    by_cases h0 : f i = 0
    · rw [h0, Real.zero_rpow (by positivity)]
    · have hp : 0 < f i := lt_of_le_of_ne (hf0 i hi) (Ne.symm h0)
      conv_lhs => rw [← Real.rpow_one (f i)]
      exact Real.rpow_le_rpow_of_exponent_ge hp (hf1 i hi)
        ((div_le_one hd_pos).mpr (by exact_mod_cast (by omega : 1 ≤ d)))
  have hpt : ∀ i ∈ A, (f i * ρ i) / K ≤
      (1 / (d : ℝ)) * (((1 / a i) * f i * (ρ i) ^ d) / C) +
      (1 / (d : ℝ)) * (a i / D) +
      (1 - 2 / (d : ℝ)) * (1 / (n : ℝ)) := by
    intro i hi
    have hai : 0 < a i := ha_pos i hi
    set x1 : ℝ := ((1 / a i) * f i * (ρ i) ^ d) / C
    set x2 : ℝ := a i / D
    set x3 : ℝ := 1 / (n : ℝ)
    have hx1 : 0 ≤ x1 := div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hf0 i hi))
      (pow_nonneg (hρ0 i hi) d)) (le_of_lt hC_pos)
    have hx2 : 0 ≤ x2 := div_nonneg (le_of_lt hai) (le_of_lt hD_pos)
    have hx3 : 0 ≤ x3 := by positivity
    have hprod_eq : x1 ^ ((1 : ℝ) / d) * x2 ^ ((1 : ℝ) / d) * x3 ^ (1 - (2 : ℝ) / d) =
        ((f i) ^ ((1 : ℝ) / d) * ρ i) / K := by
      have hρ_rpow : ((ρ i) ^ d) ^ ((1 : ℝ) / d) = ρ i := by
        rw [← Real.rpow_natCast (ρ i) d, ← Real.rpow_mul (hρ0 i hi),
          mul_one_div_cancel hd_ne, Real.rpow_one]
      have ha_rpow : (1 / a i) ^ ((1 : ℝ) / d) * (a i) ^ ((1 : ℝ) / d) = 1 := by
        rw [← Real.mul_rpow (by positivity) (le_of_lt hai),
          one_div_mul_cancel (ne_of_gt hai), Real.one_rpow]
      dsimp only [x1, x2, x3, K]
      rw [Real.div_rpow (mul_nonneg (mul_nonneg (by positivity) (hf0 i hi))
            (pow_nonneg (hρ0 i hi) d)) (le_of_lt hC_pos),
        Real.div_rpow (le_of_lt hai) (le_of_lt hD_pos),
        Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hn_rpos),
        Real.one_rpow, hC_rpow,
        Real.mul_rpow (mul_nonneg (by positivity) (hf0 i hi)) (pow_nonneg (hρ0 i hi) d),
        Real.mul_rpow (by positivity) (hf0 i hi), hρ_rpow]
      have hrew : ((1 / a i) ^ ((1 : ℝ) / d) * (f i) ^ ((1 : ℝ) / d) * ρ i / 128) *
          ((a i) ^ ((1 : ℝ) / d) / D ^ ((1 : ℝ) / d)) * (1 / (n : ℝ) ^ (1 - (2 : ℝ) / d)) =
          (((1 / a i) ^ ((1 : ℝ) / d) * (a i) ^ ((1 : ℝ) / d)) *
            ((f i) ^ ((1 : ℝ) / d) * ρ i)) /
          (128 * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)) := by ring
      rw [hrew, ha_rpow, one_mul]
    have hle_prod : (f i * ρ i) / K ≤
        x1 ^ ((1 : ℝ) / d) * x2 ^ ((1 : ℝ) / d) * x3 ^ (1 - (2 : ℝ) / d) := by
      rw [hprod_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hf_le_rpow i hi) (hρ0 i hi)) (le_of_lt hK_pos)
    have hamgm : x1 ^ ((1 : ℝ) / d) * x2 ^ ((1 : ℝ) / d) * x3 ^ (1 - (2 : ℝ) / d) ≤
        (1 / (d : ℝ)) * x1 + (1 / (d : ℝ)) * x2 + (1 - 2 / (d : ℝ)) * x3 := by
      have hw1 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
      have hw3 : (0 : ℝ) ≤ 1 - 2 / (d : ℝ) := by
        rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd
      have hsumw : (1 : ℝ) / d + 1 / d + (1 - 2 / d) = 1 := by ring
      exact Real.geom_mean_le_arith_mean3_weighted hw1 hw1 hw3 hx1 hx2 hx3 hsumw
    exact hle_prod.trans hamgm
  have hsum_div : (∑ i ∈ A, f i * ρ i) / K ≤ 1 := by
    calc (∑ i ∈ A, f i * ρ i) / K
        = ∑ i ∈ A, (f i * ρ i) / K := Finset.sum_div _ _ _
      _ ≤ ∑ i ∈ A, ((1 / (d : ℝ)) * (((1 / a i) * f i * (ρ i) ^ d) / C) +
            (1 / (d : ℝ)) * (a i / D) + (1 - 2 / (d : ℝ)) * (1 / (n : ℝ))) :=
          Finset.sum_le_sum hpt
      _ = (1 / (d : ℝ)) * ((∑ i ∈ A, (1 / a i) * f i * (ρ i) ^ d) / C) +
          (1 / (d : ℝ)) * ((∑ i ∈ A, a i) / D) +
          (1 - 2 / (d : ℝ)) * ((A.card : ℝ) / (n : ℝ)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
            Finset.sum_const, nsmul_eq_mul, mul_one_div]
          ring
      _ ≤ (1 / (d : ℝ)) * 1 + (1 / (d : ℝ)) * 1 + (1 - 2 / (d : ℝ)) * 1 := by
          have h1 : (∑ i ∈ A, (1 / a i) * f i * (ρ i) ^ d) / C ≤ 1 :=
            (div_le_one hC_pos).mpr hpack_C
          have h2 : (∑ i ∈ A, a i) / D ≤ 1 := (div_le_one hD_pos).mpr hsum_a
          have h3 : (A.card : ℝ) / (n : ℝ) ≤ 1 :=
            (div_le_one hn_rpos).mpr (by exact_mod_cast hcard)
          have hw1 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
          have hw3 : (0 : ℝ) ≤ 1 - 2 / (d : ℝ) := by
            rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd
          linarith [mul_le_mul_of_nonneg_left h1 hw1,
            mul_le_mul_of_nonneg_left h2 hw1,
            mul_le_mul_of_nonneg_left h3 hw3]
      _ = 1 := by ring
  exact (div_le_one hK_pos).mp hsum_div

open Classical in
/-- Concrete separator set `Z(g, ω)` for the unconditional Gaussian + greedy-antichain step. -/
private noncomputable def uncondStepSep {n d : ℕ} {Γ : SimpleGraph (Fin n)}
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {V' : Finset (Fin n)} {μ : ProbMeasure n}
    (S : LightCapSetup Γ isBall c r V' μ)
    (g : EuclideanSpace ℝ (Fin (d + 1)))
    (ω : {v : Fin n // v ∈ V' ∧ isBall v = false} → Bool) : Finset (Fin n) :=
  let P := {v : Fin n // v ∈ V' ∧ isBall v = false}
  let cut : Fin n → Prop := fun u => |⟪g, S.aL u⟫| ≤ 2 * S.ρL u * ‖g‖
  let Z_ball := V'.filter (fun u => isBall u = true ∧ cut u)
  let Z_open := (Finset.univ.filter (fun v : P =>
    greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v ∧ cut v.1)).image Subtype.val
  let R_cut := Finset.univ.filter (fun v : P =>
    greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true ∧ cut v.1)
  let Z_sph := R_cut.biUnion (fun v => V'.filter (fun u => u = v.1 ∨ Γ.Adj u v.1))
  V'ᶜ ∪ Z_ball ∪ Z_open ∪ Z_sph

open Classical in
/-- Probabilistic selection lemma for the unconditional Gaussian + greedy-antichain step:
given a `LightCapSetup` on `V'`, produces a Gaussian normal `g` and antichain realization `ω`
such that `g` is `(1/14)`-balanced on `(V', μ')` AND `uncondStepSep S g ω` has size
`≤ 8192 * √d * s`. -/
private theorem gaussian_step_pick_good {n d : ℕ} (hd : 2 ≤ d)
    {Γ : SimpleGraph (Fin n)}
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    {V' : Finset (Fin n)} {μ : ProbMeasure n}
    (hV'_mass : 2 / 3 < ∑ u ∈ V', μ u)
    (S : LightCapSetup Γ isBall c r V' μ)
    {s : ℝ} (hs_pos : 0 < s)
    (hVhi_card : (V'ᶜ.card : ℝ) ≤ s)
    (hsum_ball : ∑ u ∈ V'.filter (fun u => isBall u = true), S.ρL u ≤ 128 * s)
    (hsum_sph :
      let P := {v : Fin n // v ∈ V' ∧ isBall v = false}
      let prob : P → ℝ := fun v => 1 / (((V'.filter (fun u => Γ.Adj v.1 u)).card : ℝ) + 1)
      let qOpen : P → ℝ := fun v =>
        ∑ ω : P → Bool, bernoulliWeight prob ω *
          (if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v then 1 else 0)
      ∑ v : P, qOpen v * S.ρL v.1 ≤ 128 * s) :
    let P := {v : Fin n // v ∈ V' ∧ isBall v = false}
    ∃ (g : EuclideanSpace ℝ (Fin (d + 1))) (ω : P → Bool),
      let M' := ∑ u ∈ V', μ u
      let Hp := V'.filter (fun u => 0 < ⟪g, S.f0 u⟫)
      let Hm := V'.filter (fun u => ⟪g, S.f0 u⟫ < 0)
      1 / 14 ≤ ((∑ u ∈ Hp, μ u) / M') * ((∑ u ∈ Hm, μ u) / M') ∧
        ((uncondStepSep S g ω).card : ℝ) ≤ 8192 * Real.sqrt (d : ℝ) * s := by
  have hd1 : 1 ≤ d := by omega
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd1)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := by linarith
  let P := {v : Fin n // v ∈ V' ∧ isBall v = false}
  let degV' : P → ℝ := fun v => ((V'.filter (fun u => Γ.Adj v.1 u)).card : ℝ) + 1
  let prob : P → ℝ := fun v => 1 / degV' v
  have hp0 : ∀ v : P, 0 ≤ prob v := fun v => by dsimp only [prob, degV']; positivity
  have hp1 : ∀ v : P, prob v ≤ 1 := fun v => by
    dsimp only [prob, degV']
    have hnn : (0 : ℝ) ≤ ((V'.filter (fun u => Γ.Adj v.1 u)).card : ℝ) := Nat.cast_nonneg _
    exact (div_le_one (by positivity)).mpr (by linarith)
  let qOpen : P → ℝ := fun v =>
    ∑ ω : P → Bool, bernoulliWeight prob ω *
      (if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v then 1 else 0)
  have hqOpen_nn : ∀ v : P, 0 ≤ qOpen v := fun v => Finset.sum_nonneg fun ω _ =>
    mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (by split_ifs <;> norm_num)
  let γ : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
    stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))
  let E_cut : Fin n → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    fun u => {g | |⟪g, S.aL u⟫| ≤ 2 * S.ρL u * ‖g‖}
  have hE_cut_meas : ∀ u : Fin n, MeasurableSet (E_cut u) := fun u =>
    measurableSet_le ((continuous_id.inner continuous_const).abs).measurable
      (continuous_const.mul continuous_norm).measurable
  let Vball : Finset (Fin n) := V'.filter (fun u => isBall u = true)
  let UB_real : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun g =>
    s + (∑ u ∈ Vball, (E_cut u).indicator (fun _ => (1 : ℝ)) g) +
      ∑ v : P, (E_cut v.1).indicator (fun _ => 2 * qOpen v) g
  let UB_enn : EuclideanSpace ℝ (Fin (d + 1)) → ENNReal := fun g =>
    ENNReal.ofReal s + (∑ u ∈ Vball, (E_cut u).indicator (fun _ => (1 : ENNReal)) g) +
      ∑ v : P, (E_cut v.1).indicator (fun _ => ENNReal.ofReal (2 * qOpen v)) g
  have hUB_eq : ∀ g, UB_enn g = ENNReal.ofReal (UB_real g) := by
    intro g
    dsimp only [UB_enn, UB_real]
    have h1_nn : 0 ≤ ∑ u ∈ Vball, (E_cut u).indicator (fun _ => (1 : ℝ)) g :=
      Finset.sum_nonneg fun u _ => by by_cases h : g ∈ E_cut u <;> simp [h]
    have h2_nn : 0 ≤ ∑ v : P, (E_cut v.1).indicator (fun _ => 2 * qOpen v) g :=
      Finset.sum_nonneg fun v _ => by
        by_cases h : g ∈ E_cut v.1
        · rw [Set.indicator_of_mem h]; exact mul_nonneg (by norm_num) (hqOpen_nn v)
        · rw [Set.indicator_of_notMem h]
    rw [ENNReal.ofReal_add (add_nonneg (le_of_lt hs_pos) h1_nn) h2_nn,
      ENNReal.ofReal_add (le_of_lt hs_pos) h1_nn]
    congr 1
    · congr 1
      rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => by by_cases h : g ∈ E_cut u <;> simp [h])]
      apply Finset.sum_congr rfl; intro u _
      by_cases h : g ∈ E_cut u <;> simp [h]
    · rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => by
        by_cases h : g ∈ E_cut v.1
        · rw [Set.indicator_of_mem h]; exact mul_nonneg (by norm_num) (hqOpen_nn v)
        · rw [Set.indicator_of_notMem h])]
      apply Finset.sum_congr rfl; intro v _
      by_cases h : g ∈ E_cut v.1 <;> simp [h]
  have hUB_meas : Measurable UB_enn := by
    refine Measurable.add (Measurable.add measurable_const ?_) ?_
    · exact Finset.measurable_sum _ fun u _ => measurable_const.indicator (hE_cut_meas u)
    · exact Finset.measurable_sum _ fun v _ => measurable_const.indicator (hE_cut_meas v.1)
  set M_ub : ℝ := 1537 * Real.sqrt (d : ℝ) * s
  have hM_ub_pos : 0 < M_ub := by dsimp only [M_ub]; positivity
  have hint_UB : ∫⁻ g, UB_enn g ∂γ ≤ ENNReal.ofReal M_ub := by
    have hm1 : Measurable (fun g => ∑ u ∈ Vball, (E_cut u).indicator (fun _ => (1 : ENNReal)) g) :=
      Finset.measurable_sum _ fun u _ => measurable_const.indicator (hE_cut_meas u)
    have hm2 : Measurable (fun g => ∑ v : P,
        (E_cut v.1).indicator (fun _ => ENNReal.ofReal (2 * qOpen v)) g) :=
      Finset.measurable_sum _ fun v _ => measurable_const.indicator (hE_cut_meas v.1)
    have hsplit : ∫⁻ g, UB_enn g ∂γ =
        ENNReal.ofReal s +
        (∑ u ∈ Vball, γ (E_cut u)) +
        (∑ v : P, ENNReal.ofReal (2 * qOpen v) * γ (E_cut v.1)) := by
      dsimp only [UB_enn]
      rw [lintegral_add_left (measurable_const.add hm1),
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_finsetSum _ (fun u _ => measurable_const.indicator (hE_cut_meas u)),
        lintegral_finsetSum _ (fun v _ => measurable_const.indicator (hE_cut_meas v.1))]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl; intro u _
        rw [lintegral_indicator (hE_cut_meas u), setLIntegral_const, one_mul]
      · apply Finset.sum_congr rfl; intro v _
        rw [lintegral_indicator (hE_cut_meas v.1), setLIntegral_const]
    rw [hsplit]
    have hball_int : ∑ u ∈ Vball, γ (E_cut u) ≤
        ENNReal.ofReal (4 * Real.sqrt (d : ℝ) * ∑ u ∈ Vball, S.ρL u) := by
      calc ∑ u ∈ Vball, γ (E_cut u)
          ≤ ∑ u ∈ Vball, ENNReal.ofReal (4 * Real.sqrt (d : ℝ) * S.ρL u) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hcut := gaussian_hyperplane_cut_prob_le hd1 (S.aL_norm u)
              (le_of_lt (S.ρL_pos u))
            rw [← ENNReal.ofReal_toReal (measure_ne_top γ (E_cut u))]
            exact ENNReal.ofReal_le_ofReal hcut
        _ = ENNReal.ofReal (∑ u ∈ Vball, 4 * Real.sqrt (d : ℝ) * S.ρL u) :=
            (ENNReal.ofReal_sum_of_nonneg fun u _ =>
              mul_nonneg (by positivity) (le_of_lt (S.ρL_pos u))).symm
        _ = ENNReal.ofReal (4 * Real.sqrt (d : ℝ) * ∑ u ∈ Vball, S.ρL u) := by
            rw [Finset.mul_sum]
    have hsph_int : ∑ v : P, ENNReal.ofReal (2 * qOpen v) * γ (E_cut v.1) ≤
        ENNReal.ofReal (8 * Real.sqrt (d : ℝ) * ∑ v : P, qOpen v * S.ρL v.1) := by
      calc ∑ v : P, ENNReal.ofReal (2 * qOpen v) * γ (E_cut v.1)
          ≤ ∑ v : P, ENNReal.ofReal (8 * Real.sqrt (d : ℝ) * (qOpen v * S.ρL v.1)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hcut := gaussian_hyperplane_cut_prob_le hd1 (S.aL_norm v.1)
              (le_of_lt (S.ρL_pos v.1))
            rw [← ENNReal.ofReal_toReal (measure_ne_top γ (E_cut v.1)),
              ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (hqOpen_nn v))]
            refine ENNReal.ofReal_le_ofReal ?_
            have hmul := mul_le_mul_of_nonneg_left hcut
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hqOpen_nn v))
            change 2 * qOpen v * (γ (E_cut v.1)).toReal ≤ _ at hmul
            linarith [show 2 * qOpen v * (4 * Real.sqrt (d : ℝ) * S.ρL v.1) =
              8 * Real.sqrt (d : ℝ) * (qOpen v * S.ρL v.1) by ring]
        _ = ENNReal.ofReal (∑ v : P, 8 * Real.sqrt (d : ℝ) * (qOpen v * S.ρL v.1)) :=
            (ENNReal.ofReal_sum_of_nonneg fun v _ =>
              mul_nonneg (by positivity) (mul_nonneg (hqOpen_nn v) (le_of_lt (S.ρL_pos v.1)))).symm
        _ = ENNReal.ofReal (8 * Real.sqrt (d : ℝ) * ∑ v : P, qOpen v * S.ρL v.1) := by
            rw [Finset.mul_sum]
    calc ENNReal.ofReal s + (∑ u ∈ Vball, γ (E_cut u)) +
            (∑ v : P, ENNReal.ofReal (2 * qOpen v) * γ (E_cut v.1))
        ≤ ENNReal.ofReal s + ENNReal.ofReal (4 * Real.sqrt (d : ℝ) * ∑ u ∈ Vball, S.ρL u) +
            ENNReal.ofReal (8 * Real.sqrt (d : ℝ) * ∑ v : P, qOpen v * S.ρL v.1) :=
          add_le_add (add_le_add le_rfl hball_int) hsph_int
      _ = ENNReal.ofReal (s + 4 * Real.sqrt (d : ℝ) * (∑ u ∈ Vball, S.ρL u) +
            8 * Real.sqrt (d : ℝ) * ∑ v : P, qOpen v * S.ρL v.1) := by
          have hb_nn : 0 ≤ 4 * Real.sqrt (d : ℝ) * ∑ u ∈ Vball, S.ρL u :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => le_of_lt (S.ρL_pos u))
          have hs_nn : 0 ≤ 8 * Real.sqrt (d : ℝ) * ∑ v : P, qOpen v * S.ρL v.1 :=
            mul_nonneg (by positivity)
              (Finset.sum_nonneg fun v _ => mul_nonneg (hqOpen_nn v) (le_of_lt (S.ρL_pos v.1)))
          rw [← ENNReal.ofReal_add (le_of_lt hs_pos) hb_nn,
            ← ENNReal.ofReal_add (add_nonneg (le_of_lt hs_pos) hb_nn) hs_nn]
      _ ≤ ENNReal.ofReal M_ub := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mul_le_mul_of_nonneg_left hsum_ball (by positivity : 0 ≤ 4 * Real.sqrt (d : ℝ))
          have h2 := mul_le_mul_of_nonneg_left hsum_sph (by positivity : 0 ≤ 8 * Real.sqrt (d : ℝ))
          dsimp only [M_ub]; nlinarith
  set T_sep : ℝ := 8192 * Real.sqrt (d : ℝ) * s
  have hT_pos : 0 < T_sep := by dsimp only [T_sep]; positivity
  let E_big : Set (EuclideanSpace ℝ (Fin (d + 1))) := {g | T_sep < UB_real g}
  have hbig_prob : γ.real E_big ≤ 1 / 4 := by
    have hsub : E_big ⊆ {g | ENNReal.ofReal T_sep ≤ UB_enn g} := by
      intro g hg; simp only [Set.mem_setOf_eq, E_big] at hg ⊢
      rw [hUB_eq g]; exact ENNReal.ofReal_le_ofReal (le_of_lt hg)
    have hmarkov : ENNReal.ofReal T_sep * γ {g | ENNReal.ofReal T_sep ≤ UB_enn g} ≤
        ∫⁻ g, UB_enn g ∂γ :=
      mul_meas_ge_le_lintegral₀ hUB_meas.aemeasurable (ENNReal.ofReal T_sep)
    have h1 : ENNReal.ofReal T_sep * γ E_big ≤ ENNReal.ofReal M_ub :=
      (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hint_UB)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hT_pos),
      ENNReal.toReal_ofReal (le_of_lt hM_ub_pos)] at h2
    change T_sep * γ.real E_big ≤ M_ub at h2
    dsimp only [T_sep, M_ub] at h2
    nlinarith [mul_pos hsqrt_pos hs_pos]
  -- Balance lower bound on `(V', μ')` using `S.f0_centered` and `gaussian_hyperplane_sign_diff_prob`
  set M' : ℝ := ∑ u ∈ V', μ u
  have hM'_pos : 0 < M' := by linarith
  let μ' : Fin n → ℝ := fun u => μ u / M'
  have hμ'_pos : ∀ u : Fin n, 0 < μ' u := fun u => div_pos (μ.pos u) hM'_pos
  have hμ'_sum : ∑ u ∈ V', μ' u = 1 := by
    dsimp only [μ']; rw [← Finset.sum_div]; exact div_self (ne_of_gt hM'_pos)
  have hμ'_cent : ∑ u ∈ V', μ' u • S.f0 u = 0 := by
    have hrew : ∑ u ∈ V', μ' u • S.f0 u = (1 / M') • ∑ u ∈ V', μ u • S.f0 u := by
      rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro u _
      rw [smul_smul]; dsimp only [μ']; congr 1; ring
    rw [hrew, S.f0_centered, smul_zero]
  have hsum_dist_sq : ∑ u ∈ V', ∑ v ∈ V', μ' u * μ' v * ‖S.f0 u - S.f0 v‖ ^ 2 = 2 := by
    have hterm : ∀ u v : Fin n, μ' u * μ' v * ‖S.f0 u - S.f0 v‖ ^ 2 =
        2 * (μ' u * μ' v) - 2 * ⟪μ' u • S.f0 u, μ' v • S.f0 v⟫ := fun u v => by
      rw [norm_sub_sq_real, S.f0_norm u, S.f0_norm v, real_inner_smul_left, real_inner_smul_right]
      ring
    calc ∑ u ∈ V', ∑ v ∈ V', μ' u * μ' v * ‖S.f0 u - S.f0 v‖ ^ 2
        = ∑ u ∈ V', ∑ v ∈ V', (2 * (μ' u * μ' v) - 2 * ⟪μ' u • S.f0 u, μ' v • S.f0 v⟫) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v
      _ = 2 * (∑ u ∈ V', μ' u) * (∑ v ∈ V', μ' v) -
            2 * ⟪∑ u ∈ V', μ' u • S.f0 u, ∑ v ∈ V', μ' v • S.f0 v⟫ := by
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, inner_sum, sum_inner]
          congr 1
          · rw [mul_assoc]; congr 1; rw [← Finset.sum_mul]
          · congr 1; exact Finset.sum_comm
      _ = 2 := by rw [hμ'_sum, hμ'_cent, inner_zero_left]; ring
  let Hp : EuclideanSpace ℝ (Fin (d + 1)) → Finset (Fin n) :=
    fun g => V'.filter (fun u => 0 < ⟪g, S.f0 u⟫)
  let Hm : EuclideanSpace ℝ (Fin (d + 1)) → Finset (Fin n) :=
    fun g => V'.filter (fun u => ⟪g, S.f0 u⟫ < 0)
  let X : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun g => (∑ u ∈ Hp g, μ' u) * (∑ u ∈ Hm g, μ' u)
  have hX_nn : ∀ g, 0 ≤ X g := fun g =>
    mul_nonneg (Finset.sum_nonneg fun u _ => le_of_lt (hμ'_pos u))
      (Finset.sum_nonneg fun u _ => le_of_lt (hμ'_pos u))
  have hX_le_quarter : ∀ g, X g ≤ 1 / 4 := by
    intro g
    have hdisj : Disjoint (Hp g) (Hm g) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hsub : Hp g ∪ Hm g ⊆ V' :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_le1 : (∑ u ∈ Hp g, μ' u) + (∑ u ∈ Hm g, μ' u) ≤ 1 := by
      rw [← Finset.sum_union hdisj, ← hμ'_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => le_of_lt (hμ'_pos u)
    have hsum_nn : 0 ≤ (∑ u ∈ Hp g, μ' u) + (∑ u ∈ Hm g, μ' u) :=
      add_nonneg (Finset.sum_nonneg fun u _ => le_of_lt (hμ'_pos u))
        (Finset.sum_nonneg fun u _ => le_of_lt (hμ'_pos u))
    dsimp only [X]
    nlinarith [sq_nonneg ((∑ u ∈ Hp g, μ' u) - (∑ u ∈ Hm g, μ' u)), hsum_nn]
  let E_diff : Fin n → Fin n → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    fun u v => {g | (0 < ⟪g, S.f0 u⟫ ∧ ⟪g, S.f0 v⟫ < 0) ∨ (⟪g, S.f0 u⟫ < 0 ∧ 0 < ⟪g, S.f0 v⟫)}
  have hE_diff_meas : ∀ u v : Fin n, MeasurableSet (E_diff u v) := fun u v => by
    have hmu : Measurable (fun g : EuclideanSpace ℝ (Fin (d + 1)) => ⟪g, S.f0 u⟫) :=
      (continuous_id.inner continuous_const).measurable
    have hmv : Measurable (fun g : EuclideanSpace ℝ (Fin (d + 1)) => ⟪g, S.f0 v⟫) :=
      (continuous_id.inner continuous_const).measurable
    exact ((measurableSet_lt measurable_const hmu).inter
        (measurableSet_lt hmv measurable_const)).union
      ((measurableSet_lt hmu measurable_const).inter (measurableSet_lt measurable_const hmv))
  have h2X_eq : ∀ g, 2 * X g =
      ∑ u ∈ V', ∑ v ∈ V', (E_diff u v).indicator (fun _ => μ' u * μ' v) g := by
    intro g
    have hsplit : ∀ u v : Fin n,
        (E_diff u v).indicator (fun _ => μ' u * μ' v) g =
          (if 0 < ⟪g, S.f0 u⟫ ∧ ⟪g, S.f0 v⟫ < 0 then μ' u * μ' v else 0) +
          (if ⟪g, S.f0 u⟫ < 0 ∧ 0 < ⟪g, S.f0 v⟫ then μ' u * μ' v else 0) := by
      intro u v
      by_cases h1 : 0 < ⟪g, S.f0 u⟫ ∧ ⟪g, S.f0 v⟫ < 0
      · have h2 : ¬ (⟪g, S.f0 u⟫ < 0 ∧ 0 < ⟪g, S.f0 v⟫) := fun h => by linarith [h1.1, h.1]
        have hmem : g ∈ E_diff u v := Or.inl h1
        simp [hmem, h1, h2]
      · by_cases h2 : ⟪g, S.f0 u⟫ < 0 ∧ 0 < ⟪g, S.f0 v⟫
        · have hmem : g ∈ E_diff u v := Or.inr h2
          simp [hmem, h1, h2]
        · have hmem : g ∉ E_diff u v := fun h => h.elim h1 h2
          simp [hmem, h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpm : ∑ u ∈ V', ∑ v ∈ V', (if 0 < ⟪g, S.f0 u⟫ ∧ ⟪g, S.f0 v⟫ < 0 then μ' u * μ' v else 0) =
        X g := by
      dsimp only [X, Hp, Hm]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro u _
      by_cases hu : 0 < ⟪g, S.f0 u⟫
      · simp only [hu, true_and, ↓reduceIte]
      · simp [hu]
    have hmp : ∑ u ∈ V', ∑ v ∈ V', (if ⟪g, S.f0 u⟫ < 0 ∧ 0 < ⟪g, S.f0 v⟫ then μ' u * μ' v else 0) =
        X g := by
      rw [Finset.sum_comm, ← hpm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      by_cases h1 : 0 < ⟪g, S.f0 u⟫ ∧ ⟪g, S.f0 v⟫ < 0
      · simp [h1.1, h1.2, mul_comm]
      · have h2 : ¬ (⟪g, S.f0 v⟫ < 0 ∧ 0 < ⟪g, S.f0 u⟫) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2]
    rw [hpm, hmp]; ring
  have h2X_enn : ∀ g, ENNReal.ofReal (2 * X g) =
      ∑ u ∈ V', ∑ v ∈ V', (E_diff u v).indicator (fun _ => ENNReal.ofReal (μ' u * μ' v)) g := by
    intro g
    rw [h2X_eq g, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl; intro u _
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl; intro v _
        by_cases h : g ∈ E_diff u v <;> simp [h]
      · intro v _; by_cases h : g ∈ E_diff u v
        · simp [h, le_of_lt (mul_pos (hμ'_pos u) (hμ'_pos v))]
        · simp [h]
    · intro u _
      refine Finset.sum_nonneg fun v _ => ?_
      by_cases h : g ∈ E_diff u v
      · simp [h, le_of_lt (mul_pos (hμ'_pos u) (hμ'_pos v))]
      · simp [h]
  have hint_2X_ge : ENNReal.ofReal (1 / Real.pi) ≤ ∫⁻ g, ENNReal.ofReal (2 * X g) ∂γ := by
    simp_rw [h2X_enn]
    rw [lintegral_finsetSum _ (fun u _ =>
      Finset.measurable_sum _ (fun v _ => measurable_const.indicator (hE_diff_meas u v)))]
    have hinner : ∀ u : Fin n,
        ∫⁻ g, (∑ v ∈ V', (E_diff u v).indicator (fun _ => ENNReal.ofReal (μ' u * μ' v)) g) ∂γ =
          ∑ v ∈ V', ENNReal.ofReal (μ' u * μ' v) * γ (E_diff u v) := by
      intro u
      rw [lintegral_finsetSum _ (fun v _ => measurable_const.indicator (hE_diff_meas u v))]
      apply Finset.sum_congr rfl; intro v _
      rw [lintegral_indicator (hE_diff_meas u v), setLIntegral_const]
    simp_rw [hinner]
    have hterm_ge : ∀ u v : Fin n,
        ENNReal.ofReal (μ' u * μ' v * (‖S.f0 u - S.f0 v‖ ^ 2 / (2 * Real.pi))) ≤
          ENNReal.ofReal (μ' u * μ' v) * γ (E_diff u v) := fun u v => by
      rw [ENNReal.ofReal_mul (le_of_lt (mul_pos (hμ'_pos u) (hμ'_pos v)))]
      refine mul_le_mul_right ?_ _
      have hprob := gaussian_hyperplane_sign_diff_prob hd1 (S.f0_norm u) (S.f0_norm v)
      rw [← ENNReal.ofReal_toReal (measure_ne_top γ (E_diff u v))]
      exact ENNReal.ofReal_le_ofReal hprob
    calc ENNReal.ofReal (1 / Real.pi)
        = ENNReal.ofReal (∑ u ∈ V', ∑ v ∈ V',
            μ' u * μ' v * (‖S.f0 u - S.f0 v‖ ^ 2 / (2 * Real.pi))) := by
          congr 1
          have hrew : (∑ u ∈ V', ∑ v ∈ V',
              μ' u * μ' v * (‖S.f0 u - S.f0 v‖ ^ 2 / (2 * Real.pi))) =
            (∑ u ∈ V', ∑ v ∈ V', μ' u * μ' v * ‖S.f0 u - S.f0 v‖ ^ 2) / (2 * Real.pi) := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro v _; ring
          rw [hrew, hsum_dist_sq]; field_simp [ne_of_gt Real.pi_pos]
      _ = ∑ u ∈ V', ∑ v ∈ V',
            ENNReal.ofReal (μ' u * μ' v * (‖S.f0 u - S.f0 v‖ ^ 2 / (2 * Real.pi))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          · apply Finset.sum_congr rfl; intro u _
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro v _; exact mul_nonneg (le_of_lt (mul_pos (hμ'_pos u) (hμ'_pos v))) (by positivity)
          · intro u _; exact Finset.sum_nonneg fun v _ =>
              mul_nonneg (le_of_lt (mul_pos (hμ'_pos u) (hμ'_pos v))) (by positivity)
      _ ≤ ∑ u ∈ V', ∑ v ∈ V', ENNReal.ofReal (μ' u * μ' v) * γ (E_diff u v) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm_ge u v
  let E_bal : Set (EuclideanSpace ℝ (Fin (d + 1))) := {g | 1 / 14 ≤ X g}
  have hX_meas : Measurable (fun g => ENNReal.ofReal (2 * X g)) := by
    have heq : (fun g => ENNReal.ofReal (2 * X g)) = fun g =>
        ∑ u ∈ V', ∑ v ∈ V', (E_diff u v).indicator (fun _ => ENNReal.ofReal (μ' u * μ' v)) g :=
      funext h2X_enn
    rw [heq]
    exact Finset.measurable_sum _ fun u _ =>
      Finset.measurable_sum _ fun v _ => measurable_const.indicator (hE_diff_meas u v)
  have hE_bal_meas : MeasurableSet E_bal := by
    have hset : E_bal = {g | ENNReal.ofReal (1 / 7) ≤ ENNReal.ofReal (2 * X g)} := by
      ext g; simp only [E_bal, Set.mem_setOf_eq]
      rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (hX_nn g))]
      constructor <;> intro h <;> linarith
    rw [hset]; exact measurableSet_le measurable_const hX_meas
  have hbal_prob : 1 / 4 < γ.real E_bal := by
    have hpt : ∀ g, ENNReal.ofReal (2 * X g) ≤
        ENNReal.ofReal (1 / 7) + E_bal.indicator (fun _ => ENNReal.ofReal (5 / 14)) g := fun g => by
      by_cases hg : g ∈ E_bal
      · rw [Set.indicator_of_mem hg, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hX_le_quarter g])
      · rw [Set.indicator_of_notMem hg, add_zero]
        have hlt : X g < 1 / 14 := lt_of_not_ge hg
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hint_ub : ∫⁻ g, ENNReal.ofReal (2 * X g) ∂γ ≤
        ENNReal.ofReal (1 / 7) + ENNReal.ofReal (5 / 14) * γ E_bal := by
      calc ∫⁻ g, ENNReal.ofReal (2 * X g) ∂γ
          ≤ ∫⁻ g, (ENNReal.ofReal (1 / 7) +
              E_bal.indicator (fun _ => ENNReal.ofReal (5 / 14)) g) ∂γ := lintegral_mono hpt
        _ = ENNReal.ofReal (1 / 7) + ENNReal.ofReal (5 / 14) * γ E_bal := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_indicator hE_bal_meas, setLIntegral_const]
    have hcomb := hint_2X_ge.trans hint_ub
    have hrhs_ne_top : ENNReal.ofReal (1 / 7) + ENNReal.ofReal (5 / 14) * γ E_bal ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top γ E_bal)⟩
    have hreal := ENNReal.toReal_mono hrhs_ne_top hcomb
    rw [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top γ E_bal)),
      ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
    change 1 / Real.pi ≤ 1 / 7 + (5 / 14) * γ.real E_bal at hreal
    have hpi : (1 : ℝ) / Real.pi > 1 / 3.15 :=
      one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_d2
    linarith
  -- Pick `g ∈ E_bal \ E_big`
  have hex_g : ∃ g : EuclideanSpace ℝ (Fin (d + 1)), g ∈ E_bal ∧ g ∉ E_big := by
    by_contra hall; push Not at hall
    have hle : γ.real E_bal ≤ γ.real E_big :=
      ENNReal.toReal_mono (measure_ne_top γ E_big) (measure_mono fun g hg => hall g hg)
    linarith
  obtain ⟨g, hg_bal, hg_small⟩ := hex_g
  have hUB_le : UB_real g ≤ T_sep := le_of_not_gt hg_small
  -- Now average `|Z(g, ω)|` over `ω` with `bernoulliWeight prob` and pick a good `ω`!
  let cut : Fin n → Prop := fun u => |⟪g, S.aL u⟫| ≤ 2 * S.ρL u * ‖g‖
  let Zof : (P → Bool) → Finset (Fin n) := fun ω => uncondStepSep S g ω
  have hZof_le : ∀ ω : P → Bool, ((Zof ω).card : ℝ) ≤
      (V'ᶜ.card : ℝ) +
      (∑ u ∈ Vball, (E_cut u).indicator (fun _ => (1 : ℝ)) g) +
      (∑ v : P, (E_cut v.1).indicator (fun _ =>
        if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v then (1 : ℝ) else 0) g) +
      (∑ v : P, (E_cut v.1).indicator (fun _ =>
        (if greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true then (1 : ℝ) else 0) *
          degV' v) g) := by
    intro ω
    let Z_ball := V'.filter (fun u => isBall u = true ∧ cut u)
    let Z_open := (Finset.univ.filter (fun v : P =>
      greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v ∧ cut v.1)).image Subtype.val
    let R_cut := Finset.univ.filter (fun v : P =>
      greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true ∧ cut v.1)
    let Z_sph := R_cut.biUnion (fun v => V'.filter (fun u => u = v.1 ∨ Γ.Adj u v.1))
    have hcard_union : (Zof ω).card ≤ V'ᶜ.card + Z_ball.card + Z_open.card + Z_sph.card := by
      change (V'ᶜ ∪ Z_ball ∪ Z_open ∪ Z_sph).card ≤ _
      have h1 := Finset.card_union_le (V'ᶜ ∪ Z_ball ∪ Z_open) Z_sph
      have h2 := Finset.card_union_le (V'ᶜ ∪ Z_ball) Z_open
      have h3 := Finset.card_union_le V'ᶜ Z_ball
      omega
    have hball_eq : (Z_ball.card : ℝ) =
        ∑ u ∈ Vball, (E_cut u).indicator (fun _ => (1 : ℝ)) g := by
      have hf : Z_ball = Vball.filter (fun u => cut u) := by
        ext u; simp [Z_ball, Vball, and_assoc]
      rw [hf, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro u _
      by_cases hc : cut u
      · have hm : g ∈ E_cut u := hc
        simp [hc, hm]
      · have hm : g ∉ E_cut u := hc
        simp [hc, hm]
    have hopen_le : (Z_open.card : ℝ) ≤
        ∑ v : P, (E_cut v.1).indicator (fun _ =>
          if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v then (1 : ℝ) else 0) g := by
      have h1 : Z_open.card ≤ (Finset.univ.filter (fun v : P =>
          greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v ∧ cut v.1)).card :=
        Finset.card_image_le
      have h2 : ((Finset.univ.filter (fun v : P =>
          greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v ∧ cut v.1)).card : ℝ) =
          ∑ v : P, (E_cut v.1).indicator (fun _ =>
            if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v then (1 : ℝ) else 0) g := by
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro v _
        by_cases hc : cut v.1
        · have hm : g ∈ E_cut v.1 := hc
          by_cases hop : greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v <;>
            simp [hc, hm, hop]
        · have hm : g ∉ E_cut v.1 := hc
          simp [hc, hm]
      exact (Nat.cast_le.mpr h1).trans (le_of_eq h2)
    have hsph_le : (Z_sph.card : ℝ) ≤
        ∑ v : P, (E_cut v.1).indicator (fun _ =>
          (if greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true then (1 : ℝ) else 0) *
            degV' v) g := by
      have h1 : Z_sph.card ≤ ∑ v ∈ R_cut, (V'.filter (fun u => u = v.1 ∨ Γ.Adj u v.1)).card :=
        Finset.card_biUnion_le
      have hnb_le : ∀ v : P, ((V'.filter (fun u => u = v.1 ∨ Γ.Adj u v.1)).card : ℝ) ≤ degV' v := by
        intro v
        have hsub : V'.filter (fun u => u = v.1 ∨ Γ.Adj u v.1) ⊆
            insert v.1 (V'.filter (fun u => Γ.Adj v.1 u)) := by
          intro u hu
          obtain ⟨huV', h1 | h2⟩ := Finset.mem_filter.mp hu
          · exact Finset.mem_insert.mpr (Or.inl h1)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨huV', h2.symm⟩))
        have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        dsimp only [degV']; exact_mod_cast hc
      calc (Z_sph.card : ℝ)
          ≤ ∑ v ∈ R_cut, ((V'.filter (fun u => u = v.1 ∨ Γ.Adj u v.1)).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ∑ v ∈ R_cut, degV' v := Finset.sum_le_sum fun v _ => hnb_le v
        _ = ∑ v : P, (E_cut v.1).indicator (fun _ =>
              (if greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true
               then (1 : ℝ) else 0) * degV' v) g := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro v _
            by_cases hc : cut v.1
            · have hm : g ∈ E_cut v.1 := hc
              by_cases hR : greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true <;>
                simp [hc, hm, hR]
            · have hm : g ∉ E_cut v.1 := hc
              simp [hc, hm]
    have hcard_r : ((Zof ω).card : ℝ) ≤
        (V'ᶜ.card : ℝ) + (Z_ball.card : ℝ) + (Z_open.card : ℝ) + (Z_sph.card : ℝ) := by
      exact_mod_cast hcard_union
    linarith
  have havg_le : ∑ ω : P → Bool, bernoulliWeight prob ω * ((Zof ω).card : ℝ) ≤ UB_real g := by
    have hsum1 : ∑ ω : P → Bool, bernoulliWeight prob ω = 1 := sum_bernoulliWeight_eq_one prob
    have hterm_open : ∑ ω : P → Bool, bernoulliWeight prob ω *
        (∑ v : P, (E_cut v.1).indicator (fun _ =>
          if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v then (1 : ℝ) else 0) g) =
        ∑ v : P, (E_cut v.1).indicator (fun _ => qOpen v) g := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      by_cases hm : g ∈ E_cut v.1
      · simp [hm, qOpen]
      · simp [hm]
    have hterm_sph : ∑ ω : P → Bool, bernoulliWeight prob ω *
        (∑ v : P, (E_cut v.1).indicator (fun _ =>
          (if greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true then (1 : ℝ) else 0) *
            degV' v) g) =
        ∑ v : P, (E_cut v.1).indicator (fun _ => qOpen v) g := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      by_cases hm : g ∈ E_cut v.1
      · simp only [Set.indicator_of_mem hm]
        have hrew : ∑ ω : P → Bool, bernoulliWeight prob ω *
            ((if greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true then (1 : ℝ) else 0) *
              degV' v) =
            (∑ ω : P → Bool, bernoulliWeight prob ω *
              (if greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true then (1 : ℝ) else 0)) *
              degV' v := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ω _; ring
        rw [hrew, sum_bernoulliWeight_greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans prob v]
        dsimp only [prob, qOpen]
        have hdeg_pos : 0 < degV' v := by dsimp only [degV']; positivity
        field_simp [ne_of_gt hdeg_pos]; rfl
      · simp [hm]
    calc ∑ ω : P → Bool, bernoulliWeight prob ω * ((Zof ω).card : ℝ)
        ≤ ∑ ω : P → Bool, bernoulliWeight prob ω *
            ((V'ᶜ.card : ℝ) +
              (∑ u ∈ Vball, (E_cut u).indicator (fun _ => (1 : ℝ)) g) +
              (∑ v : P, (E_cut v.1).indicator (fun _ =>
                if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v then (1 : ℝ) else 0) g) +
              (∑ v : P, (E_cut v.1).indicator (fun _ =>
                (if greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true
                 then (1 : ℝ) else 0) * degV' v) g)) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hZof_le ω) (bernoulliWeight_nonneg hp0 hp1 ω)
      _ = (V'ᶜ.card : ℝ) + (∑ u ∈ Vball, (E_cut u).indicator (fun _ => (1 : ℝ)) g) +
            (∑ v : P, (E_cut v.1).indicator (fun _ => qOpen v) g) +
            (∑ v : P, (E_cut v.1).indicator (fun _ => qOpen v) g) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul,
            hterm_open, hterm_sph]
      _ ≤ UB_real g := by
          dsimp only [UB_real]
          have h2q : (∑ v : P, (E_cut v.1).indicator (fun _ => qOpen v) g) +
              (∑ v : P, (E_cut v.1).indicator (fun _ => qOpen v) g) =
              ∑ v : P, (E_cut v.1).indicator (fun _ => 2 * qOpen v) g := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro v _
            by_cases hm : g ∈ E_cut v.1 <;> simp [hm]; ring
          linarith
  have hex_ω : ∃ ω : P → Bool, ((Zof ω).card : ℝ) ≤ T_sep := by
    by_contra hall; push Not at hall
    have hgt : T_sep < ∑ ω : P → Bool, bernoulliWeight prob ω * ((Zof ω).card : ℝ) := by
      have hsum1 : ∑ ω : P → Bool, bernoulliWeight prob ω = 1 := sum_bernoulliWeight_eq_one prob
      have hne : (Finset.univ : Finset (P → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
      have hpos_ex : ∃ ω : P → Bool, 0 < bernoulliWeight prob ω := by
        by_contra h0; push Not at h0
        have hz : ∑ ω : P → Bool, bernoulliWeight prob ω = 0 :=
          Finset.sum_eq_zero fun ω _ => le_antisymm (h0 ω) (bernoulliWeight_nonneg hp0 hp1 ω)
        linarith
      obtain ⟨ω₀, hω₀⟩ := hpos_ex
      calc T_sep = ∑ ω : P → Bool, bernoulliWeight prob ω * T_sep := by
            rw [← Finset.sum_mul, hsum1, one_mul]
        _ < ∑ ω : P → Bool, bernoulliWeight prob ω * ((Zof ω).card : ℝ) :=
            Finset.sum_lt_sum
              (fun ω _ => mul_le_mul_of_nonneg_left (le_of_lt (hall ω))
                (bernoulliWeight_nonneg hp0 hp1 ω))
              ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hall ω₀) hω₀⟩
    linarith
  obtain ⟨ω, hω⟩ := hex_ω
  refine ⟨g, ω, ?_, hω⟩
  have hXeq : X g = ((∑ u ∈ Hp g, μ u) / M') * ((∑ u ∈ Hm g, μ u) / M') := by
    dsimp only [X, μ']; rw [Finset.sum_div, Finset.sum_div]
  rw [← hXeq]; exact hg_bal

open Classical in
/-- Separation lemma for `uncondStepSep S g ω`: if `g` is `(1/14)`-balanced on `(V', μ')`,
then EVERY connected component of `Γ - uncondStepSep S g ω` has `μ`-mass `≤ 13 / 14`. -/
private theorem uncondStepSep_comp_le {n d : ℕ}
    {Γ : SimpleGraph (Fin n)}
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {V' : Finset (Fin n)} {μ : ProbMeasure n}
    (hV'_mass : 2 / 3 < ∑ u ∈ V', μ u)
    (S : LightCapSetup Γ isBall c r V' μ)
    (g : EuclideanSpace ℝ (Fin (d + 1)))
    (ω : {v : Fin n // v ∈ V' ∧ isBall v = false} → Bool)
    (hbal_g :
      let M' := ∑ u ∈ V', μ u
      let Hp := V'.filter (fun u => 0 < ⟪g, S.f0 u⟫)
      let Hm := V'.filter (fun u => ⟪g, S.f0 u⟫ < 0)
      1 / 14 ≤ ((∑ u ∈ Hp, μ u) / M') * ((∑ u ∈ Hm, μ u) / M'))
    (Z : Finset (Fin n)) (hZ_eq : Z = uncondStepSep S g ω)
    (comp : (Γ.induce {v : Fin n | v ∉ Z}).ConnectedComponent) :
    μ.measure (compVerts Γ Z comp) ≤ 13 / 14 := by
  let P := {v : Fin n // v ∈ V' ∧ isBall v = false}
  let cut : Fin n → Prop := fun u => |⟪g, S.aL u⟫| ≤ 2 * S.ρL u * ‖g‖
  let Z_ball := V'.filter (fun u => isBall u = true ∧ cut u)
  let Z_open := (Finset.univ.filter (fun v : P =>
    greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v ∧ cut v.1)).image Subtype.val
  let R_cut := Finset.univ.filter (fun v : P =>
    greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true ∧ cut v.1)
  let Z_sph := R_cut.biUnion (fun v => V'.filter (fun u => u = v.1 ∨ Γ.Adj u v.1))
  have hZ_unfold : Z = V'ᶜ ∪ Z_ball ∪ Z_open ∪ Z_sph := hZ_eq
  let C := compVerts Γ Z comp
  have hnotZ_V' : ∀ u : Fin n, u ∉ Z → u ∈ V' := fun u huZ => by
    rw [hZ_unfold] at huZ
    by_contra hn; exact huZ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_compl.mpr hn))))
  have hnotZ_disj_nb : ∀ v ∈ R_cut, ∀ u : Fin n, u ∉ Z → u ≠ v.1 ∧ ¬ Γ.Adj u v.1 := by
    intro v hv_cut u huZ
    have huV' : u ∈ V' := hnotZ_V' u huZ
    rw [hZ_unfold] at huZ
    refine ⟨fun h => huZ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v, hv_cut, Finset.mem_filter.mpr ⟨huV', Or.inl h⟩⟩)),
      fun h => huZ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v, hv_cut, Finset.mem_filter.mpr ⟨huV', Or.inr h⟩⟩))⟩
  -- Case 1: some `v ∈ R_cut` contains a vertex `u₀ ∈ C` in its light cap `L(v)`
  by_cases hhit : ∃ v ∈ R_cut, ∃ u₀ ∈ C, ‖S.f0 u₀ - S.aL v.1‖ < S.ρL v.1
  · obtain ⟨v, hv_cut, u₀, hu₀C, hu₀_in⟩ := hhit
    let Lv := V'.filter (fun u => u ≠ v.1 ∧ ¬ Γ.Adj u v.1 ∧ ‖S.f0 u - S.aL v.1‖ < S.ρL v.1)
    let Rv := V'.filter (fun u => u ≠ v.1 ∧ ¬ Γ.Adj u v.1 ∧ ¬ ‖S.f0 u - S.aL v.1‖ < S.ρL v.1)
    have hcov : ∀ u : Fin n, u ∉ Z → u ∈ Lv ∨ u ∈ Rv := fun u huZ => by
      have huV' := hnotZ_V' u huZ
      obtain ⟨h1, h2⟩ := hnotZ_disj_nb v hv_cut u huZ
      by_cases hin : ‖S.f0 u - S.aL v.1‖ < S.ρL v.1
      · exact Or.inl (Finset.mem_filter.mpr ⟨huV', h1, h2, hin⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨huV', h1, h2, hin⟩)
    have hnoEdge : ∀ a ∈ Lv, ∀ b ∈ Rv, ¬ Γ.Adj a b := fun a ha b hb hab => by
      obtain ⟨haV', ha1, ha2, ha_in⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbV', hb1, hb2, hb_out⟩ := Finset.mem_filter.mp hb
      obtain ⟨_, z, hza, hzb⟩ := (hadj a b).mp hab
      have h1 := (S.side_strict v.1 v.2.1 v.2.2 a haV' ha1 ha2).1 ha_in z hza
      have h2 := (S.side_strict v.1 v.2.1 v.2.2 b hbV' hb1 hb2).2 hb_out z hzb
      linarith only [h1, h2]
    have hC_sub_L : C ⊆ Lv := by
      rcases compVerts_subset_of_noEdge Γ Z Lv Rv hcov hnoEdge comp with hsub | hsub
      · exact hsub
      · exfalso; exact (Finset.mem_filter.mp (hsub hu₀C)).2.2.2 hu₀_in
    have hlt_v : ∑ u ∈ Lv, μ u < 1 / 3 := by
      refine (Finset.sum_congr ?_ fun _ _ => rfl).trans_lt (S.light_mass_lt v.1 v.2.1 v.2.2)
      ext u; simp only [Lv, Finset.mem_filter]
    have hle : μ.measure C ≤ ∑ u ∈ Lv, μ u :=
      Finset.sum_le_sum_of_subset_of_nonneg hC_sub_L fun _ _ _ => le_of_lt (μ.pos _)
    linarith only [hle, hlt_v]
  -- Case 2: NO `v ∈ R_cut` contains any vertex of `C` in `L(v)`
  push Not at hhit
  let Bad := V'.filter (fun u => ∃ v ∈ R_cut, u ≠ v.1 ∧ ¬ Γ.Adj u v.1 ∧
    ‖S.f0 u - S.aL v.1‖ < S.ρL v.1)
  have hcap_sign : ∀ (a : EuclideanSpace ℝ (Fin (d + 1))) (ρ : ℝ),
      0 < ρ → 2 * ρ * ‖g‖ < |⟪g, a⟫| →
      (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q - a‖ ≤ ρ →
        (0 < ⟪g, a⟫ → 0 < ⟪g, q⟫) ∧ (⟪g, a⟫ < 0 → ⟪g, q⟫ < 0)) := by
    intro a ρ hρ hgt q hqa
    have hcs : |⟪g, q - a⟫| ≤ ρ * ‖g‖ := by
      calc |⟪g, q - a⟫| ≤ ‖g‖ * ‖q - a‖ := abs_real_inner_le_norm g (q - a)
        _ ≤ ‖g‖ * ρ := mul_le_mul_of_nonneg_left hqa (norm_nonneg g)
        _ = ρ * ‖g‖ := mul_comm _ _
    have hdiff : ⟪g, q⟫ - ⟪g, a⟫ = ⟪g, q - a⟫ := by rw [inner_sub_right]
    have habs : |⟪g, q⟫ - ⟪g, a⟫| ≤ ρ * ‖g‖ := hdiff ▸ hcs
    have hρg : 0 ≤ ρ * ‖g‖ := mul_nonneg (le_of_lt hρ) (norm_nonneg g)
    constructor
    · intro hpos; rw [abs_of_pos hpos] at hgt
      linarith only [(abs_le.mp habs).1, hgt, hρg]
    · intro hneg; rw [abs_of_neg hneg] at hgt
      linarith only [(abs_le.mp habs).2, hgt, hρg]
  have hobj_sign : ∀ u : Fin n, u ∉ Z → u ∉ Bad →
      (0 < ⟪g, S.f0 u⟫ ∧ ∀ z ∈ mixedObj (isBall u) (c u) (r u),
        0 < ⟪g, mobiusMap S.x (stereoProj z)⟫) ∨
      (⟪g, S.f0 u⟫ < 0 ∧ ∀ z ∈ mixedObj (isBall u) (c u) (r u),
        ⟪g, mobiusMap S.x (stereoProj z)⟫ < 0) := by
    intro u huZ huBad
    have huV' : u ∈ V' := hnotZ_V' u huZ
    have hf0_in : ‖S.f0 u - S.aL u‖ ≤ S.ρL u := by
      rw [S.f0_eq u]; refine S.obj_subset_closedCap u (S.p u) ?_
      cases hb : isBall u
      · simp only [mixedObj, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere]; exact S.p_sphere u
      · simp only [mixedObj, ↓reduceIte, Metric.mem_closedBall]; exact le_of_eq (S.p_sphere u)
    have hfrom_uncut : ∀ (a : EuclideanSpace ℝ (Fin (d + 1))) (ρ : ℝ),
        0 < ρ → 2 * ρ * ‖g‖ < |⟪g, a⟫| →
        ‖S.f0 u - a‖ ≤ ρ →
        (∀ z ∈ mixedObj (isBall u) (c u) (r u), ‖mobiusMap S.x (stereoProj z) - a‖ ≤ ρ) →
        (0 < ⟪g, S.f0 u⟫ ∧ ∀ z ∈ mixedObj (isBall u) (c u) (r u),
          0 < ⟪g, mobiusMap S.x (stereoProj z)⟫) ∨
        (⟪g, S.f0 u⟫ < 0 ∧ ∀ z ∈ mixedObj (isBall u) (c u) (r u),
          ⟪g, mobiusMap S.x (stereoProj z)⟫ < 0) := by
      intro a ρ hρ hgt hf0a hza
      have hne : ⟪g, a⟫ ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hgt
        have hnn : 0 ≤ 2 * ρ * ‖g‖ :=
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hρ)) (norm_nonneg g)
        linarith only [hgt, hnn]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact Or.inr ⟨(hcap_sign a ρ hρ hgt (S.f0 u) hf0a).2 hneg,
          fun z hz => (hcap_sign a ρ hρ hgt _ (hza z hz)).2 hneg⟩
      · exact Or.inl ⟨(hcap_sign a ρ hρ hgt (S.f0 u) hf0a).1 hpos,
          fun z hz => (hcap_sign a ρ hρ hgt _ (hza z hz)).1 hpos⟩
    by_cases hbu : isBall u = true
    · have hncut : 2 * S.ρL u * ‖g‖ < |⟪g, S.aL u⟫| := by
        by_contra hle; push Not at hle
        rw [hZ_unfold] at huZ
        exact huZ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨huV', hbu, hle⟩))))
      exact hfrom_uncut (S.aL u) (S.ρL u) (S.ρL_pos u) hncut hf0_in (S.obj_subset_closedCap u)
    · have hbuf : isBall u = false := Bool.eq_false_iff.mpr hbu
      let up : P := ⟨u, huV', hbuf⟩
      by_cases hop : greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω up
      · have hncut : 2 * S.ρL u * ‖g‖ < |⟪g, S.aL u⟫| := by
          by_contra hle; push Not at hle
          rw [hZ_unfold] at huZ
          exact huZ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨up, Finset.mem_filter.mpr ⟨Finset.mem_univ up, hop, hle⟩, rfl⟩)))
        exact hfrom_uncut (S.aL u) (S.ρL u) (S.ρL_pos u) hncut hf0_in (S.obj_subset_closedCap u)
      · unfold greedyOpen at hop; push Not at hop
        obtain ⟨v, hvu, hv_true⟩ := hop
        have hvR : greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true :=
          Bool.eq_true_of_not_eq_false hv_true
        have hf0_v : ‖S.f0 u - S.aL v.1‖ < S.ρL v.1 :=
          (S.ltCap_def v up).mp hvu (S.f0 u) (S.f0_norm u) hf0_in
        have hncut : 2 * S.ρL v.1 * ‖g‖ < |⟪g, S.aL v.1⟫| := by
          by_contra hle; push Not at hle
          have hv_in_Rcut : v ∈ R_cut := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvR, hle⟩
          obtain ⟨h1, h2⟩ := hnotZ_disj_nb v hv_in_Rcut u huZ
          exact huBad (Finset.mem_filter.mpr ⟨huV', v, hv_in_Rcut, h1, h2, hf0_v⟩)
        refine hfrom_uncut (S.aL v.1) (S.ρL v.1) (S.ρL_pos v.1) hncut (le_of_lt hf0_v)
          (fun z hz => le_of_lt ((S.ltCap_def v up).mp hvu (mobiusMap S.x (stereoProj z))
            (mobiusMap_norm_eq_one S.x_norm_lt (stereoProj_norm_eq_one z))
            (S.obj_subset_closedCap u z hz)))
  let A := (V' \ Z).filter (fun u => u ∉ Bad ∧ 0 < ⟪g, S.f0 u⟫)
  let B := (V' \ Z).filter (fun u => u ∈ Bad ∨ ⟪g, S.f0 u⟫ < 0)
  have hcov_AB : ∀ u : Fin n, u ∉ Z → u ∈ A ∨ u ∈ B := fun u huZ => by
    have hu_sdiff : u ∈ V' \ Z := Finset.mem_sdiff.mpr ⟨hnotZ_V' u huZ, huZ⟩
    by_cases hbad : u ∈ Bad
    · exact Or.inr (Finset.mem_filter.mpr ⟨hu_sdiff, Or.inl hbad⟩)
    · rcases hobj_sign u huZ hbad with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hu_sdiff, hbad, hpos⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hu_sdiff, Or.inr hneg⟩)
  have hnoEdge_AB : ∀ a ∈ A, ∀ b ∈ B, ¬ Γ.Adj a b := fun a ha b hb hab => by
    obtain ⟨ha_sd, ha_nbad, ha_pos⟩ := Finset.mem_filter.mp ha
    obtain ⟨haV', haZ⟩ := Finset.mem_sdiff.mp ha_sd
    obtain ⟨hb_sd, hb_cond⟩ := Finset.mem_filter.mp hb
    obtain ⟨hbV', hbZ⟩ := Finset.mem_sdiff.mp hb_sd
    obtain ⟨_, z, hza, hzb⟩ := (hadj a b).mp hab
    by_cases hbbad : b ∈ Bad
    · obtain ⟨_, v, hv_cut, hb1, hb2, hb_in⟩ := Finset.mem_filter.mp hbbad
      obtain ⟨ha1, ha2⟩ := hnotZ_disj_nb v hv_cut a haZ
      have ha_out : ¬ ‖S.f0 a - S.aL v.1‖ < S.ρL v.1 := fun hin =>
        ha_nbad (Finset.mem_filter.mpr ⟨haV', v, hv_cut, ha1, ha2, hin⟩)
      have h1 := (S.side_strict v.1 v.2.1 v.2.2 b hbV' hb1 hb2).1 hb_in z hzb
      have h2 := (S.side_strict v.1 v.2.1 v.2.2 a haV' ha1 ha2).2 ha_out z hza
      linarith only [h1, h2]
    · have hb_neg : ⟪g, S.f0 b⟫ < 0 := hb_cond.elim (fun h => absurd h hbbad) id
      rcases hobj_sign a haZ ha_nbad with ⟨_, ha_z⟩ | ⟨ha_neg, _⟩
      · rcases hobj_sign b hbZ hbbad with ⟨hb_pos, _⟩ | ⟨_, hb_z⟩
        · linarith only [hb_pos, hb_neg]
        · linarith only [ha_z z hza, hb_z z hzb]
      · linarith only [ha_pos, ha_neg]
  let Hp := V'.filter (fun u => 0 < ⟪g, S.f0 u⟫)
  let Hm := V'.filter (fun u => ⟪g, S.f0 u⟫ < 0)
  have hC_sub : C ⊆ Hp ∨ C ⊆ Hm := by
    rcases compVerts_subset_of_noEdge Γ Z A B hcov_AB hnoEdge_AB comp with hsub | hsub
    · left; intro u huC
      obtain ⟨hu_sd, _, hpos⟩ := Finset.mem_filter.mp (hsub huC)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu_sd).1, hpos⟩
    · right; intro u huC
      obtain ⟨hu_sd, hcond⟩ := Finset.mem_filter.mp (hsub huC)
      have hu_nbad : u ∉ Bad := fun hbad => by
        obtain ⟨_, v, hv_cut, _, _, hin⟩ := Finset.mem_filter.mp hbad
        exact not_lt_of_ge (hhit v hv_cut u huC) hin
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu_sd).1,
        hcond.elim (fun h => absurd h hu_nbad) id⟩
  set M' : ℝ := ∑ u ∈ V', μ u
  have hM'_pos : 0 < M' := by linarith only [hV'_mass]
  have hM'_le1 : M' ≤ 1 := μ.measure_le_one V'
  have hdisj_pm : Disjoint Hp Hm := by
    rw [Finset.disjoint_left]; intro u h1 h2
    linarith only [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hsub_pm : Hp ∪ Hm ⊆ V' :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_pm_le : (∑ u ∈ Hp, μ u) / M' + (∑ u ∈ Hm, μ u) / M' ≤ 1 := by
    rw [← add_div, ← Finset.sum_union hdisj_pm, div_le_one hM'_pos]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_pm fun _ _ _ => le_of_lt (μ.pos _)
  have hp_nn : 0 ≤ (∑ u ∈ Hp, μ u) / M' :=
    div_nonneg (Finset.sum_nonneg fun _ _ => le_of_lt (μ.pos _)) (le_of_lt hM'_pos)
  have hm_nn : 0 ≤ (∑ u ∈ Hm, μ u) / M' :=
    div_nonneg (Finset.sum_nonneg fun _ _ => le_of_lt (μ.pos _)) (le_of_lt hM'_pos)
  have hHp_le : (∑ u ∈ Hp, μ u) / M' ≤ 13 / 14 := by
    nlinarith only [hbal_g, hsum_pm_le, hp_nn, hm_nn]
  have hHm_le : (∑ u ∈ Hm, μ u) / M' ≤ 13 / 14 := by
    nlinarith only [hbal_g, hsum_pm_le, hp_nn, hm_nn]
  rcases hC_sub with hsub | hsub
  · have h1 : μ.measure C ≤ ∑ u ∈ Hp, μ u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (μ.pos _)
    have h2 : ∑ u ∈ Hp, μ u ≤ (13 / 14) * M' := (div_le_iff₀ hM'_pos).mp hHp_le
    linarith only [h1, h2, hM'_le1]
  · have h1 : μ.measure C ≤ ∑ u ∈ Hm, μ u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (μ.pos _)
    have h2 : ∑ u ∈ Hm, μ u ≤ (13 / 14) * M' := (div_le_iff₀ hM'_pos).mp hHm_le
    linarith only [h1, h2, hM'_le1]

open Classical in
/-- Single-step unconditional `(13 / 14)`-component separator for ANY `d ≥ 2` mixed ball–sphere
graph (ZERO nesting height `L`, ZERO ply, ZERO hidden `d`-dependent constants):
size `≤ 8192 * √d * (∑ v, (deg Γ v + 1))^(1/d) * n^(1 - 2/d)`. -/
private theorem exists_unconditional_mixed_step_sep {d n : ℕ} (hd : 2 ≤ d)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    (hmix : IsMixedBallSphereGraph d Γ) :
    HasComponentSeparator Γ μ
      (8192 * Real.sqrt (d : ℝ) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
        (n : ℝ) ^ (1 - (2 : ℝ) / d))
      (13 / 14) := by
  obtain ⟨_, isBall, c, r, hr, hadj⟩ := hmix
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : 0 < n := μ.pos_n
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd1)
  set D : ℝ := ∑ v : Fin n, ((deg Γ v : ℝ) + 1)
  have hD_ge_n : (n : ℝ) ≤ D := by
    calc (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
      _ ≤ D := Finset.sum_le_sum fun v _ => by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ v)]
  have hD_le_n2 : D ≤ (n : ℝ) ^ 2 := by
    calc D ≤ ∑ _v : Fin n, (n : ℝ) := Finset.sum_le_sum fun v _ => by
          have hlt : deg Γ v < n := by
            unfold deg
            have hss : Finset.univ.filter (fun w => Γ.Adj v w) ⊆ Finset.univ.erase v := by
              intro w hw
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
              intro h; subst h; exact Γ.loopless.irrefl w (Finset.mem_filter.mp hw).2
            have h1 := Finset.card_le_card hss
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin] at h1; omega
          exact_mod_cast (by omega : deg Γ v + 1 ≤ n)
      _ = (n : ℝ) ^ 2 := by simp [sq]
  have hD_pos : 0 < D := lt_of_lt_of_le hn_rpos hD_ge_n
  set s : ℝ := D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_ge1 : 1 ≤ s := by
    have h1 : (n : ℝ) ^ ((1 : ℝ) / d) ≤ D ^ ((1 : ℝ) / d) :=
      Real.rpow_le_rpow (le_of_lt hn_rpos) hD_ge_n (by positivity)
    have h2 : (n : ℝ) ^ (1 - (1 : ℝ) / d) ≤ s := by
      dsimp only [s]
      calc (n : ℝ) ^ (1 - (1 : ℝ) / d)
          = (n : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
            rw [← Real.rpow_add hn_rpos]; congr 1; ring
        _ ≤ D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hn_rpos) _)
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (1 : ℝ) / d) :=
      Real.one_le_rpow (by exact_mod_cast hn_pos)
        (sub_nonneg.mpr ((div_le_one hd_pos).mpr (by exact_mod_cast hd1)))
    exact h3.trans h2
  have hB_eq : 8192 * Real.sqrt (d : ℝ) * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) =
      8192 * Real.sqrt (d : ℝ) * s := by dsimp only [s]; ring
  rw [hB_eq]
  -- Easy Case 0: some vertex has `μ v₀ ≥ 1 / 3`
  by_cases hheavy : ∃ v₀ : Fin n, 1 / 3 ≤ μ v₀
  · obtain ⟨v₀, hv₀⟩ := hheavy
    refine ⟨{v₀}, ?_, fun comp => ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]; nlinarith
    · have hsub : compVerts Γ {v₀} comp ⊆ ({v₀} : Finset (Fin n))ᶜ := fun u hu =>
        Finset.mem_compl.mpr (Finset.mem_filter.mp hu).2.1
      have hle : μ.measure (compVerts Γ {v₀} comp) ≤ μ.measure ({v₀} : Finset (Fin n))ᶜ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (μ.pos _)
      rw [μ.measure_compl {v₀}] at hle
      have hm : μ.measure {v₀} = μ v₀ := by simp [ProbMeasure.measure]
      linarith
  push Not at hheavy
  -- Set degree threshold `Δ := D / s` (note `Δ ≤ s` since `D ≤ n^2` and `d ≥ 2`)
  set Δ : ℝ := D / s
  have hΔ_pos : 0 < Δ := div_pos hD_pos hs_pos
  have hΔ_le_s : Δ ≤ s := by
    dsimp only [Δ]; rw [div_le_iff₀ hs_pos]
    have hpow : D ^ (1 - (2 : ℝ) / d) ≤ ((n : ℝ) ^ 2) ^ (1 - (2 : ℝ) / d) :=
      Real.rpow_le_rpow (le_of_lt hD_pos) hD_le_n2
        (sub_nonneg.mpr ((div_le_one hd_pos).mpr (by exact_mod_cast hd)))
    have hD_split : D = D ^ ((2 : ℝ) / d) * D ^ (1 - (2 : ℝ) / d) := by
      rw [← Real.rpow_add hD_pos]; ring_nf; rw [Real.rpow_one]
    have hs2 : s * s = D ^ ((2 : ℝ) / d) * ((n : ℝ) ^ 2) ^ (1 - (2 : ℝ) / d) := by
      dsimp only [s]
      have h1 : D ^ ((1 : ℝ) / d) * D ^ ((1 : ℝ) / d) = D ^ ((2 : ℝ) / d) := by
        rw [← Real.rpow_add hD_pos]; congr 1; ring
      have h2 : (n : ℝ) ^ (1 - (2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) =
          ((n : ℝ) ^ 2) ^ (1 - (2 : ℝ) / d) := by
        rw [← Real.rpow_add hn_rpos, ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_mul (le_of_lt hn_rpos), Nat.cast_ofNat]
        congr 1; ring
      calc D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
            (D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d))
          = (D ^ ((1 : ℝ) / d) * D ^ ((1 : ℝ) / d)) *
            ((n : ℝ) ^ (1 - (2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)) := by ring
        _ = D ^ ((2 : ℝ) / d) * ((n : ℝ) ^ 2) ^ (1 - (2 : ℝ) / d) := by rw [h1, h2]
    rw [hs2]
    conv_lhs => rw [hD_split]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (le_of_lt hD_pos) _)
  let V' : Finset (Fin n) := Finset.univ.filter (fun u => ((deg Γ u : ℝ) + 1) ≤ Δ)
  have hVhi_card : (V'ᶜ.card : ℝ) ≤ s := by
    have hsum : (V'ᶜ.card : ℝ) * Δ ≤ D := by
      calc (V'ᶜ.card : ℝ) * Δ
          = ∑ _u ∈ V'ᶜ, Δ := by simp
        _ ≤ ∑ u ∈ V'ᶜ, ((deg Γ u : ℝ) + 1) := Finset.sum_le_sum fun u hu => by
            have hnot : ¬ ((deg Γ u : ℝ) + 1 ≤ Δ) := by
              intro h; exact (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
            linarith
        _ ≤ D := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    have h1 : (V'ᶜ.card : ℝ) ≤ D / Δ := (le_div_iff₀ hΔ_pos).mpr hsum
    have h2 : D / Δ = s := by dsimp only [Δ]; field_simp [ne_of_gt hD_pos, ne_of_gt hs_pos]
    linarith
  -- Easy Case 1: `μ(V') ≤ 2 / 3` → take `Z = V'ᶜ`!
  by_cases hV'_small : ∑ u ∈ V', μ u ≤ 2 / 3
  · refine ⟨V'ᶜ, by nlinarith, fun comp => ?_⟩
    have hsub : compVerts Γ V'ᶜ comp ⊆ V' := fun u hu => by
      have := (Finset.mem_filter.mp hu).2.1
      rwa [Finset.mem_compl, not_not] at this
    have hle : μ.measure (compVerts Γ V'ᶜ comp) ≤ ∑ u ∈ V', μ u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (μ.pos _)
    linarith
  push Not at hV'_small
  -- Easy Case 2: some sphere `v₀ ∈ V'` is `2/3`-balanced on `V'` → take `Z = V'ᶜ ∪ N_{V'}[v₀]`!
  by_cases hbal_sph : ∃ v₀ ∈ V', isBall v₀ = false ∧
      (∑ u ∈ V'.filter (fun u => u ≠ v₀ ∧ ¬ Γ.Adj u v₀ ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v₀) < r v₀), μ u ≤ 2 / 3) ∧
      (∑ u ∈ V'.filter (fun u => u ≠ v₀ ∧ ¬ Γ.Adj u v₀ ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), r v₀ < dist z (c v₀)), μ u ≤ 2 / 3)
  · obtain ⟨v₀, hv₀V', hv₀_sph, hIn_le, hOut_le⟩ := hbal_sph
    let Nv₀ : Finset (Fin n) := V'.filter (fun u => u = v₀ ∨ Γ.Adj u v₀)
    let Z : Finset (Fin n) := V'ᶜ ∪ Nv₀
    let InS : Finset (Fin n) := V'.filter (fun u => u ≠ v₀ ∧ ¬ Γ.Adj u v₀ ∧
      ∃ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v₀) < r v₀)
    let OutS : Finset (Fin n) := V'.filter (fun u => u ≠ v₀ ∧ ¬ Γ.Adj u v₀ ∧
      ∃ z ∈ mixedObj (isBall u) (c u) (r u), r v₀ < dist z (c v₀))
    have hNv₀_card : (Nv₀.card : ℝ) ≤ Δ := by
      have hsub : Nv₀ ⊆ insert v₀ (Finset.univ.filter (fun u => Γ.Adj v₀ u)) := by
        intro u hu
        obtain ⟨_, h1 | h2⟩ := Finset.mem_filter.mp hu
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2.symm⟩))
      have hc : Nv₀.card ≤ deg Γ v₀ + 1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      exact (Nat.cast_le.mpr hc).trans (by simpa using (Finset.mem_filter.mp hv₀V').2)
    have hZ_card : (Z.card : ℝ) ≤ 8192 * Real.sqrt (d : ℝ) * s := by
      have h1 : (Z.card : ℝ) ≤ (V'ᶜ.card : ℝ) + (Nv₀.card : ℝ) := by
        exact_mod_cast Finset.card_union_le V'ᶜ Nv₀
      nlinarith
    have hcov : ∀ u : Fin n, u ∉ Z → u ∈ InS ∨ u ∈ OutS := by
      intro u huZ
      have huV' : u ∈ V' := by
        by_contra hn; exact huZ (Finset.mem_union_left _ (Finset.mem_compl.mpr hn))
      have huv : u ≠ v₀ := fun h =>
        huZ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV', Or.inl h⟩))
      have hnadj : ¬ Γ.Adj u v₀ := fun h =>
        huZ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV', Or.inr h⟩))
      let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      let z0 : EuclideanSpace ℝ (Fin d) := c u + r u • e0
      have hz0_dist : dist z0 (c u) = r u := by
        rw [dist_eq_norm, show z0 - c u = r u • e0 by dsimp only [z0]; abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos (hr u)]
        simp [e0]
      have hz0_mem : z0 ∈ mixedObj (isBall u) (c u) (r u) := by
        cases hb : isBall u
        · simp only [mixedObj, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere]; exact hz0_dist
        · simp only [mixedObj, ↓reduceIte, Metric.mem_closedBall]; exact le_of_eq hz0_dist
      have hdisj : (mixedObj (isBall u) (c u) (r u) ∩ Metric.sphere (c v₀) (r v₀)).Nonempty → False :=
        fun hne => hnadj ((hadj u v₀).mpr ⟨huv, by simpa [mixedObj, hv₀_sph] using hne⟩)
      rcases lt_or_gt_of_ne
          (mixedObj_side_of_disjoint_sphere hd (hr u) (hr v₀) hz0_mem hdisj).1 with hlt | hgt
      · exact Or.inl (Finset.mem_filter.mpr ⟨huV', huv, hnadj, z0, hz0_mem, hlt⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨huV', huv, hnadj, z0, hz0_mem, hgt⟩)
    have hnoEdge : ∀ u ∈ InS, ∀ w ∈ OutS, ¬ Γ.Adj u w := by
      intro u hu w hw hadjuw
      obtain ⟨_, huv, hnadj_u, z1, hz1, hlt⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hwv, hnadj_w, z2, hz2, hgt⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, z, hzu, hzw⟩ := (hadj u w).mp hadjuw
      have hdu : (mixedObj (isBall u) (c u) (r u) ∩ Metric.sphere (c v₀) (r v₀)).Nonempty → False :=
        fun hne => hnadj_u ((hadj u v₀).mpr ⟨huv, by simpa [mixedObj, hv₀_sph] using hne⟩)
      have hdw : (mixedObj (isBall w) (c w) (r w) ∩ Metric.sphere (c v₀) (r v₀)).Nonempty → False :=
        fun hne => hnadj_w ((hadj w v₀).mpr ⟨hwv, by simpa [mixedObj, hv₀_sph] using hne⟩)
      have h1 := (mixedObj_side_of_disjoint_sphere hd (hr u) (hr v₀) hz1 hdu).2.1 hlt z hzu
      have h2 := (mixedObj_side_of_disjoint_sphere hd (hr w) (hr v₀) hz2 hdw).2.2 hgt z hzw
      linarith
    refine ⟨Z, hZ_card, fun comp => ?_⟩
    rcases compVerts_subset_of_noEdge Γ Z InS OutS hcov hnoEdge comp with hsub | hsub
    · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (μ.pos _)).trans
        (by linarith)
    · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (μ.pos _)).trans
        (by linarith)
  -- Main Case: construct `LightCapSetup` and apply Gaussian + greedy-antichain step!
  have hno_bal : ∀ v ∈ V', isBall v = false →
      2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v) < r v), μ u ∨
      2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), r v < dist z (c v)), μ u := by
    intro v hv hvs
    by_contra hnot; push Not at hnot
    exact hbal_sph ⟨v, hv, hvs, hnot.1, hnot.2⟩
  obtain ⟨S⟩ := exists_lightCapSetup hd hr hadj hV'_small (fun i _ => hheavy i) hno_bal
  let P := {v : Fin n // v ∈ V' ∧ isBall v = false}
  let degV' : Fin n → ℝ := fun u => ((V'.filter (fun w => Γ.Adj u w)).card : ℝ) + 1
  have hdegV'_le : ∀ u : Fin n, degV' u ≤ (deg Γ u : ℝ) + 1 := fun u => by
    dsimp only [degV', deg]
    have hsub : V'.filter (fun w => Γ.Adj u w) ⊆ Finset.univ.filter (fun w => Γ.Adj u w) :=
      Finset.filter_subset_filter _ (Finset.subset_univ V')
    exact_mod_cast Nat.add_le_add_right (Finset.card_le_card hsub) 1
  have hsum_ball : ∑ u ∈ V'.filter (fun u => isBall u = true), S.ρL u ≤ 128 * s := by
    let Vball := V'.filter (fun u => isBall u = true)
    have h1 := holder_threeTerm_d2_rad hd Vball
      (f := fun _ => (1 : ℝ)) (a := degV') (ρ := S.ρL) (D := D) (n := n)
      (fun _ _ => by norm_num) (fun _ _ => le_rfl)
      (fun _ _ => by dsimp only [degV']; positivity)
      (fun u _ => le_of_lt (S.ρL_pos u)) hD_pos hn_pos
      ((Finset.sum_le_sum fun u _ => hdegV'_le u).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity))
      (by simpa [Fintype.card_fin] using Finset.card_le_univ Vball)
      (by
        have hrew : ∑ u ∈ Vball, 1 / degV' u * 1 * (S.ρL u) ^ d =
            ∑ u ∈ Vball, (1 / degV' u) * (S.ρL u) ^ d := by
          apply Finset.sum_congr rfl; intro u _; ring
        rw [hrew]
        exact S.ball_pack.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) d]))
    simpa [s, mul_assoc] using h1
  let prob : P → ℝ := fun v => 1 / degV' v.1
  let qOpen : P → ℝ := fun v =>
    ∑ ω : P → Bool, bernoulliWeight prob ω *
      (if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v then 1 else 0)
  have hp0 : ∀ v : P, 0 ≤ prob v := fun v => by dsimp only [prob, degV']; positivity
  have hp1 : ∀ v : P, prob v ≤ 1 := fun v =>
    (div_le_one (by dsimp only [degV']; positivity)).mpr
      (by dsimp only [degV']; linarith [Nat.cast_nonneg (α := ℝ) (V'.filter (fun w => Γ.Adj v.1 w)).card])
  have hsum_sph : ∑ v : P, qOpen v * S.ρL v.1 ≤ 128 * s := by
    have hpack := S.sphere_antichain_pack hp0 hp1 (fun _ => le_rfl)
    have h1 := holder_threeTerm_d2_rad hd (Finset.univ : Finset P)
      (f := qOpen) (a := fun v : P => degV' v.1) (ρ := fun v : P => S.ρL v.1) (D := D) (n := n)
      (fun v _ => Finset.sum_nonneg fun ω _ =>
        mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (by split_ifs <;> norm_num))
      (fun v _ => by
        calc qOpen v ≤ ∑ ω : P → Bool, bernoulliWeight prob ω * 1 :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                (by split_ifs <;> norm_num) (bernoulliWeight_nonneg hp0 hp1 ω)
          _ = 1 := by simp [sum_bernoulliWeight_eq_one prob])
      (fun v _ => by dsimp only [degV']; positivity)
      (fun v _ => le_of_lt (S.ρL_pos v.1)) hD_pos hn_pos
      (by
        calc ∑ v : P, degV' v.1
            ≤ ∑ v : P, ((deg Γ v.1 : ℝ) + 1) := Finset.sum_le_sum fun v _ => hdegV'_le v.1
          _ = ∑ u ∈ (Finset.univ : Finset P).image Subtype.val, ((deg Γ u : ℝ) + 1) :=
              (Finset.sum_image (f := fun u : Fin n => ((deg Γ u : ℝ) + 1))
                (fun _ _ _ _ h => Subtype.ext h)).symm
          _ ≤ D := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
      (by
        have h := Fintype.card_le_of_injective (Subtype.val : P → Fin n) Subtype.val_injective
        simpa [Fintype.card_fin] using h)
      hpack
    simpa [s, mul_assoc] using h1
  obtain ⟨g, ω, hbal_g, hZ_card⟩ :=
    gaussian_step_pick_good hd hV'_small S hs_pos hVhi_card hsum_ball hsum_sph
  exact ⟨uncondStepSep S g ω, hZ_card, fun comp =>
    uncondStepSep_comp_le hadj hV'_small S g ω hbal_g (uncondStepSep S g ω) rfl comp⟩

/-- **Unconditional OPTIMAL `2/3`-component separator for arbitrary mixed ball–sphere graphs
in ALL dimensions `d ≥ 2` (ZERO nesting height `L`, ZERO ply, ZERO hidden `d`-constants!)**:
iterating the single-step `(13/14)`-separator at most `6` times (`(13/14)^6 < 2/3`) via induced
subgraphs `Γ.comap ι_C` yields
`HasComponentSeparator Γ μ (49152 * √d * (∑ v, (deg Γ v + 1))^(1/d) * n^(1 - 2/d)) (2 / 3)`. -/
theorem mixedBallSphere_unconditional_hasComponentSeparator_optimal {d n : ℕ} (hd : 2 ≤ d)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    (hmix : IsMixedBallSphereGraph d Γ) :
    HasComponentSeparator Γ μ
      (49152 * Real.sqrt (d : ℝ) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
        (n : ℝ) ^ (1 - (2 : ℝ) / d))
      (2 / 3) := by
  classical
  set B : ℝ := 8192 * Real.sqrt (d : ℝ) *
    (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
    (n : ℝ) ^ (1 - (2 : ℝ) / d)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hD_nn : 0 ≤ ∑ v : Fin n, ((deg Γ v : ℝ) + 1) :=
      Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hiter : ∀ t : ℕ,
      HasComponentSeparator Γ μ ((t : ℝ) * B) (max (2 / 3 : ℝ) ((13 / 14 : ℝ) ^ t)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨∅, by simp, fun comp => ?_⟩
      simpa using (μ.measure_le_one (compVerts Γ ∅ comp)).trans (le_max_right (2 / 3 : ℝ) 1)
    | succ t ih =>
      obtain ⟨Zt, hZt_card, hZt_comp⟩ := ih
      by_cases hall : ∀ c, μ.measure (compVerts Γ Zt c) ≤ 2 / 3
      · refine ⟨Zt, ?_, fun c => (hall c).trans (le_max_left _ _)⟩
        calc (Zt.card : ℝ) ≤ (t : ℝ) * B := hZt_card
          _ ≤ ((t + 1 : ℕ) : ℝ) * B := by push_cast; linarith
      · push Not at hall
        obtain ⟨c0, hc0_heavy⟩ := hall
        let C := compVerts Γ Zt c0
        have hC_pos : 0 < μ.measure C := by linarith
        have hC_le : μ.measure C ≤ (13 / 14 : ℝ) ^ t := by
          have h := hZt_comp c0
          rcases max_cases (2 / 3 : ℝ) ((13 / 14 : ℝ) ^ t) with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · rw [hmax] at h; linarith
          · rwa [hmax] at h
        let eC : Fin C.card ≃ {v : Fin n // v ∈ C} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
        let ι : Fin C.card ↪ Fin n :=
          ⟨fun i => (eC i).1, fun _ _ h => eC.injective (Subtype.ext h)⟩
        have hι_range : ∀ v : Fin n, v ∈ C ↔ ∃ i : Fin C.card, ι i = v := fun v =>
          ⟨fun hv => ⟨eC.symm ⟨v, hv⟩, by simp [ι]⟩, fun ⟨i, hi⟩ => hi ▸ (eC i).2⟩
        let μC : ProbMeasure C.card :=
          { weight := fun i => μ (ι i) / μ.measure C
            pos := fun i => div_pos (μ.pos (ι i)) hC_pos
            sum_eq_one := by
              rw [← Finset.sum_div]
              have hmap : Finset.univ.map ι = C := by
                ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and]
                exact (hι_range v).symm
              have hsum : ∑ i : Fin C.card, μ (ι i) = μ.measure C := by
                rw [← Finset.sum_map Finset.univ ι (fun v => μ v), hmap]; rfl
              rw [hsum, div_self (ne_of_gt hC_pos)] }
        obtain ⟨Z_C, hZ_C_card, hZ_C_comp⟩ :=
          exists_unconditional_mixed_step_sep hd (Γ.comap ι) μC (hmix.comap ι)
        have hZ_C_le_B : (Z_C.card : ℝ) ≤ B := by
          have hDC_le : ∑ i : Fin C.card, ((deg (Γ.comap ι) i : ℝ) + 1) ≤
              ∑ v : Fin n, ((deg Γ v : ℝ) + 1) :=
            (sum_deg_comap_le Γ C ι hι_range).trans
              (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
          have hk_le : (C.card : ℝ) ≤ (n : ℝ) := by
            have : C.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ C
            exact_mod_cast this
          have hDC_nn : 0 ≤ ∑ i : Fin C.card, ((deg (Γ.comap ι) i : ℝ) + 1) :=
            Finset.sum_nonneg fun _ _ => by positivity
          exact hZ_C_card.trans (ball_sep_bound_mono hd (by positivity) hDC_nn hDC_le
            (Nat.cast_nonneg _) hk_le)
        let Znext : Finset (Fin n) := Zt ∪ Z_C.map ι
        have hZnext_card : (Znext.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * B := by
          have h1 : (Znext.card : ℝ) ≤ (Zt.card : ℝ) + (Z_C.card : ℝ) := by
            have h := Finset.card_union_le Zt (Z_C.map ι)
            rw [Finset.card_map] at h; exact_mod_cast h
          push_cast; linarith
        refine ⟨Znext, hZnext_card, fun comp => ?_⟩
        by_cases hne : (compVerts Γ Znext comp).Nonempty
        · obtain ⟨v₀, hv₀⟩ := hne
          obtain ⟨hv₀Zn, hc₀⟩ := (Finset.mem_filter.mp hv₀).2
          have hv₀Zt : v₀ ∉ Zt := fun h => hv₀Zn (Finset.mem_union_left _ h)
          let H1 := Γ.induce {v : Fin n | v ∉ Znext}
          let H0 := Γ.induce {v : Fin n | v ∉ Zt}
          let c_old := H0.connectedComponentMk ⟨v₀, hv₀Zt⟩
          have hsub_old : compVerts Γ Znext comp ⊆ compVerts Γ Zt c_old := by
            intro u hu
            obtain ⟨huZn, hcu⟩ := (Finset.mem_filter.mp hu).2
            have huZt : u ∉ Zt := fun h => huZn (Finset.mem_union_left _ h)
            have hreach1 : H1.Reachable ⟨v₀, hv₀Zn⟩ ⟨u, huZn⟩ :=
              SimpleGraph.ConnectedComponent.exact (hc₀.trans hcu.symm)
            have hwalk0 : ∀ {x y : {v : Fin n // v ∉ Znext}}, H1.Walk x y →
                H0.Reachable ⟨x.1, fun h => x.2 (Finset.mem_union_left _ h)⟩
                  ⟨y.1, fun h => y.2 (Finset.mem_union_left _ h)⟩ := by
              intro x y w
              induction w with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons a b c hab _ ih =>
                change Γ.Adj a.1 b.1 at hab
                exact (SimpleGraph.Adj.reachable (show H0.Adj
                  ⟨a.1, fun h => a.2 (Finset.mem_union_left _ h)⟩
                  ⟨b.1, fun h => b.2 (Finset.mem_union_left _ h)⟩ from hab)).trans ih
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, huZt, ?_⟩
            exact (SimpleGraph.ConnectedComponent.sound (hreach1.elim hwalk0)).symm
          by_cases hsame : c_old = c0
          · -- Inside `C`: pull back to `(Γ.comap ι) - Z_C`!
            have hsub_C : compVerts Γ Znext comp ⊆ C := by simpa [C, hsame] using hsub_old
            obtain ⟨i₀, hi₀⟩ := (hι_range v₀).mp (hsub_C hv₀)
            have hi₀Z : i₀ ∉ Z_C := fun h =>
              hv₀Zn (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i₀, h, hi₀⟩))
            let H2 := (Γ.comap ι).induce {i : Fin C.card | i ∉ Z_C}
            let c' := H2.connectedComponentMk ⟨i₀, hi₀Z⟩
            have hsub_pull : compVerts Γ Znext comp ⊆ (compVerts (Γ.comap ι) Z_C c').map ι := by
              intro u hu
              obtain ⟨huZn, hcu⟩ := (Finset.mem_filter.mp hu).2
              obtain ⟨iu, hiu⟩ := (hι_range u).mp (hsub_C hu)
              have hiuZ : iu ∉ Z_C := fun h =>
                huZn (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨iu, h, hiu⟩))
              have hreach1 : H1.Reachable ⟨v₀, hv₀Zn⟩ ⟨u, huZn⟩ :=
                SimpleGraph.ConnectedComponent.exact (hc₀.trans hcu.symm)
              have hwalk2 : ∀ {x y : {v : Fin n // v ∉ Znext}}, H1.Walk x y →
                  H1.connectedComponentMk x = comp →
                  ∀ (ix iy : {i : Fin C.card // i ∉ Z_C}), ι ix.1 = x.1 → ι iy.1 = y.1 →
                  H2.Reachable ix iy := by
                intro x y w
                induction w with
                | nil =>
                  intro _ ix iy hx hy
                  have heq : ix = iy := Subtype.ext (ι.injective (hx.trans hy.symm))
                  rw [heq]
                | @cons a b c hab w ih =>
                  intro hca ia ic ha hc
                  have hcb : H1.connectedComponentMk b = comp :=
                    (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hab)).symm.trans hca
                  have hbC : b.1 ∈ C :=
                    hsub_C (Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, b.2, hcb⟩)
                  obtain ⟨ib, hib⟩ := (hι_range b.1).mp hbC
                  have hibZ : ib ∉ Z_C := fun h =>
                    b.2 (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ib, h, hib⟩))
                  have hadj2 : H2.Adj ia ⟨ib, hibZ⟩ := by
                    change Γ.Adj (ι ia.1) (ι ib); rw [ha, hib]; exact hab
                  exact (SimpleGraph.Adj.reachable hadj2).trans
                    (ih hcb ⟨ib, hibZ⟩ ic hib hc)
              refine Finset.mem_map.mpr ⟨iu, Finset.mem_filter.mpr ⟨Finset.mem_univ iu, hiuZ, ?_⟩, hiu⟩
              exact (SimpleGraph.ConnectedComponent.sound
                (hreach1.elim fun w => hwalk2 w hc₀ ⟨i₀, hi₀Z⟩ ⟨iu, hiuZ⟩ hi₀ hiu)).symm
            have hmeas_le : μ.measure (compVerts Γ Znext comp) ≤
                μ.measure ((compVerts (Γ.comap ι) Z_C c').map ι) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_pull fun _ _ _ => le_of_lt (μ.pos _)
            have hmap_meas : μ.measure ((compVerts (Γ.comap ι) Z_C c').map ι) =
                μ.measure C * μC.measure (compVerts (Γ.comap ι) Z_C c') := by
              unfold ProbMeasure.measure
              rw [Finset.sum_map, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              change μ (ι i) = μ.measure C * (μ (ι i) / μ.measure C)
              field_simp [ne_of_gt hC_pos]
            have h1 : μ.measure (compVerts Γ Znext comp) ≤ (13 / 14 : ℝ) ^ (t + 1) := by
              rw [hmap_meas] at hmeas_le
              have h2 := hZ_C_comp c'
              have h3 : μ.measure C * μC.measure (compVerts (Γ.comap ι) Z_C c') ≤
                  (13 / 14 : ℝ) ^ t * (13 / 14 : ℝ) :=
                mul_le_mul hC_le h2
                  (Finset.sum_nonneg fun _ _ => le_of_lt (μC.pos _)) (by positivity)
              rw [pow_succ]; linarith
            exact h1.trans (le_max_right _ _)
          · -- Disjoint from `C`: mass `< 1 / 3 ≤ 2 / 3`!
            have hdisj : Disjoint (compVerts Γ Zt c_old) C := by
              rw [Finset.disjoint_left]; intro u h1 h2
              exact hsame ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
            have hsum_le1 : μ.measure (compVerts Γ Zt c_old) + μ.measure C ≤ 1 := by
              unfold ProbMeasure.measure; rw [← Finset.sum_union hdisj]
              exact μ.measure_le_one _
            have hle_old : μ.measure (compVerts Γ Znext comp) ≤ μ.measure (compVerts Γ Zt c_old) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_old fun _ _ _ => le_of_lt (μ.pos _)
            exact (show μ.measure (compVerts Γ Znext comp) ≤ 2 / 3 by linarith).trans
              (le_max_left _ _)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          unfold ProbMeasure.measure; rw [Finset.sum_empty]
          exact (by norm_num : (0 : ℝ) ≤ 2 / 3).trans (le_max_left _ _)
  obtain ⟨Z, hZ_card, hZ_comp⟩ := hiter 6
  have hmax : max (2 / 3 : ℝ) ((13 / 14 : ℝ) ^ 6) = 2 / 3 := by
    rw [max_eq_left_iff]; norm_num
  refine ⟨Z, ?_, fun c => hmax ▸ hZ_comp c⟩
  have h6B : ((6 : ℕ) : ℝ) * B =
      49152 * Real.sqrt (d : ℝ) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
        (n : ℝ) ^ (1 - (2 : ℝ) / d) := by dsimp only [B]; push_cast; ring
  rw [← h6B]; exact hZ_card

/-- **Unconditional OPTIMAL `2/3`-component separator for arbitrary hollow sphere graphs
in ALL dimensions `d ≥ 2` (ZERO nesting height `L`, ZERO ply, ZERO hidden `d`-constants!)**. -/
theorem sphereGraph_unconditional_hasComponentSeparator_optimal {d n : ℕ} (hd : 2 ≤ d)
    (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    (hsph : IsSphereGraph d Γ) :
    HasComponentSeparator Γ μ
      (49152 * Real.sqrt (d : ℝ) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
        (n : ℝ) ^ (1 - (2 : ℝ) / d))
      (2 / 3) :=
  mixedBallSphere_unconditional_hasComponentSeparator_optimal hd Γ μ hsph.isMixedBallSphereGraph

end UnconditionalOptimalMixedSep

section WordRAMUnconditionalOptimal

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-- Acceptance-to-separator guarantee for **arbitrary mixed ball–sphere graphs** in ALL
dimensions `2 ≤ d` (ZERO nesting height `L`, ZERO ply, ZERO hidden `d`-constants!):
via `mixedBallSphere_unconditional_hasComponentSeparator_optimal` +
`accepts_of_hereditary_componentSeparator`. -/
theorem accepts_mixedBallSphere_unconditional_allDim_optimal_separator
    (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d : ℕ} (hd : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hmix : IsMixedBallSphereGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let s_mix := 49152 * Real.sqrt (d : ℝ) *
      (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        10 * cutExpansionConst *
          Real.sqrt (s_mix * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        10 * cutExpansionConst *
          Real.sqrt (s_mix * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set s_mix : ℝ := 49152 * Real.sqrt (d : ℝ) *
    (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
    (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
  have hs_nn : 0 ≤ s_mix := by dsimp only [s_mix]; positivity
  refine accepts_of_hereditary_componentSeparator x y hacc hbi hm_nn hedge hπ hc hk hκ hs_nn
    (fun k ι μ => ?_)
  have hsep_k := mixedBallSphere_unconditional_hasComponentSeparator_optimal hd (Γ.comap ι) μ
    (hmix.comap ι)
  obtain ⟨hDk_le, hk_le⟩ := comap_degSum_and_card_le Γ ι hedge
  have hDk_nn : 0 ≤ ∑ i : Fin k, ((deg (Γ.comap ι) i : ℝ) + 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  exact hasComponentSeparator_mono
    (ball_sep_bound_mono hd (by positivity) hDk_nn hDk_le (Nat.cast_nonneg k) hk_le) hsep_k

/-- Near-linear word-RAM balanced vertex separator guarantee for `tDirectedSpectralCut` on
**arbitrary mixed ball–sphere graphs** in ALL dimensions `2 ≤ d` (ZERO nesting height `L`,
ZERO ply, ZERO hidden `d`-constants!). -/
theorem tDirectedSpectralCut_mixedBallSphere_unconditional_allDim_optimal_separator (a : ℕ)
    (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          let s_mix := 49152 * Real.sqrt (d : ℝ) *
            (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              10 * cutExpansionConst *
                Real.sqrt (s_mix *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              10 * cutExpansionConst *
                Real.sqrt (s_mix *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  h.mono fun x y hacc =>
    ⟨hacc, fun {_} hd {_} hbi hmix {_} hm_nn hedge hπ hc hk hκ =>
      accepts_mixedBallSphere_unconditional_allDim_optimal_separator x y hacc hd hbi hmix
        hm_nn hedge hπ hc hk hκ⟩

end WordRAMUnconditionalOptimal

end Formalgo.Algorithms.DirectedSpectralCuts.Math

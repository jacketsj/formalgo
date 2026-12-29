import Mathlib

/-!
# Generic barrier center on an affine slice (paper §2, Lemma 2.1)

This module formalizes the generic convex-optimization core behind paper
Lemma 2.1.  There are no flow-specific assumptions.

* `ι` indexes coordinates and `ρ` indexes affine equations.
* `A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)` is the constraint operator and `b : ρ → ℝ`
  its right-hand side.
* `k : ι → ℝ` are positive barrier weights.
* `G : (ι → ℝ) → ℝ` is convex, continuous on the closed nonnegative orthant,
  and differentiable on the open positive orthant with coordinate gradient
  `gG`.
* `ψ X = G X − ∑ i, k i * log (X i)` is the logarithmic barrier objective.

The feasible slice `{X ≥ 0, A X = b}` is assumed bounded and to contain a
strictly positive point.  Boundedness below of `G` on the slice follows from
continuity and compactness.

The main statements are the four consequences of paper Lemma 2.1:
`exists_unique_center`, `center_kkt`, `center_variational`, and
`center_lower`.
-/

noncomputable section

open scoped BigOperators
open Filter
open scoped Topology

namespace BlockFlow
namespace Gen
namespace AffineCenter

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-! ## Basic definitions -/

/-- The closed nonnegative orthant. -/
def nonnegOrthant (ι : Type*) : Set (ι → ℝ) :=
  {X | ∀ i, 0 ≤ X i}

/-- The open strictly positive orthant. -/
def posOrthant (ι : Type*) : Set (ι → ℝ) :=
  {X | ∀ i, 0 < X i}

/-- Nonnegative points satisfying `A X = b`. -/
def feasibleSet (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) (b : ρ → ℝ) : Set (ι → ℝ) :=
  {X | A X = b ∧ X ∈ nonnegOrthant ι}

/-- Strictly positive points satisfying `A X = b`. -/
def posFeasibleSet (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) (b : ρ → ℝ) : Set (ι → ℝ) :=
  {X | A X = b ∧ X ∈ posOrthant ι}

/-- The coordinate pairing functional `v ↦ ∑ i, g i * v i`, as a continuous
linear map on `ι → ℝ`. -/
def dotCLM (g : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, g i • ContinuousLinearMap.proj i

@[simp]
theorem dotCLM_apply (g v : ι → ℝ) : dotCLM g v = ∑ i, g i * v i := by
  simp [dotCLM]

/-- `G` has Fréchet derivative at `X` equal to the coordinate pairing with
`g`.  This is the derivative form of "gradient `g`" for the space `ι → ℝ`. -/
def HasGradient (G : (ι → ℝ) → ℝ) (g : ι → ℝ) (X : ι → ℝ) : Prop :=
  HasFDerivAt G (dotCLM g) X

/-- The transpose of a linear map `(ι → ℝ) →ₗ (ρ → ℝ)`, defined by pairing
against coordinate basis vectors.  It satisfies
`∑ i, (Aᵀ y) i * X i = ∑ r, y r * (A X) r`. -/
def transposeFun (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) (y : ρ → ℝ) : ι → ℝ := by
  classical
  exact fun i => ∑ r, y r * A (Pi.single i (1 : ℝ)) r

/-- The transpose as a linear map. -/
def transpose (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) : (ρ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := transposeFun A
  map_add' := by
    classical
    intro y y'
    funext i
    simp [transposeFun, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    classical
    intro c y
    funext i
    simp only [transposeFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- The transpose is the adjoint for the coordinate dot product. -/
-- Sketch: unfold transpose transposeFun; write A X = Σ_i X i • A (Pi.single i 1) (`LinearMap.pi_apply_eq_sum_univ` or `Finset.univ_sum_single`), expand both sums, `Finset.sum_comm`, ring.
theorem transpose_pairing (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) (y : ρ → ℝ) (X : ι → ℝ) :
    ∑ i, transpose A y i * X i = ∑ r, y r * A X r := by
  classical
  have hX : X = ∑ i, X i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hAX : A X = ∑ i, X i • A (Pi.single i (1 : ℝ)) := by
    calc
      A X = A (∑ i, X i • Pi.single i (1 : ℝ)) := congrArg A hX
      _ = ∑ i, A (X i • Pi.single i (1 : ℝ)) := by rw [map_sum]
      _ = ∑ i, X i • A (Pi.single i (1 : ℝ)) := by simp
  rw [hAX]
  simp only [transpose, transposeFun, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ i, (∑ r, y r * A (Pi.single i 1) r) * X i)
        = ∑ i, ∑ r, y r * A (Pi.single i 1) r * X i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ r, ∑ i, y r * A (Pi.single i 1) r * X i := Finset.sum_comm
    _ = ∑ r, y r * ∑ i, X i * A (Pi.single i 1) r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

/-- The logarithmic barrier objective `ψ(X) = G(X) − ∑ i, k_i log X_i`. -/
def psi (k : ι → ℝ) (G : (ι → ℝ) → ℝ) (X : ι → ℝ) : ℝ :=
  G X - ∑ i, k i * Real.log (X i)

/-- The gradient of `ψ`, written coordinatewise. -/
def gradPsi (k : ι → ℝ) (gG : (ι → ℝ) → (ι → ℝ)) (X : ι → ℝ) : ι → ℝ :=
  fun i => gG X i - k i / X i

/-- The infimum of `G` on the nonnegative feasible slice. -/
def sliceInf (G : (ι → ℝ) → ℝ) (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) (b : ρ → ℝ) : ℝ :=
  sInf (G '' feasibleSet A b)

/-- A generic barrier-center problem on an affine slice. -/
structure BarrierProblem (ι ρ : Type*) [Fintype ι] [Fintype ρ] where
  /-- The affine constraint map. -/
  A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)
  /-- The right-hand side of the affine equations. -/
  b : ρ → ℝ
  /-- Positive barrier weights. -/
  k : ι → ℝ
  /-- The convex cost function. -/
  G : (ι → ℝ) → ℝ
  /-- A coordinate gradient of `G` on the open positive orthant. -/
  gG : (ι → ℝ) → (ι → ℝ)
  hk : ∀ i, 0 < k i
  hG_convex : ConvexOn ℝ (nonnegOrthant ι) G
  hG_continuous : ContinuousOn G (nonnegOrthant ι)
  hG_grad : ∀ X ∈ posOrthant ι, HasGradient G (gG X) X
  hslice_bounded : Bornology.IsBounded (feasibleSet A b)
  hpos_feasible : (posFeasibleSet A b).Nonempty

/-- `X` is the barrier center: it is a strictly positive feasible point and
minimizes `ψ` over all strictly positive feasible points. -/
def IsCenter (P : BarrierProblem ι ρ) (X : ι → ℝ) : Prop :=
  X ∈ posFeasibleSet P.A P.b ∧
    ∀ Z ∈ posFeasibleSet P.A P.b, psi P.k P.G X ≤ psi P.k P.G Z

/-! ## Auxiliary lemmas -/

lemma feasibleSet_subset_nonnegOrthant (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) (b : ρ → ℝ) :
    feasibleSet A b ⊆ nonnegOrthant ι := fun _ h => h.2

lemma posFeasibleSet_subset_feasibleSet (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) (b : ρ → ℝ) :
    posFeasibleSet A b ⊆ feasibleSet A b :=
  fun _ h => ⟨h.1, fun i => (h.2 i).le⟩

lemma isClosed_nonnegOrthant : IsClosed (nonnegOrthant ι) := by
  simp only [nonnegOrthant, Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

lemma isClosed_feasibleSet (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) (b : ρ → ℝ) :
    IsClosed (feasibleSet A b) := by
  have h1 : IsClosed {X : ι → ℝ | A X = b} :=
    isClosed_eq A.continuous_of_finiteDimensional continuous_const
  have h2 : IsClosed (nonnegOrthant ι) := isClosed_nonnegOrthant
  simpa [feasibleSet, Set.setOf_and] using h1.inter h2

lemma isCompact_feasibleSet (P : BarrierProblem ι ρ) :
    IsCompact (feasibleSet P.A P.b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_feasibleSet P.A P.b) P.hslice_bounded

lemma sliceInf_le_of_mem (P : BarrierProblem ι ρ) {X : ι → ℝ}
    (hX : X ∈ feasibleSet P.A P.b) :
    sliceInf P.G P.A P.b ≤ P.G X := by
  have hbdd : BddBelow (P.G '' feasibleSet P.A P.b) :=
    (isCompact_feasibleSet P).bddBelow_image
      (P.hG_continuous.mono (feasibleSet_subset_nonnegOrthant P.A P.b))
  exact csInf_le hbdd ⟨X, hX, rfl⟩

lemma exists_coord_bound (P : BarrierProblem ι ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ X ∈ feasibleSet P.A P.b, ∀ i, X i ≤ B := by
  have hK := isCompact_feasibleSet P
  have hcont : ContinuousOn (fun X : ι → ℝ => ∑ i, |X i|) (feasibleSet P.A P.b) := by
    refine Continuous.continuousOn ?_
    fun_prop
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun X hX i => ?_⟩
  have hXi_nonneg : 0 ≤ X i := hX.2 i
  have hsingle : X i ≤ ∑ j, |X j| := by
    have := Finset.single_le_sum (s := Finset.univ) (f := fun j => |X j|)
      (fun j _ => abs_nonneg (X j)) (Finset.mem_univ i)
    simpa [abs_of_nonneg hXi_nonneg] using this
  have hsum : ∑ j, |X j| ≤ M := hM ⟨X, hX, rfl⟩
  exact le_trans hsingle (le_trans hsum (le_max_left M 1))

lemma convex_posOrthant : Convex ℝ (posOrthant ι) := by
  have h : posOrthant ι = Set.pi Set.univ (fun _ : ι => Set.Ioi (0 : ℝ)) := by
    ext X
    simp [posOrthant]
  rw [h]
  exact convex_pi (fun _ _ => convex_Ioi (0 : ℝ))

lemma convex_nonnegOrthant : Convex ℝ (nonnegOrthant ι) := by
  have h : nonnegOrthant ι = Set.pi Set.univ (fun _ : ι => Set.Ici (0 : ℝ)) := by
    ext X
    simp [nonnegOrthant, Pi.le_def]
  rw [h]
  exact convex_pi (fun _ _ => convex_Ici (0 : ℝ))

lemma convex_posFeasibleSet (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) (b : ρ → ℝ) :
    Convex ℝ (posFeasibleSet A b) := by
  rw [convex_iff_add_mem]
  intro X hX Y hY a c ha hc hab
  refine ⟨?_, ?_⟩
  · simp only [map_add, map_smul, hX.1, hY.1]
    rw [← add_smul, hab, one_smul]
  · intro i
    have h1 := hX.2 i
    have h2 := hY.2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hc h2.le)
    · have hc1 : c = 1 := by linarith
      subst hc1
      simpa using h2

lemma hasDerivAt_psi_line (P : BarrierProblem ι ρ) {X : ι → ℝ} (hX : X ∈ posOrthant ι)
    (v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => psi P.k P.G (X + t • v))
      (∑ i, gradPsi P.k P.gG X i * v i) 0 := by
  have hline : HasDerivAt (fun t : ℝ => X + t • v) v 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    simpa using hlin.const_add X
  have hG_at : HasFDerivAt P.G (dotCLM (P.gG X)) X := P.hG_grad X hX
  have hGline : HasDerivAt (fun t : ℝ => P.G (X + t • v)) (∑ i, P.gG X i * v i) 0 := by
    have hcomp := hG_at.comp_hasDerivAt_of_eq 0 hline (by simp : X = X + (0 : ℝ) • v)
    simpa [dotCLM_apply, Function.comp_def] using hcomp
  have hlogsum : HasDerivAt
      (fun t : ℝ => ∑ i, P.k i * Real.log (X i + t * v i))
      (∑ i, P.k i * (v i / X i)) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.univ) ?_
    intro i _
    have hcoord : HasDerivAt (fun t : ℝ => X i + t * v i) (v i) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => t * v i) (v i) 0 := by
        simpa using hasDerivAt_mul_const (v i) (x := (0 : ℝ))
      simpa using hlin.const_add (X i)
    have hlog := hcoord.log (by simpa using (ne_of_gt (hX i)))
    have hmul := hlog.const_mul (P.k i)
    simpa using hmul
  have hsub := hGline.sub hlogsum
  have hder_eq : (∑ i, P.gG X i * v i) - (∑ i, P.k i * (v i / X i)) =
      ∑ i, gradPsi P.k P.gG X i * v i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [gradPsi]
    ring
  have hfun : (fun t : ℝ => psi P.k P.G (X + t • v)) =
      ((fun t : ℝ => P.G (X + t • v)) -
        fun t : ℝ => ∑ i, P.k i * Real.log (X i + t * v i)) := by
    ext t
    simp [psi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, ← hder_eq]
  exact hsub

lemma exists_transpose_eq_of_orthogonal (A : (ι → ℝ) →ₗ[ℝ] (ρ → ℝ)) (g : ι → ℝ)
    (horth : ∀ v : ι → ℝ, A v = 0 → ∑ i, g i * v i = 0) :
    ∃ y : ρ → ℝ, g = transpose A y := by
  classical
  let W : Submodule ℝ (ι → ℝ) := (transpose A).range
  by_cases hg : g ∈ W
  · rcases hg with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩
  · have hex : ∃ φ : Module.Dual ℝ (ι → ℝ), φ ∈ W.dualAnnihilator ∧ φ g ≠ 0 := by
      by_contra h
      push Not at h
      exact hg ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W g).mp h)
    obtain ⟨φ, hφW, hφg⟩ := hex
    let w : ι → ℝ := fun i => φ (Pi.single i (1 : ℝ))
    have hφ_eq : ∀ x : ι → ℝ, φ x = ∑ i, x i * w i := by
      intro x
      have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      calc
        φ x = φ (∑ i, x i • Pi.single i (1 : ℝ)) := congrArg φ hx
        _ = ∑ i, φ (x i • Pi.single i (1 : ℝ)) := by rw [map_sum]
        _ = ∑ i, x i * w i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [w, map_smul, smul_eq_mul]
    have hann : ∀ y : ρ → ℝ, φ (transpose A y) = 0 := by
      intro y
      exact ((Submodule.mem_dualAnnihilator φ).mp hφW) (transpose A y)
        (LinearMap.mem_range.mpr ⟨y, rfl⟩)
    have hann_sum : ∀ y : ρ → ℝ, ∑ i, transpose A y i * w i = 0 := by
      intro y
      have h1 := hann y
      rw [hφ_eq (transpose A y)] at h1
      exact h1
    have hpair_all : ∀ y : ρ → ℝ, ∑ r, y r * A w r = 0 := by
      intro y
      rw [← transpose_pairing A y w]
      exact hann_sum y
    have hAw : A w = 0 := by
      funext r
      let y : ρ → ℝ := Pi.single r (1 : ℝ)
      have hr := hpair_all y
      have hsum : ∑ s, y s * A w s = A w r := by
        rw [Finset.sum_eq_single r]
        · simp [y]
        · intro s _ hs
          simp [y, Pi.single_apply, hs]
        · intro hr'
          simp at hr'
      rw [hsum] at hr
      exact hr
    have horthw := horth w hAw
    exfalso
    apply hφg
    rw [hφ_eq g]
    exact horthw

lemma G_convex_ge (P : BarrierProblem ι ρ) {X Z : ι → ℝ}
    (hX : X ∈ posOrthant ι) (hZ : Z ∈ nonnegOrthant ι) :
    P.G X + ∑ i, P.gG X i * (Z i - X i) ≤ P.G Z := by
  let γ : ℝ →ᵃ[ℝ] (ι → ℝ) := AffineMap.lineMap X Z
  have hmem : Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' nonnegOrthant ι := by
    intro t ht
    intro i
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    simp only [Set.mem_preimage, γ, AffineMap.lineMap_apply_module, nonnegOrthant,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_setOf_eq]
    exact add_nonneg (mul_nonneg (by linarith) (le_of_lt (hX i)))
      (mul_nonneg ht0 (hZ i))
  have hgamma_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => P.G (γ t)) :=
    (P.hG_convex.comp_affineMap γ).subset hmem (convex_Icc 0 1)
  have hderiv_line : HasDerivAt (fun t : ℝ => γ t) (Z - X) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • (Z - X)) (Z - X) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (Z - X)
    simpa [γ, AffineMap.lineMap_apply_module'] using hlin.add_const X
  have hG_at : HasFDerivAt P.G (dotCLM (P.gG X)) (γ 0) := by
    have h0 : γ 0 = X := by
      simp [γ, AffineMap.lineMap_apply_module']
    rw [h0]
    exact P.hG_grad X hX
  have hderiv_g : HasDerivAt (fun t : ℝ => P.G (γ t)) ((dotCLM (P.gG X)) (Z - X)) 0 := by
    simpa [Function.comp_def] using hG_at.comp_hasDerivAt 0 hderiv_line
  have hle := hgamma_conv.le_slope_of_hasDerivAt (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (0 : ℝ) < 1) hderiv_g
  have hslope : slope (fun t => P.G (γ t)) 0 1 = P.G Z - P.G X := by
    rw [slope_def_field]
    have h1 : γ (1 : ℝ) = Z := by
      simp [γ, AffineMap.lineMap_apply_module']
    have h0 : γ (0 : ℝ) = X := by
      simp [γ, AffineMap.lineMap_apply_module']
    rw [h1, h0]
    norm_num
  rw [hslope] at hle
  have hdot : (dotCLM (P.gG X)) (Z - X) = ∑ i, P.gG X i * (Z i - X i) := by
    simp [dotCLM_apply]
  rw [hdot] at hle
  linarith

lemma psi_midpoint_lt (P : BarrierProblem ι ρ) {X Y : ι → ℝ}
    (hX : X ∈ posOrthant ι) (hY : Y ∈ posOrthant ι) (hXY : X ≠ Y) :
    psi P.k P.G ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y) <
      (1 / 2 : ℝ) * psi P.k P.G X + (1 / 2 : ℝ) * psi P.k P.G Y := by
  let M : ι → ℝ := (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y
  have hXnonneg : X ∈ nonnegOrthant ι := fun i => (hX i).le
  have hYnonneg : Y ∈ nonnegOrthant ι := fun i => (hY i).le
  have hGmid : P.G M ≤ (1 / 2 : ℝ) * P.G X + (1 / 2 : ℝ) * P.G Y := by
    have h := P.hG_convex.2 hXnonneg hYnonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa [M, smul_eq_mul] using h
  have hcoord_le : ∀ i, (1 / 2 : ℝ) * (P.k i * Real.log (X i)) +
      (1 / 2 : ℝ) * (P.k i * Real.log (Y i)) ≤ P.k i * Real.log (M i) := by
    intro i
    have hbase : (1 / 2 : ℝ) * Real.log (X i) + (1 / 2 : ℝ) * Real.log (Y i) ≤
        Real.log ((1 / 2 : ℝ) * X i + (1 / 2 : ℝ) * Y i) := by
      have h := strictConcaveOn_log_Ioi.concaveOn.2 (hX i) (hY i)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simpa [smul_eq_mul] using h
    have hM_i : M i = (1 / 2 : ℝ) * X i + (1 / 2 : ℝ) * Y i := by
      simp [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hM_i]
    have hmul := mul_le_mul_of_nonneg_left hbase (P.hk i).le
    have hring : (1 / 2 : ℝ) * (P.k i * Real.log (X i)) +
        (1 / 2 : ℝ) * (P.k i * Real.log (Y i)) =
        P.k i * ((1 / 2 : ℝ) * Real.log (X i) + (1 / 2 : ℝ) * Real.log (Y i)) := by
      ring
    rw [hring]
    exact hmul
  have hdiff : ∃ i, X i ≠ Y i := by
    by_contra h
    push Not at h
    apply hXY
    funext i
    exact h i
  obtain ⟨i0, hi0⟩ := hdiff
  have hcoord_lt : (1 / 2 : ℝ) * (P.k i0 * Real.log (X i0)) +
      (1 / 2 : ℝ) * (P.k i0 * Real.log (Y i0)) < P.k i0 * Real.log (M i0) := by
    have hbase : (1 / 2 : ℝ) * Real.log (X i0) + (1 / 2 : ℝ) * Real.log (Y i0) <
        Real.log ((1 / 2 : ℝ) * X i0 + (1 / 2 : ℝ) * Y i0) := by
      have h := strictConcaveOn_log_Ioi.2 (hX i0) (hY i0) hi0
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simpa [smul_eq_mul] using h
    have hM_i : M i0 = (1 / 2 : ℝ) * X i0 + (1 / 2 : ℝ) * Y i0 := by
      simp [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hM_i]
    have hmul := mul_lt_mul_of_pos_left hbase (P.hk i0)
    have hring : (1 / 2 : ℝ) * (P.k i0 * Real.log (X i0)) +
        (1 / 2 : ℝ) * (P.k i0 * Real.log (Y i0)) =
        P.k i0 * ((1 / 2 : ℝ) * Real.log (X i0) + (1 / 2 : ℝ) * Real.log (Y i0)) := by
      ring
    rw [hring]
    exact hmul
  have hsum_lt : ∑ i, ((1 / 2 : ℝ) * (P.k i * Real.log (X i)) +
      (1 / 2 : ℝ) * (P.k i * Real.log (Y i))) < ∑ i, P.k i * Real.log (M i) :=
    Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hcoord_le i)
      ⟨i0, Finset.mem_univ i0, hcoord_lt⟩
  have hsum_eq : ∑ i, ((1 / 2 : ℝ) * (P.k i * Real.log (X i)) +
      (1 / 2 : ℝ) * (P.k i * Real.log (Y i))) =
      (1 / 2 : ℝ) * (∑ i, P.k i * Real.log (X i)) +
      (1 / 2 : ℝ) * (∑ i, P.k i * Real.log (Y i)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hlog_strict : (1 / 2 : ℝ) * (∑ i, P.k i * Real.log (X i)) +
      (1 / 2 : ℝ) * (∑ i, P.k i * Real.log (Y i)) < ∑ i, P.k i * Real.log (M i) := by
    rwa [← hsum_eq]
  show psi P.k P.G M < (1 / 2 : ℝ) * psi P.k P.G X + (1 / 2 : ℝ) * psi P.k P.G Y
  simp only [psi]
  linarith

lemma sublevel_exp_lower (P : BarrierProblem ι ρ) {Z₀ : ι → ℝ}
    (hZ₀ : Z₀ ∈ posFeasibleSet P.A P.b) :
    ∃ c : ι → ℝ, ∀ X ∈ posFeasibleSet P.A P.b,
      psi P.k P.G X ≤ psi P.k P.G Z₀ → ∀ i, Real.exp (c i) ≤ X i := by
  classical
  have hZ₀feas : Z₀ ∈ feasibleSet P.A P.b :=
    posFeasibleSet_subset_feasibleSet P.A P.b hZ₀
  have hKne : (feasibleSet P.A P.b).Nonempty := ⟨Z₀, hZ₀feas⟩
  have hGcontK := P.hG_continuous.mono (feasibleSet_subset_nonnegOrthant P.A P.b)
  obtain ⟨m, _hmK, hmin⟩ :=
    (isCompact_feasibleSet P).exists_isMinOn hKne hGcontK
  obtain ⟨B, _hBpos, hBbound⟩ := exists_coord_bound P
  let c : ι → ℝ := fun i =>
    ((P.G m - psi P.k P.G Z₀) -
      ∑ j ∈ Finset.univ.erase i, P.k j * Real.log B) / P.k i
  refine ⟨c, fun X hX hle i => ?_⟩
  have hXfeas : X ∈ feasibleSet P.A P.b :=
    posFeasibleSet_subset_feasibleSet P.A P.b hX
  have hXpos : X ∈ posOrthant ι := hX.2
  have hGm_le : P.G m ≤ P.G X := (isMinOn_iff.mp hmin) X hXfeas
  have hsum_ge : P.G m - psi P.k P.G Z₀ ≤ ∑ j, P.k j * Real.log (X j) := by
    have hpsiX : psi P.k P.G X = P.G X - ∑ j, P.k j * Real.log (X j) := rfl
    linarith
  have hsplit : ∑ j, P.k j * Real.log (X j) =
      P.k i * Real.log (X i) +
        ∑ j ∈ Finset.univ.erase i, P.k j * Real.log (X j) :=
    (Finset.add_sum_erase Finset.univ (fun j => P.k j * Real.log (X j)) (Finset.mem_univ i)).symm
  have herase_le : ∑ j ∈ Finset.univ.erase i, P.k j * Real.log (X j) ≤
      ∑ j ∈ Finset.univ.erase i, P.k j * Real.log B := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hj_lt : X j ≤ B := hBbound X hXfeas j
    have hlog_le : Real.log (X j) ≤ Real.log B := Real.log_le_log (hXpos j) hj_lt
    exact mul_le_mul_of_nonneg_left hlog_le (P.hk j).le
  have hlog_ge : c i ≤ Real.log (X i) := by
    have hprod : P.G m - psi P.k P.G Z₀ -
        ∑ j ∈ Finset.univ.erase i, P.k j * Real.log B ≤ P.k i * Real.log (X i) := by
      have h1 := hsum_ge
      rw [hsplit] at h1
      linarith [herase_le]
    have hunfold : c i = (P.G m - psi P.k P.G Z₀ -
        ∑ j ∈ Finset.univ.erase i, P.k j * Real.log B) / P.k i := rfl
    rw [hunfold, div_le_iff₀ (P.hk i)]
    simpa [mul_comm] using hprod
  have hexp := Real.exp_le_exp.mpr hlog_ge
  simpa [Real.exp_log (hXpos i)] using hexp

/-! ## Paper Lemma 2.1 -/

/-- **Paper Lemma 2.1 (existence and uniqueness).**  The barrier center on
the strictly positive affine slice is unique and exists. -/
-- Sketch: Existence. Let Z₀ ∈ posFeasibleSet. The set K = feasibleSet is compact (closed: preimage of {b} under continuous A (`LinearMap.continuous_of_finiteDimensional`) ∩ closed orthant; bounded by hypothesis; `Metric.isCompact_of_isClosed_isBounded`). G is bounded below on K by some g₀ (`IsCompact.exists_isMinOn` with hG_continuous). Also every coordinate is ≤ some B on K. Sublevel set S = {X ∈ posFeasibleSet | psi X ≤ psi Z₀}: on S, k i · log X i ≥ G X − psi Z₀ − Σ_{j≠i} k j log B ≥ (const), so X i ≥ δ > 0 for an explicit δ (Real.exp of a constant). Hence S ⊆ K_δ = K ∩ {X ≥ δ}, compact, on which psi is continuous (log continuous on positives, `ContinuousOn.sub`, `continuousOn_finset_sum`), so psi attains its min over K_δ ∩ {A X = b} at some X* (`IsCompact.exists_isMinOn`, nonempty since Z₀ ∈ K_δ if δ ≤ min Z₀); X* minimizes over all of posFeasibleSet (points outside K_δ have psi > psi Z₀ ≥ psi X*). Uniqueness: psi is strictly convex on the convex set posFeasibleSet (G convex + Σ (−k i log) strictly convex: `strictConvexOn_log`'s negation, `StrictConvexOn.add_convexOn`); two minimizers X ≠ Y give psi((X+Y)/2) < min, contradiction.
theorem exists_unique_center (P : BarrierProblem ι ρ) :
    ∃! X : ι → ℝ, IsCenter P X := by
  rcases P.hpos_feasible with ⟨Z₀, hZ₀⟩
  obtain ⟨c, hc⟩ := sublevel_exp_lower P hZ₀
  let δ : ι → ℝ := fun i => min (Real.exp (c i)) (Z₀ i)
  have hδpos : ∀ i, 0 < δ i := fun i => lt_min (Real.exp_pos (c i)) (hZ₀.2 i)
  have hZ₀feas : Z₀ ∈ feasibleSet P.A P.b :=
    posFeasibleSet_subset_feasibleSet P.A P.b hZ₀
  have hZ₀K : Z₀ ∈ feasibleSet P.A P.b ∩ {X : ι → ℝ | ∀ i, δ i ≤ X i} := by
    refine ⟨hZ₀feas, fun i => ?_⟩
    exact min_le_right (Real.exp (c i)) (Z₀ i)
  let K' : Set (ι → ℝ) := feasibleSet P.A P.b ∩ {X : ι → ℝ | ∀ i, δ i ≤ X i}
  have hclosed_thresh : IsClosed {X : ι → ℝ | ∀ i, δ i ≤ X i} := by
    have h : {X : ι → ℝ | ∀ i, δ i ≤ X i} = ⋂ i, {X : ι → ℝ | δ i ≤ X i} := by
      ext X
      simp
    rw [h]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hK'compact : IsCompact K' := (isCompact_feasibleSet P).inter_right hclosed_thresh
  have hK'ne : K'.Nonempty := ⟨Z₀, hZ₀K⟩
  have hpsi_cont : ContinuousOn (psi P.k P.G) K' := by
    have hGcont' : ContinuousOn P.G K' :=
      P.hG_continuous.mono (fun X hX => feasibleSet_subset_nonnegOrthant P.A P.b hX.1)
    have hlogcont : ContinuousOn (fun X : ι → ℝ => ∑ i, P.k i * Real.log (X i)) K' := by
      refine continuousOn_finsetSum Finset.univ (fun i _ => ?_)
      refine ContinuousOn.const_mul ?_ (P.k i)
      refine ContinuousOn.log (continuous_apply i).continuousOn (fun X hX => ?_)
      have hδle := hX.2 i
      exact ne_of_gt (lt_of_lt_of_le (hδpos i) hδle)
    have hsub := hGcont'.sub hlogcont
    change ContinuousOn (fun X : ι → ℝ => P.G X - ∑ i, P.k i * Real.log (X i)) K'
    exact hsub
  obtain ⟨X, hXK', hXmin⟩ := hK'compact.exists_isMinOn hK'ne hpsi_cont
  have hXfeas : X ∈ feasibleSet P.A P.b := hXK'.1
  have hXpos : X ∈ posOrthant ι := fun i => lt_of_lt_of_le (hδpos i) (hXK'.2 i)
  have hXposfeas : X ∈ posFeasibleSet P.A P.b := ⟨hXfeas.1, hXpos⟩
  have hcenter : IsCenter P X := by
    refine ⟨hXposfeas, fun Z hZ => ?_⟩
    by_cases hle : psi P.k P.G Z ≤ psi P.k P.G Z₀
    · have hZexp := hc Z hZ hle
      have hZK' : Z ∈ K' := by
        refine ⟨posFeasibleSet_subset_feasibleSet P.A P.b hZ, fun i => ?_⟩
        exact le_trans (min_le_left _ _) (hZexp i)
      exact (isMinOn_iff.mp hXmin) Z hZK'
    · have hgt : psi P.k P.G Z₀ < psi P.k P.G Z := lt_of_not_ge hle
      have hXleZ0 : psi P.k P.G X ≤ psi P.k P.G Z₀ :=
        (isMinOn_iff.mp hXmin) Z₀ hZ₀K
      exact le_of_lt (lt_of_le_of_lt hXleZ0 hgt)
  refine ⟨X, hcenter, ?_⟩
  intro Y hY
  by_contra hne
  have hYX : psi P.k P.G Y ≤ psi P.k P.G X := hY.2 X hXposfeas
  have hXY : psi P.k P.G X ≤ psi P.k P.G Y := hcenter.2 Y hY.1
  have hXYeq : psi P.k P.G X = psi P.k P.G Y := le_antisymm hXY hYX
  have hneXY : X ≠ Y := fun h => hne h.symm
  let M : ι → ℝ := (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y
  have hMfeas : P.A M = P.b := by
    have h : P.A M = (1 / 2 : ℝ) • P.A X + (1 / 2 : ℝ) • P.A Y := by
      simp [M, map_add, map_smul]
    rw [h, hcenter.1.1, hY.1.1, ← add_smul]
    norm_num
  have hMpos : M ∈ posOrthant ι := fun i => by
    have hx := hcenter.1.2 i
    have hy := hY.1.2 i
    have hM_i : M i = (1 / 2 : ℝ) * X i + (1 / 2 : ℝ) * Y i := by
      simp [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hM_i]
    linarith
  have hMposfeas : M ∈ posFeasibleSet P.A P.b := ⟨hMfeas, hMpos⟩
  have hminM : psi P.k P.G X ≤ psi P.k P.G M := hcenter.2 M hMposfeas
  have hstrict := psi_midpoint_lt P hcenter.1.2 hY.1.2 hneXY
  change psi P.k P.G M < (1 / 2 : ℝ) * psi P.k P.G X +
    (1 / 2 : ℝ) * psi P.k P.G Y at hstrict
  linarith

/-- **Paper Lemma 2.1 (KKT multipliers).**  At the center `X*` there are
multipliers `y*` with `∇ψ(X*) = Aᵀ y*`. -/
-- Sketch: For v ∈ ker A, X + t v ∈ posFeasibleSet for |t| small (X > 0, finitely many coordinates), so t ↦ psi (X + t v) has a local min at 0 (`IsLocalMin`), derivative 0 (`IsLocalMin.hasDerivAt_eq_zero`). Derivative = Σ_i gradPsi X i * v i (chain rule: hG_grad composed with the line, plus HasDerivAt of log). So gradPsi X ⊥ ker A (coordinate dot product). Conclude gradPsi X ∈ range (transpose A): in finite dimension, (ker A)^⊥ = range Aᵀ. Proof: if g ∉ range Aᵀ, take the orthogonal projection / use `Submodule.exists_le_ker_of_lt_top`-style separation: there is a linear functional (a vector w) vanishing on range Aᵀ with ⟨g, w⟩ ≠ 0; vanishing on range Aᵀ means Σ_r y r (A w) r = 0 for all y (transpose_pairing), i.e. A w = 0, contradicting g ⊥ ker A. Use `Matrix`/`Module.Dual` or `LinearMap.range`, `Submodule.dualAnnihilator` (`Submodule.dualAnnihilator_dualCoannihilator_eq` in finite dimension).
theorem center_kkt (P : BarrierProblem ι ρ) {X : ι → ℝ} (hX : IsCenter P X) :
    ∃ y : ρ → ℝ, gradPsi P.k P.gG X = transpose P.A y := by
  have hXpos : X ∈ posOrthant ι := hX.1.2
  have hXfeas : P.A X = P.b := hX.1.1
  have horth : ∀ v : ι → ℝ, P.A v = 0 →
      ∑ i, gradPsi P.k P.gG X i * v i = 0 := by
    intro v hv
    have hder := hasDerivAt_psi_line P hXpos v
    have hopen : IsOpen (posOrthant ι) := by
      have h : posOrthant ι = ⋂ i, {X : ι → ℝ | 0 < X i} := by
        ext X
        simp [posOrthant]
      rw [h]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have hcont : Continuous (fun t : ℝ => X + t • v) := by
      fun_prop
    have hmem0 : (fun t : ℝ => X + t • v) 0 ∈ posOrthant ι := by
      simpa using hXpos
    have hev_pos : ∀ᶠ t in 𝓝 (0 : ℝ), X + t • v ∈ posOrthant ι :=
      (hopen.preimage hcont).mem_nhds hmem0
    have hev_feas : ∀ᶠ t in 𝓝 (0 : ℝ), X + t • v ∈ posFeasibleSet P.A P.b := by
      filter_upwards [hev_pos] with t ht
      refine ⟨?_, ht⟩
      simp only [map_add, map_smul, hXfeas, hv, smul_zero, add_zero]
    have hloc : IsLocalMin (fun t : ℝ => psi P.k P.G (X + t • v)) 0 := by
      show ∀ᶠ t in 𝓝 (0 : ℝ),
        psi P.k P.G (X + (0 : ℝ) • v) ≤ psi P.k P.G (X + t • v)
      filter_upwards [hev_feas] with t ht
      simpa using hX.2 _ ht
    exact hloc.hasDerivAt_eq_zero hder
  exact exists_transpose_eq_of_orthogonal P.A (gradPsi P.k P.gG X) horth

/-- **Paper Lemma 2.1 (variational inequality).**  At the center `X*`, for
every nonnegative feasible `Z`,
`G(X*) + ∑ i, k_i Z_i / X*_i ≤ G(Z) + ∑ i, k_i`. -/
-- Sketch: Take y from center_kkt. Σ_i gradPsi X i (Z i − X i) = Σ_r y r (A Z − A X) r = 0 (transpose_pairing, both feasible). So Σ gG X i (Z i − X i) = Σ k i (Z i − X i)/X i = Σ k i Z i / X i − Σ k i. Convexity gives G Z ≥ G X + Σ gG X i (Z i − X i) for Z in the closed orthant: from hG_convex and the derivative at the interior point X: g(t) = G (X + t (Z − X)) is convex on [0,1] with derivative at 0 equal to Σ gG X i (Z i − X i); `ConvexOn.deriv_le_slope`/`ConvexOn.slope_mono` give g 1 − g 0 ≥ g'(0). Combine.
theorem center_variational (P : BarrierProblem ι ρ) {X : ι → ℝ} (hX : IsCenter P X)
    {Z : ι → ℝ} (hZ : Z ∈ feasibleSet P.A P.b) :
    P.G X + ∑ i, P.k i * Z i / X i ≤ P.G Z + ∑ i, P.k i := by
  have hXpos : X ∈ posOrthant ι := hX.1.2
  obtain ⟨y, hy⟩ := center_kkt P hX
  let W : ι → ℝ := Z - X
  have hpair : ∑ i, gradPsi P.k P.gG X i * W i = 0 := by
    rw [hy, transpose_pairing]
    have hAW : P.A W = 0 := by
      have hsub : P.A W = P.A Z - P.A X := by
        simp [W, map_sub]
      rw [hsub, hZ.1, hX.1.1, sub_self]
    simp [hAW]
  have hsplit : ∑ i, gradPsi P.k P.gG X i * W i =
      (∑ i, P.gG X i * W i) - ∑ i, P.k i * W i / X i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [gradPsi]
    have hXi : X i ≠ 0 := ne_of_gt (hXpos i)
    field_simp [hXi]
  have hSG : ∑ i, P.gG X i * W i = ∑ i, P.k i * W i / X i := by
    linarith
  have hSK : ∑ i, P.k i * W i / X i =
      (∑ i, P.k i * Z i / X i) - ∑ i, P.k i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hXi : X i ≠ 0 := ne_of_gt (hXpos i)
    simp only [W, Pi.sub_apply]
    field_simp [hXi]
  have hconv := G_convex_ge P hXpos hZ.2
  have hconvW : P.G X + ∑ i, P.gG X i * W i ≤ P.G Z := by
    simpa [W] using hconv
  have hSGK : ∑ i, P.gG X i * W i =
      (∑ i, P.k i * Z i / X i) - ∑ i, P.k i := by
    rw [hSG, hSK]
  linarith

/-- **Paper Lemma 2.1 (coordinate lower bounds).**  For any strictly positive
feasible `Z₀`, every coordinate of the center `X*` is bounded below by
`k_i * Z₀_i / (G(Z₀) + ∑ j, k_j − inf_slice G)`. -/
-- Sketch: From center_variational with Z = Z₀: for each i, k i Z₀ i / X i ≤ Σ_j k j Z₀ j / X j ≤ G Z₀ + Σ k − G X ≤ G Z₀ + Σ k − sliceInf (G X ≥ sliceInf: `csInf_le` with BddBelow from compactness as in existence). Denominator D := G Z₀ + Σ k − sliceInf ≥ Σ k > 0 (sliceInf ≤ G Z₀). Rearrange: k i Z₀ i / D ≤ X i (`div_le_iff₀`).
theorem center_lower (P : BarrierProblem ι ρ) {X : ι → ℝ} (hX : IsCenter P X)
    {Z₀ : ι → ℝ} (hZ₀ : Z₀ ∈ posFeasibleSet P.A P.b) :
    ∀ i, P.k i * Z₀ i / (P.G Z₀ + ∑ j, P.k j - sliceInf P.G P.A P.b) ≤ X i := by
  by_cases hne : Nonempty ι
  · have hXfeas : X ∈ feasibleSet P.A P.b :=
      posFeasibleSet_subset_feasibleSet P.A P.b hX.1
    have hZ₀feas : Z₀ ∈ feasibleSet P.A P.b :=
      posFeasibleSet_subset_feasibleSet P.A P.b hZ₀
    have hinf_le_GX := sliceInf_le_of_mem P hXfeas
    have hinf_le_GZ := sliceInf_le_of_mem P hZ₀feas
    have hvar := center_variational P hX hZ₀feas
    obtain ⟨i0⟩ := hne
    have hsum_pos : 0 < ∑ j, P.k j :=
      Finset.sum_pos' (fun j _ => (P.hk j).le) ⟨i0, Finset.mem_univ i0, P.hk i0⟩
    set D : ℝ := P.G Z₀ + ∑ j, P.k j - sliceInf P.G P.A P.b with hD
    have hDpos : 0 < D := by
      rw [hD]
      linarith
    intro i
    have hterm_nonneg : ∀ j ∈ Finset.univ, 0 ≤ P.k j * Z₀ j / X j := by
      intro j _
      exact div_nonneg (mul_pos (P.hk j) (hZ₀.2 j)).le (le_of_lt (hX.1.2 j))
    have hterm_le_sum : P.k i * Z₀ i / X i ≤ ∑ j, P.k j * Z₀ j / X j :=
      Finset.single_le_sum hterm_nonneg (Finset.mem_univ i)
    have hsum_le_D : ∑ j, P.k j * Z₀ j / X j ≤ D := by
      rw [hD]
      linarith
    have hterm_le_D : P.k i * Z₀ i / X i ≤ D :=
      le_trans hterm_le_sum hsum_le_D
    have hXpos : 0 < X i := hX.1.2 i
    rw [div_le_iff₀ hDpos]
    have hmul := (div_le_iff₀ hXpos).mp hterm_le_D
    linarith
  · intro i
    exact False.elim (hne ⟨i⟩)

end AffineCenter
end Gen
end BlockFlow

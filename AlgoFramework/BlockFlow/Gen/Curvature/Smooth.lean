import Mathlib

/-!
# Globally C² curvature bound and cost-derivative estimates (paper §1 Eq. (2), §3 Lemma 3.2)

A *block cost* is an arbitrary `C : (Fin J → ℝ) → ℝ` (a block reads only the
coordinates of its own group; the module makes no use of that locality, so it is
stated for an arbitrary `C`).  The paper's curvature hypothesis, Eq. (2), says
that for every strictly positive `x` and every direction `h` with
`|h j| ≤ x j`, the second derivative of `s ↦ C (x + s • h)` at `0` is at most
`L² · C x`.  `SmoothBound L C` packages this with the standing regularity
assumptions of PLAN D7: `1 ≤ L`, `C` is `C²` on the open positive orthant, and
`C` is nonnegative and convex there.

`costGrad C x` is the gradient (coordinatewise partial derivative) and
`bregman C v w` is the Bregman divergence `D_C(v, w) = C v − C w − ⟨∇C w, v − w⟩`
of paper §2.

The main results are Lemma 3.2 (two derivative bounds, with the explicit
absolute constant `12` in the second) and the intermediate estimate
`max_{|t| ≤ 1/(4L)} C (x + t • h) ≤ 3 C x` used by module P6.  Linear costs
satisfy `SmoothBound 1`, and a finite sum of curvature-bounded costs (in
particular block costs on disjoint coordinates) satisfies it too.
-/

namespace BlockFlow.Gen.Curvature

open scoped BigOperators
open Set

variable {J : ℕ}

/-- The open positive orthant `{x | ∀ j, 0 < x j}` of `Fin J → ℝ`. -/
def posOrthant : Set (Fin J → ℝ) := {x | ∀ j, 0 < x j}

/-- The gradient `∇C(x)`: the `j`-th partial derivative of `C` at `x`, realized
as `(fderiv ℝ C x)` applied to the `j`-th standard basis vector. -/
noncomputable def costGrad (C : (Fin J → ℝ) → ℝ) (x : Fin J → ℝ) : Fin J → ℝ :=
  fun j => (fderiv ℝ C x) (Pi.single j (1 : ℝ))

/-- The Bregman divergence `D_C(v, w) = C v − C w − ⟨∇C w, v − w⟩` (paper §2). -/
noncomputable def bregman (C : (Fin J → ℝ) → ℝ) (v w : Fin J → ℝ) : ℝ :=
  C v - C w - ∑ j, costGrad C w j * (v j - w j)

/-- The curvature bound `L` of paper Eq. (2), with the standing regularity
assumptions of PLAN D7 (`1 ≤ L`, `C²` on the open positive orthant, nonnegative
and convex there). -/
def SmoothBound (L : ℝ) (C : (Fin J → ℝ) → ℝ) : Prop :=
  1 ≤ L ∧
    ContDiffOn ℝ 2 C (posOrthant (J := J)) ∧
    (∀ x, x ∈ posOrthant (J := J) → 0 ≤ C x) ∧
    ConvexOn ℝ (posOrthant (J := J)) C ∧
    ∀ x, x ∈ posOrthant (J := J) → ∀ h, (∀ j, |h j| ≤ x j) →
      iteratedDeriv 2 (fun s : ℝ => C (x + s • h)) 0 ≤ L ^ 2 * C x

/-! ### Auxiliary facts about the positive orthant -/

lemma posOrthant_isOpen : IsOpen (posOrthant (J := J)) := by
  have h : posOrthant (J := J) = ⋂ j, {x : Fin J → ℝ | 0 < x j} := by
    ext x
    simp [posOrthant]
  rw [h]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (continuous_apply j)

lemma posOrthant_convex : Convex ℝ (posOrthant (J := J)) := by
  intro x hx y hy a b ha hb hab
  intro j
  have hx0 : 0 < x j := hx j
  have hy0 : 0 < y j := hy j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hbne : b = 1 - a := by linarith
  by_cases ha0 : a = 0
  · subst a
    have hb1 : b = 1 := by linarith
    subst b
    simpa using hy0
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : 0 < a * x j := mul_pos hapos hx0
    have h2 : 0 ≤ b * y j := mul_nonneg hb (le_of_lt hy0)
    linarith

lemma mem_posOrthant_of_line {x : Fin J → ℝ} (hx : x ∈ posOrthant)
    {h : Fin J → ℝ} (hh : ∀ j, |h j| ≤ x j) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    x + t • h ∈ posOrthant (J := J) := by
  intro j
  have htj : |t * h j| ≤ (1 / 2) * x j := by
    rw [abs_mul]
    exact mul_le_mul ht (hh j) (abs_nonneg _) (by norm_num)
  have h1 := (abs_le.mp htj).1
  have hx0 : 0 < x j := hx j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

lemma mem_posOrthant_of_line' {x : Fin J → ℝ} (hx : x ∈ posOrthant)
    {h : Fin J → ℝ} (hh : ∀ j, |h j| ≤ x j) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    x + t • h ∈ posOrthant (J := J) :=
  mem_posOrthant_of_line hx hh (le_trans ht (by norm_num))

/-- `costGrad` is the gradient: the Fréchet derivative at `x` equals the
Euclidean inner product with `costGrad C x`. -/
theorem fderiv_eq_sum_costGrad (C : (Fin J → ℝ) → ℝ) (x h : Fin J → ℝ) :
    (fderiv ℝ C x) h = ∑ j, costGrad C x j * h j := by
  let L := fderiv ℝ C x
  calc
    L h = L (∑ j, h j • Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [pi_eq_sum_univ' h]
    _ = ∑ j, L (h j • Pi.single j (1 : ℝ)) := map_sum L _ _
    _ = ∑ j, h j * L (Pi.single j (1 : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    _ = ∑ j, costGrad C x j * h j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [costGrad, L, mul_comm]

/-! ### Calculus along lines in the positive orthant -/

lemma smooth_contDiffAt_of_mem_posOrthant {L : ℝ} {C : (Fin J → ℝ) → ℝ}
    (hC : SmoothBound L C) {x : Fin J → ℝ} (hx : x ∈ posOrthant) :
    ContDiffAt ℝ 2 C x :=
  hC.2.1.contDiffAt (posOrthant_isOpen.mem_nhds hx)

lemma smooth_hasFDerivAt_of_mem_posOrthant {L : ℝ} {C : (Fin J → ℝ) → ℝ}
    (hC : SmoothBound L C) {x : Fin J → ℝ} (hx : x ∈ posOrthant) :
    HasFDerivAt C (fderiv ℝ C x) x :=
  (smooth_contDiffAt_of_mem_posOrthant hC hx).differentiableAt (by norm_num) |>.hasFDerivAt

lemma contDiff_line_map (x h : Fin J → ℝ) :
    ContDiff ℝ 2 (fun s : ℝ => x + s • h) := by
  fun_prop

lemma contDiffAt_line (C : (Fin J → ℝ) → ℝ) (x h : Fin J → ℝ) (t : ℝ)
    (hC : ContDiffAt ℝ 2 C (x + t • h)) :
    ContDiffAt ℝ 2 (fun s : ℝ => C (x + s • h)) t := by
  have hline : ContDiffAt ℝ 2 (fun s : ℝ => x + s • h) t :=
    (contDiff_line_map x h).contDiffAt
  simpa [Function.comp_def] using hC.comp t hline

lemma hasDerivAt_line (C : (Fin J → ℝ) → ℝ) (x h : Fin J → ℝ) (t : ℝ)
    (hC : ContDiffAt ℝ 2 C (x + t • h)) :
    HasDerivAt (fun s : ℝ => C (x + s • h))
      ((fderiv ℝ C (x + t • h)) h) t := by
  have hC' : HasFDerivAt C (fderiv ℝ C (x + t • h)) (x + t • h) :=
    (hC.differentiableAt (by norm_num)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
    simpa using ((hasDerivAt_id' (x := t)).smul_const h).const_add x
  simpa [Function.comp_def] using hC'.comp_hasDerivAt t hline

lemma deriv_line_eq (C : (Fin J → ℝ) → ℝ) (x h : Fin J → ℝ) (t : ℝ)
    (hC : ContDiffAt ℝ 2 C (x + t • h)) :
    deriv (fun s : ℝ => C (x + s • h)) t =
      ∑ j, costGrad C (x + t • h) j * h j := by
  rw [(hasDerivAt_line C x h t hC).deriv, fderiv_eq_sum_costGrad]

lemma deriv_comp_affine (f : ℝ → ℝ) (t0 c x : ℝ) :
    deriv (fun s : ℝ => f (t0 + c * s)) x = c * deriv f (t0 + c * x) := by
  have h1 : deriv (fun s : ℝ => f (t0 + c * s)) x =
      c * deriv (fun u : ℝ => f (t0 + u)) (c * x) := by
    simpa [Function.comp_def, smul_eq_mul] using
      deriv_comp_mul_left (c := c) (f := fun u : ℝ => f (t0 + u)) (x := x)
  have h2 : deriv (fun u : ℝ => f (t0 + u)) (c * x) =
      deriv f (t0 + c * x) := by
    simpa using deriv_comp_const_add (f := f) (a := t0) (x := c * x)
  rw [h1, h2]

lemma iteratedDeriv_two_eq (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ', iteratedDeriv_one]

lemma iteratedDeriv_two_comp_affine (f : ℝ → ℝ) (t0 c : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => f (t0 + c * s)) 0 =
      c ^ 2 * iteratedDeriv 2 f t0 := by
  rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq]
  have hderiv : deriv (fun s : ℝ => f (t0 + c * s)) =
      fun s : ℝ => c * deriv f (t0 + c * s) := by
    funext s
    rw [deriv_comp_affine]
  rw [hderiv]
  rw [deriv_const_mul_field]
  have hinner : deriv (fun s : ℝ => deriv f (t0 + c * s)) 0 =
      c * deriv (deriv f) (t0 + c * 0) := by
    rw [deriv_comp_affine]
  rw [hinner]
  ring

/-- The second derivative of a line in a curvature-bounded cost, bounded by
`4 L² C` at the point. -/
lemma line_second_deriv_bound {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    (t : ℝ) (ht : |t| ≤ 1 / (4 * L)) :
    iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) t ≤
      4 * L ^ 2 * C (x + t • h) := by
  have hL : 1 ≤ L := hC.1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ht4 : |t| ≤ 1 / 4 := by
    calc
      |t| ≤ 1 / (4 * L) := ht
      _ ≤ 1 / 4 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith
  have ht12 : |t| ≤ 1 / 2 := le_trans ht4 (by norm_num)
  have hy : x + t • h ∈ posOrthant (J := J) := mem_posOrthant_of_line hx hh ht12
  let d : Fin J → ℝ := (1 / 2 : ℝ) • h
  have hd : ∀ j, |d j| ≤ (x + t • h) j := by
    intro j
    have htj : |t * h j| ≤ (1 / 4) * x j := by
      rw [abs_mul]
      exact mul_le_mul ht4 (hh j) (abs_nonneg _) (by norm_num)
    have hyj : (3 / 4) * x j ≤ (x + t • h) j := by
      have h1 := (abs_le.mp htj).1
      have hx0 : 0 < x j := hx j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hdj : |d j| = (1 / 2) * |h j| := by
      simp [d, abs_mul]
    have hx0 : 0 < x j := hx j
    have h1 : (1 / 2) * |h j| ≤ (1 / 2) * x j := by
      exact mul_le_mul_of_nonneg_left (hh j) (by norm_num)
    have h2 : (1 / 2) * x j ≤ (3 / 4) * x j := by linarith
    linarith
  have hcurv : iteratedDeriv 2 (fun s : ℝ => C ((x + t • h) + s • d)) 0 ≤
      L ^ 2 * C (x + t • h) := hC.2.2.2.2 (x + t • h) hy d hd
  have hfun : (fun s : ℝ => C ((x + t • h) + s • d)) =
      fun s : ℝ => (fun u : ℝ => C (x + u • h)) (t + (1 / 2) * s) := by
    funext s
    congr 1
    ext j
    simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show s * ((1 / 2) * h j) = t * h j + s * ((1 / 2) * h j) - t * h j by ring]
    ring_nf
  have hscale : iteratedDeriv 2 (fun s : ℝ => C ((x + t • h) + s • d)) 0 =
      (1 / 2 : ℝ) ^ 2 * iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) t := by
    rw [hfun]
    exact iteratedDeriv_two_comp_affine (fun u : ℝ => C (x + u • h)) t (1 / 2)
  rw [hscale] at hcurv
  nlinarith [hcurv]

lemma smooth_line_contDiffOn {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    ContDiffOn ℝ 2 (fun u : ℝ => C (x + u • h)) (uIcc 0 a) := by
  have hmaps : Set.MapsTo (fun u : ℝ => x + u • h) (uIcc 0 a) (posOrthant (J := J)) := by
    intro u hu
    have huabs : |u| ≤ 1 / 2 := by
      have hu' : u ∈ Set.Icc (min 0 a) (max 0 a) := by
        simpa [Set.uIcc, min_eq_left ha0, max_eq_right ha0] using hu
      have h1 : -a ≤ u := by
        have : min 0 a = 0 := min_eq_left ha0
        linarith [hu'.1]
      have h2 : u ≤ a := by
        have : max 0 a = a := max_eq_right ha0
        linarith [hu'.2]
      rw [abs_le]
      constructor <;> linarith
    exact mem_posOrthant_of_line hx hh huabs
  have hcomp := hC.2.1.comp (contDiff_line_map x h).contDiffOn hmaps
  simpa [Function.comp_def] using hcomp

lemma taylor_line_expansion {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : ContDiffOn ℝ 2 g (uIcc 0 a))
    (hg0 : ContDiffAt ℝ 1 g 0) :
    ∃ ξ ∈ Set.Ioo 0 a,
      g a = g 0 + a * deriv g 0 + (a ^ 2 / 2) * iteratedDeriv 2 g ξ := by
  have hui : uIcc 0 a = Icc 0 a := uIcc_of_le ha.le
  have hg' : ContDiffOn ℝ 2 g (uIcc 0 a) := hg
  obtain ⟨ξ, hξmem, hξeq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := a) (x₀ := 0) (n := 1)
      (by linarith) hg'
  have hξmem' : ξ ∈ Ioo 0 a := by
    simpa [Set.uIoo_of_le ha.le] using hξmem
  refine ⟨ξ, hξmem', ?_⟩
  have hself : taylorWithinEval g 1 (uIcc 0 a) 0 a = g 0 + a * deriv g 0 := by
    rw [show (1 : ℕ) = 0 + 1 by norm_num, taylorWithinEval_succ]
    rw [taylor_within_zero_eval]
    have hwithin := iteratedDerivWithin_eq_iteratedDeriv (f := g) (s := uIcc 0 a)
      (n := 1) (x := 0) (by
        rw [hui]
        exact uniqueDiffOn_Icc ha) (by simpa using hg0) (by simp [hui, ha.le])
    rw [hwithin, iteratedDeriv_one]
    norm_num
  rw [hself] at hξeq
  rw [Nat.factorial] at hξeq
  norm_num at hξeq
  have hξeq' : g a - (g 0 + a * deriv g 0) = iteratedDeriv 2 g ξ * a ^ 2 / 2 := by
    simpa [sub_zero, mul_comm] using hξeq
  linarith

/-- Taylor expansion along a line from a positive point, with a positive step
`t ≤ 1/(4L)`. -/
lemma line_taylor_pos {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / (4 * L)) :
    ∃ ξ ∈ Set.Ioo 0 t,
      C (x + t • h) =
        C x + t * (∑ j, costGrad C x j * h j) +
          (t ^ 2 / 2) * iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ := by
  have hL : 1 ≤ L := hC.1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ht12 : t ≤ 1 / 2 := by
    calc
      t ≤ 1 / (4 * L) := ht
      _ ≤ 1 / 4 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith
      _ ≤ 1 / 2 := by norm_num
  have hg : ContDiffOn ℝ 2 (fun u : ℝ => C (x + u • h)) (uIcc 0 t) :=
    smooth_line_contDiffOn hC x hx h hh ht0.le ht12
  have hCx := smooth_contDiffAt_of_mem_posOrthant hC hx
  have hg0 : ContDiffAt ℝ 1 (fun u : ℝ => C (x + u • h)) 0 := by
    have hline : ContDiffAt ℝ 2 (fun s : ℝ => C (x + s • h)) 0 := by
      have := contDiffAt_line C x h 0 (by simpa using hCx)
      simpa using this
    exact hline.of_le (by norm_num)
  obtain ⟨ξ, hξmem, hξeq⟩ := taylor_line_expansion ht0 hg hg0
  refine ⟨ξ, hξmem, ?_⟩
  have hderiv0 : deriv (fun u : ℝ => C (x + u • h)) 0 =
      ∑ j, costGrad C x j * h j := by
    have hpt : x + (0 : ℝ) • h = x := by simp
    have := deriv_line_eq C x h 0 (by simpa [hpt] using hCx)
    simpa [hpt] using this
  rw [hξeq, hderiv0]
  simp

lemma smooth_line_convex_le_max {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {a s : ℝ} (ha0 : 0 ≤ a) (ha12 : a ≤ 1 / 2) (hs : s ∈ uIcc 0 a) :
    C (x + s • h) ≤ max (C x) (C (x + a • h)) := by
  have hconv := hC.2.2.2.1
  have hapos : x + a • h ∈ posOrthant (J := J) := by
    apply mem_posOrthant_of_line hx hh
    rw [abs_of_nonneg ha0]
    exact le_trans ha12 (by norm_num)
  have hsabs : |s| ≤ 1 / 2 := by
    have hs' : s ∈ Icc (min 0 a) (max 0 a) := by
      simpa [Set.uIcc, min_eq_left ha0, max_eq_right ha0] using hs
    have h1 : -a ≤ s := by
      have hmin : min 0 a = 0 := min_eq_left ha0
      linarith [hs'.1]
    have h2 : s ≤ a := by
      have hmax : max 0 a = a := max_eq_right ha0
      linarith [hs'.2]
    rw [abs_le]
    constructor <;> linarith
  have hspos : x + s • h ∈ posOrthant (J := J) := mem_posOrthant_of_line hx hh hsabs
  by_cases haeq : a = 0
  · have hs' : s ∈ Icc (min 0 a) (max 0 a) := by
      simpa [Set.uIcc, min_eq_left ha0, max_eq_right ha0] using hs
    have hs0 : s = 0 := by
      have h1 : s ≤ a := by
        have hmax : max 0 a = a := max_eq_right ha0
        linarith [hs'.2]
      have h2 : -a ≤ s := by
        have hmin : min 0 a = 0 := min_eq_left ha0
        linarith [hs'.1]
      linarith
    subst hs0
    simp
  · have hapos0 : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haeq)
    have hs' : s ∈ Icc (min 0 a) (max 0 a) := by
      simpa [Set.uIcc, min_eq_left ha0, max_eq_right ha0] using hs
    have hs0 : 0 ≤ s := by
      have hmin : min 0 a = 0 := min_eq_left ha0
      linarith [hs'.1]
    have hsa : s ≤ a := by
      have hmax : max 0 a = a := max_eq_right ha0
      linarith [hs'.2]
    let lam : ℝ := s / a
    have hlam0 : 0 ≤ lam := div_nonneg hs0 ha0
    have hlam1 : lam ≤ 1 := (div_le_one hapos0).mpr hsa
    have hcomb : (1 - lam) • x + lam • (x + a • h) = x + s • h := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
      field_simp [haeq]
      ring
    have hmix := hconv.2 hx hapos (by linarith : (0 : ℝ) ≤ 1 - lam) hlam0
      (by ring : (1 - lam) + lam = 1)
    rw [hcomb] at hmix
    have hmix' : C (x + s • h) ≤ (1 - lam) * C x + lam * C (x + a • h) := by
      simpa [smul_eq_mul] using hmix
    have hcalc : (1 - lam) * C x + lam * C (x + a • h) ≤ max (C x) (C (x + a • h)) := by
      let M := max (C x) (C (x + a • h))
      have hMx : C x ≤ M := le_max_left _ _
      have hMa : C (x + a • h) ≤ M := le_max_right _ _
      calc
        (1 - lam) * C x + lam * C (x + a • h)
            ≤ (1 - lam) * M + lam * M := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left hMx (by linarith : 0 ≤ 1 - lam))
                (mul_le_mul_of_nonneg_left hMa hlam0)
        _ = M := by ring
    exact le_trans hmix' hcalc

lemma smooth_line_at_a_bound {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    (hS : (∑ j, costGrad C x j * h j) ≤ 0) :
    C (x + (1 / (4 * L)) • h) ≤ 2 * C x ∧
      |∑ j, costGrad C x j * h j| ≤ 5 * L * C x := by
  have hL : 1 ≤ L := hC.1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let a : ℝ := 1 / (4 * L)
  have ha0 : 0 < a := by
    dsimp [a]
    positivity
  have ha12 : a ≤ 1 / 2 := by
    dsimp [a]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨ξ, hξ, hξeq⟩ := line_taylor_pos hC x hx h hh ha0 (le_rfl : a ≤ 1 / (4 * L))
  have hξabs : |ξ| ≤ 1 / (4 * L) := by
    have h1 : 0 < ξ := hξ.1
    have h2 : ξ < a := hξ.2
    rw [abs_of_pos h1]
    exact le_of_lt h2
  have hξpos : x + ξ • h ∈ posOrthant (J := J) := by
    apply mem_posOrthant_of_line hx hh
    rw [abs_of_pos hξ.1]
    have : ξ < 1 / 4 := by
      have h2 : ξ < a := hξ.2
      have ha14 : a ≤ 1 / 4 := by
        dsimp [a]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    linarith
  have hξIcc : ξ ∈ uIcc 0 a := by
    rw [Set.uIcc_of_le ha0.le]
    exact ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
  have hconvmax := smooth_line_convex_le_max hC x hx h hh ha0.le ha12 hξIcc
  have hsec := line_second_deriv_bound hC x hx h hh ξ hξabs
  have hsec' : iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ ≤
      4 * L ^ 2 * max (C x) (C (x + a • h)) := by
    refine le_trans hsec ?_
    gcongr
  have hG : 0 ≤ C x := hC.2.2.1 x hx
  have hApos : x + a • h ∈ posOrthant (J := J) := by
    apply mem_posOrthant_of_line hx hh
    rw [abs_of_nonneg ha0.le]
    exact le_trans ha12 (by norm_num)
  have hA : 0 ≤ C (x + a • h) := hC.2.2.1 (x + a • h) hApos
  set G := C x
  set A := C (x + a • h)
  set M := max G A
  set S := ∑ j, costGrad C x j * h j
  have hξeq' : A = G + a * S + (a ^ 2 / 2) * iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ := by
    simpa [a, A, G, S] using hξeq
  have haL : a * L = 1 / 4 := by
    dsimp [a]
    field_simp [hLpos.ne']
  have hcoef : a ^ 2 / 2 * (4 * L ^ 2) = 1 / 8 := by
    dsimp [a]
    field_simp [hLpos.ne']
    ring
  have hrem : (a ^ 2 / 2) * iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ ≤
      (1 / 8) * M := by
    have hnonneg : 0 ≤ a ^ 2 / 2 := by positivity
    calc
      (a ^ 2 / 2) * iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ
          ≤ (a ^ 2 / 2) * (4 * L ^ 2 * M) := by
            exact mul_le_mul_of_nonneg_left hsec' hnonneg
      _ = (a ^ 2 / 2 * (4 * L ^ 2)) * M := by ring
      _ = (1 / 8) * M := by rw [hcoef]
  have ha_ineq : A ≤ G + a * S + (1 / 8) * M := by
    rw [hξeq']
    linarith [hrem]
  have hGnonneg : 0 ≤ G := hG
  have hAnonneg : 0 ≤ A := hA
  have hS_nonpos : S ≤ 0 := hS
  have hG_le : G ≤ 2 * G := by linarith
  have hA_le : A ≤ 2 * G := by
    by_cases hcase : G ≤ A
    · have hM : M = A := max_eq_right hcase
      have h1 : a * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le hS
      nlinarith
    · have hM : M = G := max_eq_left (le_of_not_ge hcase)
      have h1 : a * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le hS
      nlinarith
  have hM_le : M ≤ 2 * G := max_le hG_le hA_le
  have hlin : 0 ≤ G + a * S + (1 / 8) * M := le_trans hAnonneg ha_ineq
  have haS_ge : -(5 / 4) * G ≤ a * S := by nlinarith
  have hS_abs : |S| = -S := abs_of_nonpos hS_nonpos
  have hnegS_le : -S ≤ 5 * L * G := by
    have h1 : a * (-S) ≤ (5 / 4) * G := by nlinarith
    have h4L : 0 ≤ 4 * L := by positivity
    have hm := mul_le_mul_of_nonneg_left h1 h4L
    have h4La : (4 * L) * a = 1 := by
      calc
        (4 * L) * a = 4 * (a * L) := by ring
        _ = 4 * (1 / 4) := by rw [haL]
        _ = 1 := by norm_num
    calc
      -S = (4 * L) * (a * (-S)) := by
        have : (4 * L) * (a * (-S)) = (4 * L * a) * (-S) := by ring
        rw [this, h4La, one_mul]
      _ ≤ (4 * L) * ((5 / 4) * G) := hm
      _ = 5 * L * G := by ring
  refine ⟨?_, ?_⟩
  · simpa [a, A] using hA_le
  · rw [hS_abs]
    simpa [G] using hnegS_le

lemma smooth_line_deriv_abs_bound {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j) :
    |∑ j, costGrad C x j * h j| ≤ 5 * L * C x := by
  by_cases hS : (∑ j, costGrad C x j * h j) ≤ 0
  · exact (smooth_line_at_a_bound hC x hx h hh hS).2
  · have hS' : (∑ j, costGrad C x j * (-h) j) ≤ 0 := by
      have hneg : ∑ j, costGrad C x j * (-h) j = -(∑ j, costGrad C x j * h j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_neg]
      rw [hneg]
      linarith [not_le.mp hS]
    have hhneg : ∀ j, |(-h) j| ≤ x j := by
      intro j
      simpa using hh j
    have hb := (smooth_line_at_a_bound hC x hx (-h) hhneg hS').2
    have hneg : ∑ j, costGrad C x j * (-h) j = -(∑ j, costGrad C x j * h j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_neg]
    rwa [hneg, abs_neg] at hb

lemma smooth_line_max_bound_of_nonneg {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / (4 * L)) :
    C (x + t • h) ≤ 3 * C x := by
  have hL : 1 ≤ L := hC.1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  by_cases htz : t = 0
  · subst t
    simp only [zero_smul, add_zero]
    have hG : 0 ≤ C x := hC.2.2.1 x hx
    linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
    have ht12 : t ≤ 1 / 2 := by
      calc
        t ≤ 1 / (4 * L) := ht
        _ ≤ 1 / 4 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          linarith
        _ ≤ 1 / 2 := by norm_num
    have hApos : x + t • h ∈ posOrthant (J := J) := mem_posOrthant_of_line hx hh (by
      rw [abs_of_nonneg ht0]
      exact le_trans ht12 (by norm_num))
    obtain ⟨ξ, hξ, hξeq⟩ := line_taylor_pos hC x hx h hh htpos ht
    have hξIcc : ξ ∈ uIcc 0 t := by
      rw [Set.uIcc_of_le ht0]
      exact ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    have hconvmax := smooth_line_convex_le_max hC x hx h hh ht0 ht12 hξIcc
    have hξabs : |ξ| ≤ 1 / (4 * L) := by
      have h1 : 0 < ξ := hξ.1
      have h2 : ξ < t := hξ.2
      rw [abs_of_pos h1]
      exact le_of_lt (lt_of_lt_of_le h2 ht)
    have hsec := line_second_deriv_bound hC x hx h hh ξ hξabs
    set G : ℝ := C x
    set A : ℝ := C (x + t • h)
    set M : ℝ := max G A
    set S : ℝ := ∑ j, costGrad C x j * h j
    have hG : 0 ≤ G := hC.2.2.1 x hx
    have hA : 0 ≤ A := hC.2.2.1 (x + t • h) hApos
    have hMnonneg : 0 ≤ M := le_trans hG (le_max_left _ _)
    have hsecM : iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ ≤ 4 * L ^ 2 * M := by
      refine le_trans hsec ?_
      have hcm : C (x + ξ • h) ≤ M := by simpa [G, A, M] using hconvmax
      gcongr
    have hSabs : |S| ≤ 5 * L * G := by
      simpa [S, G] using smooth_line_deriv_abs_bound hC x hx h hh
    have htS_le : t * S ≤ (5 / 4) * G := by
      have h1 : S ≤ |S| := le_abs_self S
      have h2 : t * S ≤ t * |S| := mul_le_mul_of_nonneg_left h1 ht0
      have h3 : t * |S| ≤ t * (5 * L * G) :=
        mul_le_mul_of_nonneg_left hSabs ht0
      have htL : t * L ≤ 1 / 4 := by
        have hm := mul_le_mul_of_nonneg_right ht hLpos.le
        have hcalc : (1 / (4 * L)) * L = 1 / 4 := by
          field_simp [hLpos.ne']
        linarith
      have h4 : t * (5 * L * G) = 5 * (t * L) * G := by ring
      have h5 : 5 * (t * L) * G ≤ 5 * (1 / 4) * G := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htL (by norm_num)) hG
      linarith
    have hrem : (t ^ 2 / 2) * iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ ≤
        (1 / 8) * M := by
      have hnonneg : 0 ≤ t ^ 2 / 2 := by positivity
      have hml : (t ^ 2 / 2) * iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ ≤
          (t ^ 2 / 2) * (4 * L ^ 2 * M) :=
        mul_le_mul_of_nonneg_left hsecM hnonneg
      have htL0 : 0 ≤ t * L := mul_nonneg ht0 hLpos.le
      have htL : t * L ≤ 1 / 4 := by
        have hm := mul_le_mul_of_nonneg_right ht hLpos.le
        have hcalc : (1 / (4 * L)) * L = 1 / 4 := by
          field_simp [hLpos.ne']
        linarith
      have hcoef : 2 * (t * L) ^ 2 ≤ 1 / 8 := by nlinarith [htL, htL0]
      have hcoef' : (t ^ 2 / 2) * (4 * L ^ 2) = 2 * (t * L) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right hcoef hMnonneg
      calc
        (t ^ 2 / 2) * iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ
            ≤ (t ^ 2 / 2) * (4 * L ^ 2 * M) := hml
        _ = (2 * (t * L) ^ 2) * M := by rw [← hcoef']; ring
        _ ≤ (1 / 8) * M := by
          simpa [mul_assoc] using this
    have hξeq' : A = G + t * S + (t ^ 2 / 2) *
        iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ := by
      simpa [A, G, S] using hξeq
    have hAineq : A ≤ (9 / 4) * G + (1 / 8) * M := by
      rw [hξeq']
      linarith [htS_le, hrem]
    have hA_le : A ≤ 3 * G := by
      by_cases hcase : G ≤ A
      · have hM : M = A := max_eq_right hcase
        nlinarith [hAineq, hM, hG]
      · have hM : M = G := max_eq_left (le_of_not_ge hcase)
        nlinarith [hAineq, hM, hG]
    simpa [A, G] using hA_le

/-- Paper Lemma 3.2, first inequality: `‖x ∘ ∇C(x)‖₁ ≤ 5 L C(x)`. -/
theorem smooth_l1_grad_bound {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) :
    ∑ j, |x j * costGrad C x j| ≤ 5 * L * C x := by
  let d : Fin J → ℝ := fun j =>
    if 0 ≤ costGrad C x j then -x j else x j
  have hd : ∀ j, |d j| ≤ x j := by
    intro j
    have hx0 : 0 < x j := hx j
    by_cases hg : 0 ≤ costGrad C x j
    · simp [d, hg, abs_of_pos hx0]
    · have hneg : costGrad C x j < 0 := lt_of_not_ge hg
      simp [d, hg, abs_of_pos hx0]
  have hSd : ∑ j, costGrad C x j * d j =
      -(∑ j, |x j * costGrad C x j|) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hx0 : 0 < x j := hx j
    by_cases hg : 0 ≤ costGrad C x j
    · have hdj : d j = -x j := by simp [d, hg]
      have hxgnonneg : 0 ≤ x j * costGrad C x j := mul_nonneg (le_of_lt hx0) hg
      rw [hdj, abs_of_nonneg hxgnonneg]
      ring
    · have hgneg : costGrad C x j < 0 := lt_of_not_ge hg
      have hdj : d j = x j := by simp [d, hg]
      have hxgnonpos : x j * costGrad C x j < 0 := mul_neg_of_pos_of_neg hx0 hgneg
      rw [hdj, abs_of_neg hxgnonpos]
      ring
  have hSd_nonpos : ∑ j, costGrad C x j * d j ≤ 0 := by
    rw [hSd]
    have hnn : 0 ≤ ∑ j, |x j * costGrad C x j| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hbound := smooth_line_deriv_abs_bound hC x hx d hd
  rw [hSd, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)] at hbound
  exact hbound

lemma segment_mem_posOrthant {v x : Fin J → ℝ} (hv : v ∈ posOrthant)
    (hx : x ∈ posOrthant) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    v + s • (x - v) ∈ posOrthant (J := J) := by
  intro j
  have hvj : 0 < v j := hv j
  have hxj : 0 < x j := hx j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have heq : v j + s * (x j - v j) = (1 - s) * v j + s * x j := by ring
  rw [heq]
  rcases eq_or_lt_of_le hs0 with hs | hspos
  · subst s
    simpa using hvj
  · have h1 : 0 ≤ (1 - s) * v j := mul_nonneg (by linarith) (le_of_lt hvj)
    have h2 : 0 < s * x j := mul_pos hspos hxj
    linarith

lemma smooth_convexOn_segment {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    {v x : Fin J → ℝ} (hv : v ∈ posOrthant) (hx : x ∈ posOrthant) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun s : ℝ => C (v + s • (x - v))) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro s1 hs1 s2 hs2 a b ha hb hab
  have hp1 : v + s1 • (x - v) ∈ posOrthant (J := J) :=
    segment_mem_posOrthant hv hx hs1.1 hs1.2
  have hp2 : v + s2 • (x - v) ∈ posOrthant (J := J) :=
    segment_mem_posOrthant hv hx hs2.1 hs2.2
  have hcomb : v + (a * s1 + b * s2) • (x - v) =
      a • (v + s1 • (x - v)) + b • (v + s2 • (x - v)) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-(v j)) * hab
  have hconv := hC.2.2.2.1.2 hp1 hp2 ha hb hab
  rw [← hcomb] at hconv
  simpa [smul_eq_mul] using hconv

lemma smooth_bregman_nonneg {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x v : Fin J → ℝ) (hx : x ∈ posOrthant) (hv : v ∈ posOrthant) :
    0 ≤ bregman C x v := by
  have hconv := smooth_convexOn_segment hC hv hx
  have hCv : ContDiffAt ℝ 2 C v := smooth_contDiffAt_of_mem_posOrthant hC hv
  have hderiv : HasDerivAt (fun s : ℝ => C (v + s • (x - v)))
      ((fderiv ℝ C v) (x - v)) 0 := by
    have hline := hasDerivAt_line C v (x - v) 0 (by simpa using hCv)
    simpa using hline
  have hle := ConvexOn.le_slope_of_hasDerivAt hconv (by simp) (by simp)
    (by norm_num : (0 : ℝ) < 1) hderiv
  have hslope : slope (fun s : ℝ => C (v + s • (x - v))) 0 1 = C x - C v := by
    unfold slope
    simp
  rw [hslope, fderiv_eq_sum_costGrad] at hle
  simp only [Pi.sub_apply] at hle
  rw [bregman]
  linarith

lemma smooth_line_taylor_upper {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / (4 * L)) :
    C (x + t • h) ≤ C x + t * (∑ j, costGrad C x j * h j) + 6 * L ^ 2 * t ^ 2 * C x := by
  obtain ⟨ξ, hξ, hξeq⟩ := line_taylor_pos hC x hx h hh ht0 ht
  have hξabs : |ξ| ≤ 1 / (4 * L) := by
    have h1 : 0 < ξ := hξ.1
    have h2 : ξ < t := hξ.2
    rw [abs_of_pos h1]
    exact le_of_lt (lt_of_lt_of_le h2 ht)
  have hsec := line_second_deriv_bound hC x hx h hh ξ hξabs
  have hmax : C (x + ξ • h) ≤ 3 * C x :=
    smooth_line_max_bound_of_nonneg hC x hx h hh (le_of_lt hξ.1)
      (le_trans (le_of_lt hξ.2) ht)
  have hsec3 : iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ ≤
      12 * L ^ 2 * C x := by
    calc
      iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ
          ≤ 4 * L ^ 2 * C (x + ξ • h) := hsec
      _ ≤ 4 * L ^ 2 * (3 * C x) := by
        exact mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = 12 * L ^ 2 * C x := by ring
  have hrem : (t ^ 2 / 2) * iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ ≤
      6 * L ^ 2 * t ^ 2 * C x := by
    have hnonneg : 0 ≤ t ^ 2 / 2 := by positivity
    calc
      (t ^ 2 / 2) * iteratedDeriv 2 (fun u : ℝ => C (x + u • h)) ξ
          ≤ (t ^ 2 / 2) * (12 * L ^ 2 * C x) :=
            mul_le_mul_of_nonneg_left hsec3 hnonneg
      _ = 6 * L ^ 2 * t ^ 2 * C x := by ring
  rw [hξeq]
  linarith

/-- A scalar minimization lemma used in the proof of Lemma 3.2. -/
lemma scalar_min_bound {L C D S : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hineq : ∀ t : ℝ, 0 < t → t ≤ 1 / (4 * L) →
      t * S ≤ D + 6 * L ^ 2 * t ^ 2 * C) :
    S ≤ 12 * L * (Real.sqrt (C * D) + D) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hapos : 0 < 1 / (4 * L) := by positivity
  have hineq' : ∀ t : ℝ, 0 < t → t ≤ 1 / (4 * L) →
      S ≤ D / t + 6 * L ^ 2 * t * C := by
    intro t ht0 ht
    have h := hineq t ht0 ht
    have hSle : S ≤ (D + 6 * L ^ 2 * t ^ 2 * C) / t := by
      rw [le_div_iff₀ ht0]
      simpa [mul_comm] using h
    have hsplit : (D + 6 * L ^ 2 * t ^ 2 * C) / t = D / t + 6 * L ^ 2 * t * C := by
      field_simp [ht0.ne']
    rwa [hsplit] at hSle
  by_cases hD0 : D = 0
  · have hS0 : S ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hdenpos : 0 < 12 * L ^ 2 * (C + 1) := by positivity
      let t : ℝ := min (1 / (4 * L)) (ε / (12 * L ^ 2 * (C + 1)))
      have ht0 : 0 < t := lt_min hapos (div_pos hε hdenpos)
      have htle : t ≤ 1 / (4 * L) := min_le_left _ _
      have hεle : t ≤ ε / (12 * L ^ 2 * (C + 1)) := min_le_right _ _
      have hmain := hineq' t ht0 htle
      have hsmall : 6 * L ^ 2 * t * C ≤ ε := by
        have h1 : 6 * L ^ 2 * t * C ≤ 6 * L ^ 2 * (ε / (12 * L ^ 2 * (C + 1))) * C := by
          gcongr
        have h2 : 6 * L ^ 2 * (ε / (12 * L ^ 2 * (C + 1))) * C = ε * C / (2 * (C + 1)) := by
          field_simp [hLpos.ne']
          ring
        rw [h2] at h1
        have hfrac : C / (2 * (C + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        have h3 : ε * C / (2 * (C + 1)) = ε * (C / (2 * (C + 1))) := by ring
        rw [h3] at h1
        have := mul_le_mul_of_nonneg_left hfrac hε.le
        nlinarith
      have hDt0 : D / t ≤ 0 := by
        rw [hD0]
        simp
      linarith
    have hR : 12 * L * (Real.sqrt (C * D) + D) = 0 := by
      rw [hD0]
      simp
    rw [hR]
    exact hS0
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    by_cases hC0 : C = 0
    · subst C
      have hat := hineq' (1 / (4 * L)) hapos le_rfl
      have hdiv : D / (1 / (4 * L)) = 4 * L * D := by
        field_simp [hLpos.ne']
      rw [hdiv] at hat
      have hsimp : Real.sqrt (0 * D) + D = D := by simp
      rw [hsimp]
      have hle : 4 * L * D ≤ 12 * L * D := by
        have : 0 ≤ L * D := mul_nonneg hLpos.le hD
        nlinarith
      linarith
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      by_cases hsmallD : D ≤ 3 * C / 8
      · let t : ℝ := Real.sqrt (D / (6 * L ^ 2 * C))
        have ht0 : 0 < t := by
          apply Real.sqrt_pos.mpr
          positivity
        have htle : t ≤ 1 / (4 * L) := by
          have hsq : t ^ 2 = D / (6 * L ^ 2 * C) := Real.sq_sqrt (by positivity)
          have hbound : t ^ 2 ≤ (1 / (4 * L)) ^ 2 := by
            rw [hsq]
            have : D / (6 * L ^ 2 * C) ≤ (3 * C / 8) / (6 * L ^ 2 * C) := by
              gcongr
            have heq : (3 * C / 8) / (6 * L ^ 2 * C) = (1 / (4 * L)) ^ 2 := by
              field_simp [hLpos.ne', hCpos.ne']
              ring
            rw [heq] at this
            exact this
          have hnonneg : 0 ≤ 1 / (4 * L) := by positivity
          have h1 : 0 ≤ t := le_of_lt ht0
          have := Real.sqrt_le_sqrt hbound
          -- avoid; use sq_le_sq
          nlinarith [h1, hnonneg, hbound]
        have hmain := hineq' t ht0 htle
        have htsq : t ^ 2 = D / (6 * L ^ 2 * C) := Real.sq_sqrt (by positivity)
        have hterm : 6 * L ^ 2 * t * C = D / t := by
          rw [eq_div_iff ht0.ne']
          calc
            6 * L ^ 2 * t * C * t = 6 * L ^ 2 * C * t ^ 2 := by ring
            _ = 6 * L ^ 2 * C * (D / (6 * L ^ 2 * C)) := by rw [htsq]
            _ = D := by field_simp [hLpos.ne', hCpos.ne']
        have hSt : S ≤ 2 * (D / t) := by
          have := hmain
          rw [hterm] at this
          linarith
        have hDt : D / t = Real.sqrt (6 * L ^ 2 * C * D) := by
          have htval : t = Real.sqrt (D / (6 * L ^ 2 * C)) := rfl
          rw [htval]
          rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne']
          rw [← Real.sqrt_mul (x := 6 * L ^ 2 * C * D) (by positivity)]
          have hprod : (6 * L ^ 2 * C * D) * (D / (6 * L ^ 2 * C)) = D ^ 2 := by
            field_simp [hLpos.ne', hCpos.ne']
          rw [hprod, Real.sqrt_sq hDpos.le]
        have hbound_sqrt : 2 * Real.sqrt (6 * L ^ 2 * C * D) ≤
            12 * L * (Real.sqrt (C * D) + D) := by
          have hsqrtprod : Real.sqrt (6 * L ^ 2 * C * D) =
              Real.sqrt 6 * (L * Real.sqrt (C * D)) := by
            have hL2 : Real.sqrt (L ^ 2) = L := Real.sqrt_sq hLpos.le
            have h1 : 6 * L ^ 2 * C * D = 6 * (L ^ 2 * (C * D)) := by ring
            rw [h1, Real.sqrt_mul (x := 6) (by norm_num : (0:ℝ) ≤ 6)]
            rw [Real.sqrt_mul (x := L ^ 2) (by positivity : (0:ℝ) ≤ L ^ 2)]
            rw [hL2]
          rw [hsqrtprod]
          have hsqrt6 : Real.sqrt 6 ≤ 3 := by
            rw [Real.sqrt_le_iff]
            constructor <;> norm_num
          have hLnonneg : 0 ≤ L := hLpos.le
          have hCDnonneg : 0 ≤ Real.sqrt (C * D) := Real.sqrt_nonneg _
          have h1 : Real.sqrt 6 * (L * Real.sqrt (C * D)) ≤
              3 * (L * Real.sqrt (C * D)) := by
            exact mul_le_mul_of_nonneg_right hsqrt6 (mul_nonneg hLnonneg hCDnonneg)
          have h2 : 3 * (L * Real.sqrt (C * D)) ≤ 6 * (L * Real.sqrt (C * D)) := by
            nlinarith [mul_nonneg hLnonneg hCDnonneg]
          have h3 : 2 * (3 * (L * Real.sqrt (C * D))) ≤
              2 * (6 * (L * Real.sqrt (C * D))) := by gcongr
          -- 12 L sqrt(CD) ≤ 12 L (sqrt(CD)+D)
          have h4 : 12 * L * Real.sqrt (C * D) ≤
              12 * L * (Real.sqrt (C * D) + D) := by
            have : 0 ≤ 12 * L * D := by positivity
            nlinarith
          nlinarith
        calc
          S ≤ 2 * (D / t) := hSt
          _ = 2 * Real.sqrt (6 * L ^ 2 * C * D) := by rw [hDt]
          _ ≤ 12 * L * (Real.sqrt (C * D) + D) := hbound_sqrt
      · have hbigD : 3 * C / 8 < D := lt_of_not_ge hsmallD
        have hat := hineq' (1 / (4 * L)) hapos le_rfl
        have hdiv : D / (1 / (4 * L)) = 4 * L * D := by
          field_simp [hLpos.ne']
        rw [hdiv] at hat
        have hterm : 6 * L ^ 2 * (1 / (4 * L)) * C = (3 / 2) * L * C := by
          field_simp [hLpos.ne']
          ring
        rw [hterm] at hat
        have hC_le : C ≤ (8 / 3) * D := by linarith
        have hsqrtnonneg : 0 ≤ Real.sqrt (C * D) := Real.sqrt_nonneg _
        have hLDnonneg : 0 ≤ L * D := mul_nonneg hLpos.le hD
        have hmain : 4 * L * D + (3 / 2) * L * C ≤
            12 * L * (Real.sqrt (C * D) + D) := by
          have h1 : (3 / 2) * L * C ≤ (3 / 2) * L * ((8 / 3) * D) := by
            gcongr
          have h2 : (3 / 2) * L * ((8 / 3) * D) = 4 * L * D := by ring
          rw [h2] at h1
          have h3 : 4 * L * D + (3 / 2) * L * C ≤ 8 * L * D := by linarith
          have h4 : 8 * L * D ≤ 12 * L * (Real.sqrt (C * D) + D) := by
            have hsq : 0 ≤ 12 * L * Real.sqrt (C * D) := by positivity
            nlinarith
          linarith
        linarith

/-- Paper Lemma 3.2, second inequality, with the explicit absolute constant
`12`: `‖x ∘ (∇C(x) − ∇C(v))‖₁ ≤ 12 L (√(C x · D_C(x,v)) + D_C(x,v))`. -/
theorem smooth_l1_grad_diff_bound {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x v : Fin J → ℝ) (hx : x ∈ posOrthant) (hv : v ∈ posOrthant) :
    ∑ j, |x j * (costGrad C x j - costGrad C v j)| ≤
      12 * L * (Real.sqrt (C x * bregman C x v) + bregman C x v) := by
  have hL : 1 ≤ L := hC.1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hDnonneg : 0 ≤ bregman C x v := smooth_bregman_nonneg hC x v hx hv
  let diff : Fin J → ℝ := fun j => costGrad C x j - costGrad C v j
  let h : Fin J → ℝ := fun j => if 0 ≤ diff j then -x j else x j
  have hh : ∀ j, |h j| ≤ x j := by
    intro j
    have hx0 : 0 < x j := hx j
    by_cases hd : 0 ≤ diff j
    · have hhj : h j = -x j := by simp [h, hd]
      rw [hhj, abs_neg, abs_of_pos hx0]
    · have hhj : h j = x j := by simp [h, hd]
      rw [hhj, abs_of_pos hx0]
  have hsum : ∑ j, diff j * h j = -(∑ j, |x j * diff j|) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hx0 : 0 < x j := hx j
    by_cases hd : 0 ≤ diff j
    · have hhj : h j = -x j := by simp [h, hd]
      have hnonneg : 0 ≤ x j * diff j := mul_nonneg (le_of_lt hx0) hd
      rw [hhj, abs_of_nonneg hnonneg]
      ring
    · have hdneg : diff j < 0 := lt_of_not_ge hd
      have hhj : h j = x j := by simp [h, hd]
      have hnonpos : x j * diff j < 0 := mul_neg_of_pos_of_neg hx0 hdneg
      rw [hhj, abs_of_neg hnonpos]
      ring
  have hSexpand : (∑ j, |x j * (costGrad C x j - costGrad C v j)|) =
      (∑ j, costGrad C v j * h j) - (∑ j, costGrad C x j * h j) := by
    have hSdef : (∑ j, |x j * (costGrad C x j - costGrad C v j)|) =
        ∑ j, |x j * diff j| := by simp [diff]
    calc
      (∑ j, |x j * (costGrad C x j - costGrad C v j)|)
          = -(∑ j, diff j * h j) := by rw [hSdef, hsum]; ring
      _ = ∑ j, -(diff j * h j) := by rw [Finset.sum_neg_distrib]
      _ = ∑ j, (costGrad C v j * h j - costGrad C x j * h j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [diff]
        ring
      _ = (∑ j, costGrad C v j * h j) - (∑ j, costGrad C x j * h j) := by
        rw [Finset.sum_sub_distrib]
  have hineq : ∀ t : ℝ, 0 < t → t ≤ 1 / (4 * L) →
      t * (∑ j, |x j * (costGrad C x j - costGrad C v j)|) ≤
        bregman C x v + 6 * L ^ 2 * t ^ 2 * C x := by
    intro t ht0 ht
    have ht12 : t ≤ 1 / 2 := by
      calc
        t ≤ 1 / (4 * L) := ht
        _ ≤ 1 / 4 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          linarith
        _ ≤ 1 / 2 := by norm_num
    have hpoint_pos : x + t • h ∈ posOrthant (J := J) := by
      apply mem_posOrthant_of_line hx hh
      rw [abs_of_pos ht0]
      exact le_trans ht12 (by norm_num)
    have hup := smooth_line_taylor_upper hC x hx h hh ht0 ht
    have htan := smooth_bregman_nonneg hC (x + t • h) v hpoint_pos hv
    have hsum_v : ∑ j, costGrad C v j * ((x + t • h) j - v j) =
        ∑ j, costGrad C v j * (x j - v j) +
          t * ∑ j, costGrad C v j * h j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have htan' : C v + ((∑ j, costGrad C v j * (x j - v j)) +
        t * ∑ j, costGrad C v j * h j) ≤ C (x + t • h) := by
      rw [← hsum_v]
      rw [bregman] at htan
      linarith
    rw [bregman]
    rw [hSexpand, mul_sub]
    linarith
  exact scalar_min_bound (L := L) (C := C x) (D := bregman C x v)
    (S := ∑ j, |x j * (costGrad C x j - costGrad C v j)|)
    hL (hC.2.2.1 x hx) hDnonneg hineq

/-- The intermediate estimate in the proof of Lemma 3.2 (used by module P6):
for `|h j| ≤ x j` and `|t| ≤ 1 / (4 L)`, `C (x + t • h) ≤ 3 C x`. -/
theorem smooth_line_max_bound {L : ℝ} {C : (Fin J → ℝ) → ℝ} (hC : SmoothBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    (t : ℝ) (ht : |t| ≤ 1 / (4 * L)) :
    C (x + t • h) ≤ 3 * C x := by
  by_cases ht0 : 0 ≤ t
  · exact smooth_line_max_bound_of_nonneg hC x hx h hh ht0 (le_trans (le_abs_self t) ht)
  · have htneg : t < 0 := lt_of_not_ge ht0
    have hnegpos : 0 < -t := by linarith
    have ht' : -t ≤ 1 / (4 * L) := by
      rw [abs_of_neg htneg] at ht
      exact ht
    have hhneg : ∀ j, |(-h) j| ≤ x j := by
      intro j
      simpa using hh j
    have := smooth_line_max_bound_of_nonneg hC x hx (-h) hhneg (le_of_lt hnegpos) ht'
    have hpoint : x + (-t) • (-h) = x + t • h := by
      ext j
      simp [Pi.smul_apply]
    rwa [hpoint] at this

lemma iteratedDeriv_two_affine (c b : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => c + s * b) 0 = 0 := by
  rw [iteratedDeriv_two_eq]
  have hd : deriv (fun s : ℝ => c + s * b) = fun _ => b := by
    funext s
    have hfun : (fun s : ℝ => c + s * b) = fun s => c + b * s := by
      funext s
      ring
    rw [hfun]
    rw [deriv_const_add]
    have := deriv_const_mul_field (u := b) (v := fun s : ℝ => s) (x := s)
    simpa using this
  rw [hd, deriv_const]

/-- A linear cost `x ↦ Σ_j a_j x_j` with nonnegative coefficients satisfies the
curvature bound with `L = 1`. -/
theorem smooth_linear_cost_curvatureBound (a : Fin J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    SmoothBound 1 (fun x => ∑ j, a j * x j) := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · have hcont : ContDiffOn ℝ 2 (fun x : Fin J → ℝ => ∑ j, a j * x j)
        (posOrthant (J := J)) := by
      fun_prop
    exact hcont
  · intro x hx
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (le_of_lt (hx j))
  · refine ⟨posOrthant_convex, ?_⟩
    intro x hx y hy aa bb haa hbb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hLHS : (∑ j, a j * (aa * x j + bb * y j)) =
        aa * (∑ j, a j * x j) + bb * (∑ j, a j * y j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hLHS]
  · intro x hx h hh
    have hline : (fun s : ℝ => (fun x => ∑ j, a j * x j) (x + s • h)) =
        fun s : ℝ => (∑ j, a j * x j) + s * (∑ j, a j * h j) := by
      funext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hline, iteratedDeriv_two_affine]
    have hnonneg : 0 ≤ ∑ j, a j * x j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (le_of_lt (hx j))
    simpa using hnonneg

/-- A finite sum of costs each satisfying the curvature bound `L` again satisfies
it.  In particular this covers the total cost `Σ_B C_B` of block costs on
disjoint coordinates. -/
theorem smooth_curvatureBound_finsum {ι : Type*} [Fintype ι] {L : ℝ} (hL : 1 ≤ L)
    {C : ι → (Fin J → ℝ) → ℝ} (h : ∀ i, SmoothBound L (C i)) :
    SmoothBound L (fun x => ∑ i, C i x) := by
  let F : (Fin J → ℝ) → ℝ := fun x => ∑ i, C i x
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · have hcont : ContDiffOn ℝ 2 F (posOrthant (J := J)) := by
      dsimp [F]
      exact ContDiffOn.sum fun i _ => (h i).2.1
    exact hcont
  · intro x hx
    exact Finset.sum_nonneg fun i _ => (h i).2.2.1 x hx
  · refine ⟨posOrthant_convex, ?_⟩
    intro x hx y hy aa bb haa hbb hab
    simp only [F, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := (h i).2.2.2.1.2 hx hy haa hbb hab
    simpa [smul_eq_mul] using hi
  · intro x hx d hd
    have hline_eq : iteratedDeriv 2 (fun s : ℝ => F (x + s • d)) 0 =
        ∑ i, iteratedDeriv 2 (fun s : ℝ => C i (x + s • d)) 0 := by
      let f : ι → ℝ → ℝ := fun i s => C i (x + s • d)
      have hcd : ∀ i ∈ Finset.univ, ContDiffAt ℝ 2 (f i) 0 := by
        intro i _
        have hfx : ContDiffAt ℝ 2 (C i) x := smooth_contDiffAt_of_mem_posOrthant (h i) hx
        have := contDiffAt_line (C i) x d 0 (by simpa using hfx)
        simpa [f] using this
      have hsum := iteratedDeriv_fun_sum (I := Finset.univ) (f := f)
        (x := 0) (n := 2) hcd
      have hsum' : iteratedDeriv 2 (fun z : ℝ => ∑ i ∈ Finset.univ, f i z) 0 =
          ∑ i ∈ Finset.univ, iteratedDeriv 2 (f i) 0 := hsum
      simpa [F, f] using hsum'
    rw [hline_eq]
    calc
      ∑ i, iteratedDeriv 2 (fun s : ℝ => C i (x + s • d)) 0
          ≤ ∑ i, L ^ 2 * C i x := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact (h i).2.2.2.2 x hx d hd
      _ = L ^ 2 * F x := by
        dsimp [F]
        rw [Finset.mul_sum]

end BlockFlow.Gen.Curvature

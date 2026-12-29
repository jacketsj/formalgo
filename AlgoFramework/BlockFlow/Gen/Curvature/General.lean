import BlockFlow.Gen.Piecewise.Curvature

/-! # Piecewise curvature through the framework's public API

The conjunction keeps the established projections for the lower
bound on L, interior smoothness, nonnegativity, and convexity.
Interior smoothness is now C¹ and the final field describes
smooth pieces of each positive line segment. The paper's
pointwise Eq. (2) and finite-piece contract are equivalent.
-/
namespace BlockFlow.Gen.Curvature

open Set

variable {J : ℕ}

/-- The paper's curvature contract, with finite exceptional points
on each positive line segment and C¹ regularity on the interior. -/
def CurvatureBound (L : ℝ) (C : (Fin J → ℝ) → ℝ) : Prop :=
  1 ≤ L ∧
    ContDiffOn ℝ 1 C (posOrthant (J := J)) ∧
    (∀ x, x ∈ posOrthant (J := J) → 0 ≤ C x) ∧
    ConvexOn ℝ (posOrthant (J := J)) C ∧
    ∀ x h a b, Piecewise.PositiveSegment x h a b →
      ∃ bad : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ bad →
        ContDiffAt ℝ 2 (fun s : ℝ => C (x+s•h)) t ∧
        ∀ k : ℝ, 0 < k → (∀ j, |h j| ≤ k*(x+t•h) j) →
          iteratedDeriv 2 (fun s : ℝ => C (x+s•h)) t ≤ (k*L)^2*C (x+t•h)

namespace CurvatureBound

variable {L L' : ℝ} {C : (Fin J → ℝ) → ℝ}

theorem to_piecewise (h : CurvatureBound L C) : Piecewise.CurvatureBound L C :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem of_piecewise (h : Piecewise.CurvatureBound L C) : CurvatureBound L C :=
  ⟨h.one_le,h.c1,h.nonneg,h.convex,h.pieces⟩

theorem of_smooth (h : SmoothBound L C) : CurvatureBound L C :=
  of_piecewise (Piecewise.CurvatureBound.of_smooth h)

theorem iff_paper :
    CurvatureBound L C ↔
      (1 ≤ L ∧ ContDiffOn ℝ 1 C posOrthant ∧ (∀ x ∈ posOrthant, 0 ≤ C x) ∧
        ConvexOn ℝ posOrthant C ∧ Piecewise.LineRegular C ∧ Piecewise.SmoothEq2 L C) :=
  ⟨fun h => Piecewise.CurvatureBound.iff_paper.mp h.to_piecewise,
    fun h => of_piecewise (Piecewise.CurvatureBound.iff_paper.mpr h)⟩

theorem of_paper (hL : 1 ≤ L) (hc : ContDiffOn ℝ 1 C posOrthant)
    (hn : ∀ x ∈ posOrthant, 0 ≤ C x) (hv : ConvexOn ℝ posOrthant C)
    (hr : Piecewise.LineRegular C) (he : Piecewise.SmoothEq2 L C) : CurvatureBound L C :=
  of_piecewise (Piecewise.CurvatureBound.of_paper hL hc hn hv hr he)

theorem lineRegular (h : CurvatureBound L C) : Piecewise.LineRegular C :=
  h.to_piecewise.lineRegular

theorem smoothEq2 (h : CurvatureBound L C) : Piecewise.SmoothEq2 L C :=
  h.to_piecewise.smoothEq2

-- Sketch: Increase the relative coefficient on the same smooth
-- pieces, using the nonnegative cost value there.
theorem mono (h : CurvatureBound L C) (hL : L ≤ L') : CurvatureBound L' C := by
  refine ⟨h.1.trans hL,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro x d a b hs
  obtain ⟨bad,hbad⟩ := h.2.2.2.2 x d a b hs
  refine ⟨bad,fun t ht htb => ⟨(hbad t ht htb).1,?_⟩⟩
  intro k hk hd
  have hkl := mul_le_mul_of_nonneg_left hL hk.le
  have hcoeff := pow_le_pow_left₀ (mul_nonneg hk.le (zero_lt_one.trans_le h.1).le) hkl 2
  exact ((hbad t ht htb).2 k hk hd).trans
    (mul_le_mul_of_nonneg_right hcoeff (h.2.2.1 _ (hs t ⟨ht.1.le,ht.2.le⟩)))

end CurvatureBound

variable {L : ℝ} {C : (Fin J → ℝ) → ℝ}

lemma contDiffAt_of_mem_posOrthant (hC : CurvatureBound L C) {x : Fin J → ℝ}
    (hx : x ∈ posOrthant) : ContDiffAt ℝ 1 C x :=
  hC.to_piecewise.contDiffAt1 hx

lemma hasFDerivAt_of_mem_posOrthant (hC : CurvatureBound L C) {x : Fin J → ℝ}
    (hx : x ∈ posOrthant) : HasFDerivAt C (fderiv ℝ C x) x :=
  ((contDiffAt_of_mem_posOrthant hC hx).differentiableAt (by norm_num)).hasFDerivAt

/-- Directional derivative rule with only the C¹ hypothesis. -/
lemma hasDerivAt_line_c1 (C : (Fin J → ℝ) → ℝ) (x h : Fin J → ℝ) (t : ℝ)
    (hc : ContDiffAt ℝ 1 C (x + t • h)) :
    HasDerivAt (fun s : ℝ => C (x+s•h)) ((fderiv ℝ C (x+t•h)) h) t := by
  have hl : HasDerivAt (fun s : ℝ => x+s•h) h t := by
    simpa using ((hasDerivAt_id' t).smul_const h).const_add x
  exact (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hl

lemma deriv_line_eq_c1 (C : (Fin J → ℝ) → ℝ) (x h : Fin J → ℝ) (t : ℝ)
    (hc : ContDiffAt ℝ 1 C (x + t • h)) :
    deriv (fun s : ℝ => C (x+s•h)) t = ∑ j, costGrad C (x+t•h) j*h j := by
  rw [(hasDerivAt_line_c1 C x h t hc).deriv,fderiv_eq_sum_costGrad]

lemma line_contDiffOn (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    ContDiffOn ℝ 1 (fun u : ℝ => C (x+u•h)) (uIcc 0 a) := by
  intro t ht
  rw [uIcc_of_le ha0] at ht
  exact (hC.to_piecewise.line_c1 x h t
    (Piecewise.segment_positive hx hh ha t ht)).contDiffWithinAt

lemma line_convex_le_max (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {a s : ℝ} (ha0 : 0 ≤ a) (ha12 : a ≤ 1 / 2) (hs : s ∈ uIcc 0 a) :
    C (x + s • h) ≤ max (C x) (C (x + a • h)) := by
  rw [uIcc_of_le ha0] at hs
  exact Piecewise.line_convex_le_max hC.to_piecewise x hx h hh ha12 hs

lemma line_at_a_bound (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    (hS : (∑ j, costGrad C x j * h j) ≤ 0) :
    C (x + (1 / (4 * L)) • h) ≤ 2 * C x ∧
      |∑ j, costGrad C x j * h j| ≤ 5 * L * C x :=
  Piecewise.line_at_a_bound hC.to_piecewise x hx h hh hS

lemma line_deriv_abs_bound (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j) :
    |∑ j, costGrad C x j * h j| ≤ 5 * L * C x :=
  Piecewise.line_deriv_abs_bound hC.to_piecewise x hx h hh

lemma line_max_bound_of_nonneg (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / (4 * L)) :
    C (x + t • h) ≤ 3 * C x :=
  Piecewise.line_max_bound_of_nonneg hC.to_piecewise x hx h hh ht0 ht

theorem l1_grad_bound (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) :
    ∑ j, |x j * costGrad C x j| ≤ 5 * L * C x :=
  Piecewise.l1_grad_bound hC.to_piecewise x hx

lemma convexOn_segment (hC : CurvatureBound L C)
    {v x : Fin J → ℝ} (hv : v ∈ posOrthant) (hx : x ∈ posOrthant) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun s : ℝ => C (v + s • (x - v))) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro s1 hs1 s2 hs2 a b ha hb hab
  have hp1 := segment_mem_posOrthant hv hx hs1.1 hs1.2
  have hp2 := segment_mem_posOrthant hv hx hs2.1 hs2.2
  have hcomb : v + (a * s1 + b * s2) • (x - v) =
      a • (v + s1 • (x - v)) + b • (v + s2 • (x - v)) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-(v j)) * hab
  have hconv := hC.2.2.2.1.2 hp1 hp2 ha hb hab
  rw [← hcomb] at hconv
  simpa only [smul_eq_mul] using hconv

lemma bregman_nonneg (hC : CurvatureBound L C)
    (x v : Fin J → ℝ) (hx : x ∈ posOrthant) (hv : v ∈ posOrthant) :
    0 ≤ bregman C x v :=
  Piecewise.bregman_nonneg hC.to_piecewise x v hx hv

lemma line_taylor_upper (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / (4 * L)) :
    C (x + t • h) ≤ C x + t * (∑ j, costGrad C x j * h j) + 6 * L ^ 2 * t ^ 2 * C x :=
  Piecewise.line_taylor_upper hC.to_piecewise x hx h hh ht0 ht

theorem l1_grad_diff_bound (hC : CurvatureBound L C)
    (x v : Fin J → ℝ) (hx : x ∈ posOrthant) (hv : v ∈ posOrthant) :
    ∑ j, |x j * (costGrad C x j - costGrad C v j)| ≤
      12 * L * (Real.sqrt (C x * bregman C x v) + bregman C x v) :=
  Piecewise.l1_grad_diff_bound hC.to_piecewise x v hx hv

theorem line_max_bound (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    (t : ℝ) (ht : |t| ≤ 1 / (4 * L)) : C (x + t • h) ≤ 3 * C x :=
  Piecewise.line_max_bound hC.to_piecewise x hx h hh t ht

theorem linear_cost_curvatureBound (a : Fin J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    CurvatureBound 1 (fun x => ∑ j, a j * x j) :=
  CurvatureBound.of_smooth (smooth_linear_cost_curvatureBound a ha)

theorem curvatureBound_finsum {ι : Type*} [Fintype ι] {L : ℝ} (hL : 1 ≤ L)
    {C : ι → (Fin J → ℝ) → ℝ} (h : ∀ i, CurvatureBound L (C i)) :
    CurvatureBound L (fun x => ∑ i, C i x) :=
  CurvatureBound.of_piecewise (Piecewise.curvatureBound_finsum hL (fun i => (h i).to_piecewise))

end BlockFlow.Gen.Curvature

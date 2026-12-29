import BlockFlow.Gen.Piecewise.Basic
import BlockFlow.Gen.Piecewise.Taylor

/-! # Piecewise Taylor bounds on short relative directions

Convexity bounds the cost inside the short segment by its
two endpoints. Scaling the direction by one half gives an
upper bound on the second derivative on each smooth piece.
The finite-breakpoint Taylor inequality combines the two facts.
-/
namespace BlockFlow.Gen.Piecewise

open Set
open Curvature (posOrthant costGrad mem_posOrthant_of_line)

variable {J : ℕ} {L : ℝ} {C : (Fin J → ℝ) → ℝ}

theorem short_le_quarter (hL : 1 ≤ L) : 1 / (4 * L) ≤ (1/4 : ℝ) :=
  div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

theorem short_mul_le (hL : 1 ≤ L) {t : ℝ} (ht : t ≤ 1 / (4 * L)) :
    t*L ≤ 1/4 := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hm := mul_le_mul_of_nonneg_right ht hl.le
  have he : 1 / (4 * L)*L = 1/4 := by field_simp
  rwa [he] at hm

-- Sketch: Moving by at most half of the relative direction
-- leaves at least half of every initial coordinate.
theorem relative_factor_two {x h : Fin J → ℝ}
    (_hx : x ∈ posOrthant) (hh : ∀ j, |h j| ≤ x j)
    {t : ℝ} (ht : |t| ≤ 1 / 2) : ∀ j, |h j| ≤ 2*(x+t•h) j := by
  intro j
  have hb : |t*h j| ≤ (1 / 2)*x j := by
    rw [abs_mul]
    exact mul_le_mul ht (hh j) (abs_nonneg _) (by norm_num)
  have hl := (abs_le.mp hb).1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith [hh j]

theorem segment_positive {x h : Fin J → ℝ} (hx : x ∈ posOrthant)
    (hh : ∀ j, |h j| ≤ x j) {a : ℝ} (ha : a ≤ 1 / 2) :
    PositiveSegment x h 0 a := by
  intro t ht
  exact mem_posOrthant_of_line hx hh (by rw [abs_of_nonneg ht.1]; exact ht.2.trans ha)

-- Sketch: Express the interior point as a convex combination
-- of the two endpoints, which are both positive.
theorem line_convex_le_max (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {a s : ℝ} (ha : a ≤ 1 / 2) (hs : s ∈ Icc 0 a) :
    C (x+s•h) ≤ max (C x) (C (x+a•h)) := by
  have ha0 := hs.1.trans hs.2
  by_cases haz : a = 0
  · subst a
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simp [hs0]
  have hap : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haz)
  have hy : x+a•h ∈ posOrthant :=
    segment_positive hx hh ha a ⟨ha0,le_rfl⟩
  let l := s/a
  have hl0 : 0 ≤ l := div_nonneg hs.1 ha0
  have hl1 : l ≤ 1 := (div_le_one hap).mpr hs.2
  have he : (1-l)•x + l•(x+a•h) = x+s•h := by
    ext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,l]
    field_simp
    ring
  have hc := hC.convex.2 hx hy (sub_nonneg.mpr hl1) hl0 (by ring : 1-l+l=1)
  rw [he] at hc
  change C (x+s•h) ≤ (1-l)*C x+l*C (x+a•h) at hc
  calc
    _ ≤ _ := hc
    _ ≤ (1-l)*max (C x) (C (x+a•h))+l*max (C x) (C (x+a•h)) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hl1))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hl0)
    _ = _ := by ring

-- Sketch: On each smooth subinterval, the curvature hypothesis
-- bounds the second derivative by 4 L² times the endpoint
-- maximum. Continuous differentiability handles the exceptional
-- points through the Taylor comparison.
theorem line_taylor_max (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / (4 * L)) :
    C (x+a•h) ≤ C x+a*(∑ j, costGrad C x j*h j)+
      2*L^2*a^2*max (C x) (C (x+a•h)) := by
  let g : ℝ → ℝ := fun s=>C (x+s•h)
  have ha12 : a ≤ 1 / 2 := (ha.trans (short_le_quarter hC.one_le)).trans (by norm_num)
  have hseg := segment_positive hx hh ha12
  obtain ⟨bad,hbad⟩ := hC.pieces x h 0 a hseg
  have h1 (s : ℝ) (hs : s ∈ Icc 0 a) : ContDiffAt ℝ 1 g s :=
    hC.line_c1 x h s (hseg s hs)
  have h2 (s : ℝ) (hs : s ∈ Ioo 0 a) (hb : s ∉ bad) :
      ContDiffAt ℝ 2 g s ∧
      iteratedDeriv 2 g s ≤ 4*L^2*max (C x) (C (x+a•h)) := by
    obtain ⟨hsmooth,hsec⟩ := hbad s hs hb
    refine ⟨hsmooth,?_⟩
    have hs' : s ∈ Icc 0 a := ⟨hs.1.le,hs.2.le⟩
    have hdir := relative_factor_two hx hh
      (show |s| ≤ 1 / 2 by rw [abs_of_nonneg hs'.1]; exact hs'.2.trans ha12)
    have hc := hsec 2 (by norm_num) hdir
    calc
      _ ≤ (2*L)^2*C (x+s•h) := hc
      _ ≤ (2*L)^2*max (C x) (C (x+a•h)) :=
        mul_le_mul_of_nonneg_left (line_convex_le_max hC x hx h hh ha12 hs') (sq_nonneg _)
      _ = _ := by ring
  have ht := taylor_upper bad ha0 h1 h2
  have hzero : g 0 = C x := by simp [g]
  have hd : deriv g 0 = ∑ j, costGrad C x j*h j := hC.deriv_line_zero x h hx
  rw [hzero,hd,sub_zero] at ht
  calc
    _ ≤ _ := ht
    _ = _ := by ring

end BlockFlow.Gen.Piecewise

import BlockFlow.Gen.Piecewise.Lines

/-! # Local cost and directional gradient bounds

The endpoint Taylor estimate suffices for the same constants as
the globally C² argument. A descending direction gives a bound
on its initial slope, and arbitrary short directions then stay
below three times the initial cost.
-/
namespace BlockFlow.Gen.Piecewise

open Curvature (posOrthant costGrad)

variable {J : ℕ} {L : ℝ} {C : (Fin J → ℝ) → ℝ}

-- Sketch: At a=1/(4L), the Taylor coefficient of the endpoint
-- maximum is 1/8. A nonpositive initial slope bounds the upper
-- endpoint by twice the initial value; nonnegativity then bounds
-- the magnitude of the initial slope by 5 L times the value.
theorem line_at_a_bound (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    (hS : (∑ j, costGrad C x j * h j) ≤ 0) :
    C (x + (1 / (4 * L)) • h) ≤ 2*C x ∧ |∑ j, costGrad C x j*h j| ≤ 5*L*C x := by
  have hL : 0 < L := zero_lt_one.trans_le hC.one_le
  let a : ℝ := 1 / (4 * L)
  let G := C x
  let A := C (x+a•h)
  let S := ∑ j, costGrad C x j*h j
  let M := max G A
  have ha : 0 < a := by dsimp [a]; positivity
  have ha12 : a ≤ 1 / 2 := (short_le_quarter hC.one_le).trans (by norm_num)
  have hG : 0 ≤ G := hC.nonneg x hx
  have hA : 0 ≤ A := hC.nonneg _ (segment_positive hx hh ha12 a ⟨ha.le,le_rfl⟩)
  have haS : a*S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hS
  have hcoef : 2*L^2*a^2 = 1/8 := by dsimp [a]; field_simp; ring
  have hT : A ≤ G+a*S+2*L^2*a^2*M :=
    line_taylor_max hC x hx h hh ha.le le_rfl
  rw [hcoef] at hT
  have hA2 : A ≤ 2*G := by
    rcases le_total G A with h | h
    · rw [show M = A from max_eq_right h] at hT
      linarith
    · linarith
  have hM : M ≤ 2*G := max_le (by linarith) hA2
  have hneg : a*(-S) ≤ (5/4)*G := by linarith only [hT,hM,hA]
  have hdiv : -S/(4*L) ≤ (5/4)*G := by
    simpa only [a,div_eq_inv_mul,one_mul,mul_one] using hneg
  rw [div_le_iff₀ (by positivity : 0 < 4*L)] at hdiv
  change A ≤ 2*G ∧ |S| ≤ 5*L*G
  refine ⟨hA2,?_⟩
  rw [abs_of_nonpos hS]
  nlinarith only [hdiv]

theorem dot_neg (x h : Fin J → ℝ) :
    (∑ j, x j*(-h) j) = -(∑ j, x j*h j) := by
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem line_deriv_abs_bound (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j) :
    |∑ j, costGrad C x j*h j| ≤ 5*L*C x := by
  by_cases hS : (∑ j, costGrad C x j*h j) ≤ 0
  · exact (line_at_a_bound hC x hx h hh hS).2
  · have hn : (∑ j, costGrad C x j*(-h) j) ≤ 0 := by
      rw [dot_neg]
      linarith
    have hh' (j : Fin J) : |(-h) j| ≤ x j := by simpa using hh j
    have hb := (line_at_a_bound hC x hx (-h) hh' hn).2
    rwa [dot_neg,abs_neg] at hb

-- Sketch: The magnitude of the initial slope is already known.
-- For any shorter step its linear contribution is at most
-- 5/4 of the initial cost, and the endpoint maximum coefficient
-- remains at most 1/8.
theorem line_max_bound_of_nonneg (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / (4 * L)) :
    C (x+t•h) ≤ 3*C x := by
  have hL : 0 < L := zero_lt_one.trans_le hC.one_le
  let G := C x
  let A := C (x+t•h)
  let S := ∑ j, costGrad C x j*h j
  let M := max G A
  have hG : 0 ≤ G := hC.nonneg x hx
  have hM0 : 0 ≤ M := hG.trans (le_max_left _ _)
  have hS : |S| ≤ 5*L*G := line_deriv_abs_bound hC x hx h hh
  have htL := short_mul_le hC.one_le ht
  have htL0 := mul_nonneg ht0 hL.le
  have htS : t*S ≤ (5/4)*G := by
    calc
      _ ≤ t*|S| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0
      _ ≤ t*(5*L*G) := mul_le_mul_of_nonneg_left hS ht0
      _ = (5*(t*L))*G := by ring
      _ ≤ (5*(1/4))*G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htL (by norm_num)) hG
      _ = _ := by ring
  have hcoef : 2*L^2*t^2 ≤ 1/8 := by
    have hs := pow_le_pow_left₀ htL0 htL 2
    nlinarith only [hs]
  have hrem := mul_le_mul_of_nonneg_right hcoef hM0
  have hT : A ≤ G+t*S+2*L^2*t^2*M := line_taylor_max hC x hx h hh ht0 ht
  have hA : A ≤ (9/4)*G+(1/8)*M := by linarith only [hT,htS,hrem]
  rcases le_total G A with h | h
  · rw [show M = A from max_eq_right h] at hA
    linarith
  · rw [show M = G from max_eq_left h] at hA
    linarith

theorem line_max_bound (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    (t : ℝ) (ht : |t| ≤ 1 / (4 * L)) :
    C (x+t•h) ≤ 3*C x := by
  by_cases ht0 : 0 ≤ t
  · exact line_max_bound_of_nonneg hC x hx h hh ht0 ((le_abs_self _).trans ht)
  · have ht' : 0 ≤ -t := by linarith
    have htle : -t ≤ 1 / (4 * L) := by rwa [abs_of_neg (lt_of_not_ge ht0)] at ht
    have hh' (j : Fin J) : |(-h) j| ≤ x j := by simpa using hh j
    simpa only [neg_smul,smul_neg,neg_neg] using line_max_bound_of_nonneg hC x hx (-h) hh' ht' htle

theorem line_taylor_upper (hC : CurvatureBound L C)
    (x : Fin J → ℝ) (hx : x ∈ posOrthant) (h : Fin J → ℝ) (hh : ∀ j, |h j| ≤ x j)
    {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / (4 * L)) :
    C (x+t•h) ≤ C x+t*(∑ j, costGrad C x j*h j)+6*L^2*t^2*C x := by
  have hm : max (C x) (C (x+t•h)) ≤ 3*C x := max_le
    (by linarith [hC.nonneg x hx]) (line_max_bound_of_nonneg hC x hx h hh ht0.le ht)
  calc
    _ ≤ _ := line_taylor_max hC x hx h hh ht0.le ht
    _ ≤ C x+t*(∑ j, costGrad C x j*h j)+2*L^2*t^2*(3*C x) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*L^2*t^2)) _
    _ = _ := by ring

end BlockFlow.Gen.Piecewise

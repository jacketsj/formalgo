import BlockFlow.Gen.Piecewise.LocalBounds

/-! # Lemma 3.2 for piecewise curvature

The directional estimate and upper Taylor inequality yield
both weighted gradient bounds. Convexity supplies the lower
tangent inequality, using only C¹ regularity. The existing
scalar minimization lemma is reused.
-/
namespace BlockFlow.Gen.Piecewise

open Set
open Curvature (posOrthant costGrad bregman mem_posOrthant_of_line)

variable {J : ℕ} {L : ℝ} {C : (Fin J → ℝ) → ℝ}

noncomputable def opposing (x z : Fin J → ℝ) (j : Fin J) : ℝ :=
  if 0 ≤ z j then -x j else x j

theorem opposing_abs (x z : Fin J → ℝ) (hx : x ∈ posOrthant) (j : Fin J) :
    |opposing x z j| ≤ x j := by
  unfold opposing
  split <;> simp [abs_of_pos (hx j)]

theorem opposing_dot (x z : Fin J → ℝ) (hx : x ∈ posOrthant) :
    (∑ j, z j*opposing x z j) = -(∑ j, |x j*z j|) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold opposing
  split_ifs with h
  · rw [abs_of_nonneg (mul_nonneg (hx j).le h)]
    ring
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hx j).le (le_of_not_ge h))]
    ring

theorem l1_grad_bound (hC : CurvatureBound L C) (x : Fin J → ℝ) (hx : x ∈ posOrthant) :
    ∑ j, |x j * costGrad C x j| ≤ 5 * L * C x := by
  have h := line_deriv_abs_bound hC x hx (opposing x (costGrad C x))
    (opposing_abs x (costGrad C x) hx)
  rw [opposing_dot x (costGrad C x) hx,abs_neg,abs_of_nonneg
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
  exact h

-- Sketch: Convexity on the load segment is inherited by the
-- affine scalar line from v to x. Its derivative at zero exists
-- under C¹, so it is dominated by the slope to the other endpoint.
theorem tangent_lower (hC : CurvatureBound L C) (x v : Fin J → ℝ)
    (hx : x ∈ posOrthant) (hv : v ∈ posOrthant) :
    C v + ∑ j, costGrad C v j*(x j-v j) ≤ C x := by
  let g : ℝ → ℝ := fun s => C (v+s•(x-v))
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc _ _,?_⟩
    intro s hs t ht a b ha hb hab
    have hps := Curvature.segment_mem_posOrthant hv hx hs.1 hs.2
    have hpt := Curvature.segment_mem_posOrthant hv hx ht.1 ht.2
    have he : v+(a*s+b*t)•(x-v) =
        a•(v+s•(x-v))+b•(v+t•(x-v)) := by
      ext j
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      linear_combination (-(v j))*hab
    have hc := hC.convex.2 hps hpt ha hb hab
    rw [← he] at hc
    exact hc
  have hd := hC.hasDerivAt_line v (x-v) 0 (by simpa using hv)
  have hD : HasDerivAt g (∑ j, costGrad C v j*(x j-v j)) 0 := by
    simpa only [g,zero_smul,add_zero,Curvature.fderiv_eq_sum_costGrad,Pi.sub_apply] using hd
  have hs := ConvexOn.le_slope_of_hasDerivAt hconv (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1) hD
  have he : slope g 0 1 = C x-C v := by simp [g,slope]
  rw [he] at hs
  linarith

theorem bregman_nonneg (hC : CurvatureBound L C) (x v : Fin J → ℝ)
    (hx : x ∈ posOrthant) (hv : v ∈ posOrthant) : 0 ≤ bregman C x v := by
  unfold bregman
  linarith [tangent_lower hC x v hx hv]

-- Sketch: Choose the opposing direction for the gradient
-- difference. Comparing the upper Taylor estimate at the
-- perturbed point with the lower tangent estimate from v
-- gives exactly the existing scalar minimization inequality.
theorem l1_grad_diff_bound (hC : CurvatureBound L C)
    (x v : Fin J → ℝ) (hx : x ∈ posOrthant) (hv : v ∈ posOrthant) :
    ∑ j, |x j*(costGrad C x j-costGrad C v j)| ≤
      12*L*(Real.sqrt (C x*bregman C x v)+bregman C x v) := by
  let diff : Fin J → ℝ := fun j => costGrad C x j-costGrad C v j
  let h := opposing x diff
  have hh := opposing_abs x diff hx
  have hdot := opposing_dot x diff hx
  have heq : (∑ j, |x j*diff j|) =
      (∑ j, costGrad C v j*h j) - (∑ j, costGrad C x j*h j) := by
    have hdiff : (∑ j, diff j*h j) =
        (∑ j, costGrad C x j*h j)-(∑ j, costGrad C v j*h j) := by
      simp only [diff,sub_mul,Finset.sum_sub_distrib]
    change (∑ j, diff j*h j) = -(∑ j, |x j*diff j|) at hdot
    linarith
  have hineq (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1/(4*L)) :
      t*(∑ j, |x j*diff j|) ≤ bregman C x v+6*L^2*t^2*C x := by
    have ht12 := (ht.trans (short_le_quarter hC.one_le)).trans (by norm_num : (1/4 : ℝ) ≤ 1/2)
    have hy : x+t•h ∈ posOrthant := mem_posOrthant_of_line hx hh
      (by rw [abs_of_pos ht0]; exact ht12)
    have hup := line_taylor_upper hC x hx h hh ht0 ht
    have htan := tangent_lower hC (x+t•h) v hy hv
    have hsum : (∑ j, costGrad C v j*((x+t•h) j-v j)) =
        (∑ j, costGrad C v j*(x j-v j))+t*(∑ j, costGrad C v j*h j) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
    rw [hsum] at htan
    rw [heq,mul_sub,bregman]
    linarith
  exact Curvature.scalar_min_bound hC.one_le (hC.nonneg x hx)
    (bregman_nonneg hC x v hx hv) hineq

end BlockFlow.Gen.Piecewise

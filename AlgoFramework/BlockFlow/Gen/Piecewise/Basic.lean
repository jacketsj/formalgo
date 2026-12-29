import BlockFlow.Gen.Curvature.Smooth

/-! # The paper's piecewise line curvature hypothesis

The cost is continuously differentiable on the open positive
orthant. Each closed positive load segment has finitely many
exceptional parameters. On its remaining open pieces the line is
twice continuously differentiable and obeys the scaled relative
second-derivative estimate.
-/
namespace BlockFlow.Gen.Piecewise

open Set
open Curvature (posOrthant)

variable {J : ℕ}

def PositiveSegment (x h : Fin J → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, x+t•h ∈ posOrthant

/-- Piecewise twice differentiability along every positive line segment. -/
def LineRegular (C : (Fin J → ℝ) → ℝ) : Prop :=
  ∀ x h a b, PositiveSegment x h a b →
    ∃ bad : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ bad →
      ContDiffAt ℝ 2 (fun s : ℝ => C (x+s•h)) t

/-- Equation (2) applies wherever the indicated scalar line
has a twice continuously differentiable neighborhood. -/
def SmoothEq2 (L : ℝ) (C : (Fin J → ℝ) → ℝ) : Prop :=
  ∀ x ∈ posOrthant, ∀ h, (∀ j, |h j| ≤ x j) →
    ContDiffAt ℝ 2 (fun s : ℝ => C (x+s•h)) 0 →
      iteratedDeriv 2 (fun s : ℝ => C (x+s•h)) 0 ≤ L^2*C x

/-- A finite exceptional set is shared by the line regularity and
curvature estimates. The factor k allows rescaling directions.
This form is closed under sums by taking the union of exceptional
sets of the summands. -/
structure CurvatureBound (L : ℝ) (C : (Fin J → ℝ) → ℝ) : Prop where
  one_le : 1 ≤ L
  c1 : ContDiffOn ℝ 1 C posOrthant
  nonneg : ∀ x ∈ posOrthant, 0 ≤ C x
  convex : ConvexOn ℝ posOrthant C
  pieces : ∀ x h a b, PositiveSegment x h a b →
    ∃ bad : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ bad →
      ContDiffAt ℝ 2 (fun s : ℝ => C (x+s•h)) t ∧
      ∀ k : ℝ, 0 < k → (∀ j, |h j| ≤ k*(x+t•h) j) →
        iteratedDeriv 2 (fun s : ℝ => C (x+s•h)) t ≤ (k*L)^2*C (x+t•h)

namespace CurvatureBound

variable {C : (Fin J → ℝ) → ℝ} {L : ℝ}

-- Sketch: At a smooth point of a line, rescale the direction
-- by 1/k and apply the paper's Equation (2). The affine
-- derivative rule contributes exactly the factor 1/k².
theorem of_paper (hL : 1 ≤ L) (hc : ContDiffOn ℝ 1 C posOrthant)
    (hn : ∀ x ∈ posOrthant, 0 ≤ C x) (hv : ConvexOn ℝ posOrthant C)
    (hreg : LineRegular C) (heq : SmoothEq2 L C) :
    CurvatureBound L C := by
  refine ⟨hL,hc,hn,hv,?_⟩
  intro x h a b hseg
  obtain ⟨bad,hbad⟩ := hreg x h a b hseg
  refine ⟨bad,fun t ht htb => ⟨hbad t ht htb,?_⟩⟩
  intro k hk hh
  let y := x+t•h
  let d := (1/k : ℝ) • h
  have hy : y ∈ posOrthant := hseg t ⟨ht.1.le,ht.2.le⟩
  have hd : ∀ j, |d j| ≤ y j := by
    intro j
    change |(1/k)*h j| ≤ y j
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/k : ℝ))]
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hk,mul_comm]
    exact hh j
  let g : ℝ → ℝ := fun s=>C (x+s•h)
  have hfun : (fun s : ℝ => C (y+s•d)) = (fun s : ℝ => g (t+(1/k)*s)) := by
    funext s
    congr 1
    ext j
    simp only [y,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hg : ContDiffAt ℝ 2 g t := hbad t ht htb
  have ha : ContDiffAt ℝ 2 (fun s : ℝ => t+(1/k)*s) 0 := by fun_prop
  have hg' : ContDiffAt ℝ 2 g (t+(1/k)*0) := by simpa using hg
  have hline : ContDiffAt ℝ 2 (fun s : ℝ => C (y+s•d)) 0 := by
    rw [hfun]
    have hcomp : ContDiffAt ℝ 2 (g ∘ fun s : ℝ => t+(1/k)*s) 0 := hg'.comp 0 ha
    exact hcomp
  have hb := heq y hy d hd hline
  rw [hfun,Curvature.iteratedDeriv_two_comp_affine] at hb
  have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg k)
  change iteratedDeriv 2 g t ≤ (k*L)^2*C y
  calc
    _ = k^2*((1/k)^2*iteratedDeriv 2 g t) := by field_simp [hk.ne']
    _ ≤ k^2*(L^2*C y) := hm
    _ = _ := by ring

/-- The original C² curvature contract is a special case. -/
theorem of_smooth (h : Curvature.SmoothBound L C) : CurvatureBound L C := by
  apply of_paper h.1 (h.2.1.of_le (by norm_num)) h.2.2.1 h.2.2.2.1
  · intro x d a b hseg
    exact ⟨∅,fun t ht _ => Curvature.contDiffAt_line C x d t
      (Curvature.smooth_contDiffAt_of_mem_posOrthant h (hseg t ⟨ht.1.le,ht.2.le⟩))⟩
  · intro x hx d hd _
    exact h.2.2.2.2 x hx d hd

theorem contDiffAt1 (h : CurvatureBound L C) {x : Fin J → ℝ} (hx : x ∈ posOrthant) :
    ContDiffAt ℝ 1 C x := h.c1.contDiffAt (Curvature.posOrthant_isOpen.mem_nhds hx)

theorem line_c1 (h : CurvatureBound L C) (x d : Fin J → ℝ) (t : ℝ)
    (ht : x + t • d ∈ posOrthant) :
    ContDiffAt ℝ 1 (fun s : ℝ => C (x+s•d)) t :=
  (h.contDiffAt1 ht).comp t ((Curvature.contDiff_line_map x d).contDiffAt.of_le (by norm_num))

theorem hasDerivAt_line (h : CurvatureBound L C) (x d : Fin J → ℝ) (t : ℝ)
    (ht : x + t • d ∈ posOrthant) :
    HasDerivAt (fun s : ℝ => C (x+s•d)) ((fderiv ℝ C (x+t•d)) d) t := by
  have hc := (h.contDiffAt1 ht).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun s : ℝ => x+s•d) d t := by
    simpa using ((hasDerivAt_id' t).smul_const d).const_add x
  exact hc.hasFDerivAt.comp_hasDerivAt t hl

theorem deriv_line_zero (h : CurvatureBound L C) (x d : Fin J → ℝ) (hx : x ∈ posOrthant) :
    deriv (fun s : ℝ => C (x+s•d)) 0 = ∑ j, Curvature.costGrad C x j*d j := by
  have hl := (h.hasDerivAt_line x d 0 (by simpa using hx)).deriv
  simpa only [zero_smul,add_zero,Curvature.fderiv_eq_sum_costGrad] using hl

end CurvatureBound
end BlockFlow.Gen.Piecewise

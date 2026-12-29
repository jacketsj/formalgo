import BlockFlow.Applications.Scaling.SmoothClip.Cost

/-! # Nonnegative second derivative along an interior load line

Convexity of the base function gives nonnegative acceleration
in every permitted direction on the positive orthant.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

open Gen.Curvature

variable {J : ℕ}

theorem positive_subset_nonneg : posOrthant (J := J) ⊆ Nonneg J :=
  fun _ hx j => (hx j).le

theorem line_smooth {F : (Fin J → ℝ) → ℝ} {r : ℝ}
    (hF : ContDiffOn ℝ 2 F (Nonneg J)) (x h : Fin J → ℝ) (t : ℝ)
    (ht : x + t • h ∈ posOrthant) :
    ContDiffAt ℝ 2 (fun s => normalized F r (x+s•h)) t := by
  have hc := hF.contDiffAt (Filter.mem_of_superset (posOrthant_isOpen.mem_nhds ht)
    positive_subset_nonneg)
  exact (contDiffAt_line F x h t hc).div_const r

-- Sketch: Restrict the load line to (-1/2,1/2), where all
-- coordinates stay positive. Convexity makes its derivative
-- monotone there, so the derivative of that derivative is
-- nonnegative at zero.
theorem line_second_nonneg {F : (Fin J → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ 2 F (Nonneg J)) (hconv : ConvexOn ℝ (Nonneg J) F)
    (x h : Fin J → ℝ) (hx : x ∈ posOrthant) (hh : ∀ j, |h j| ≤ x j) :
    0 ≤ iteratedDeriv 2 (fun s : ℝ => normalized F r (x+s•h)) 0 := by
  let S := Set.Ioo (-(1/2) : ℝ) (1/2)
  let u : ℝ → ℝ := fun s => normalized F r (x+s•h)
  have hmem (s : ℝ) (hs : s ∈ S) : x+s•h ∈ posOrthant :=
    mem_posOrthant_of_line hx hh (abs_le.mpr ⟨hs.1.le,hs.2.le⟩)
  have hU := normalized_convex hr hconv
  have hc : ConvexOn ℝ S u := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro s hs t ht a b ha hb hab
    have hline : x+(a*s+b*t)•h = a•(x+s•h)+b•(x+t•h) := by
      ext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have he := congrArg (fun z : ℝ => z * x j) hab
      nlinarith only [he]
    change normalized F r (x+(a*s+b*t)•h) ≤
      a*normalized F r (x+s•h)+b*normalized F r (x+t•h)
    rw [hline]
    exact hU.2 (positive_subset_nonneg (hmem _ hs)) (positive_subset_nonneg (hmem _ ht))
      ha hb hab
  have hmono := hc.monotoneOn_deriv fun t ht =>
    (line_smooth (r := r) hF x h t (hmem t ht)).differentiableAt (by norm_num)
  have hn := hmono.derivWithin_nonneg (x := 0)
  have hzero : (0 : ℝ) ∈ S := by norm_num [S]
  rw [derivWithin_of_isOpen (isOpen_Ioo : IsOpen S) hzero] at hn
  rw [iteratedDeriv_two_eq]
  exact hn

end BlockFlow.Applications.Scaling.SmoothClip

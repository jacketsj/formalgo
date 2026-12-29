import BlockFlow.Applications.Scaling.Piecewise.Cost

/-! # Normalized base lines

The normalization preserves convexity along every positive load
segment. Continuity holds on the closed interval by the base's
interior C¹ hypothesis, enabling the finite clipping branch split.
-/
namespace BlockFlow.Applications.Scaling.Piecewise

open Gen.Curvature Set

variable {J : ℕ}

theorem positive_subset_nonneg : posOrthant (J := J) ⊆ Nonneg J :=
  fun _ hx j => (hx j).le

theorem line_convex {F : (Fin J → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hv : ConvexOn ℝ (Nonneg J) F) (x h : Fin J → ℝ) {a b : ℝ}
    (hseg : Gen.Piecewise.PositiveSegment x h a b) :
    ConvexOn ℝ (Icc a b) (fun s : ℝ => normalized F r (x+s•h)) := by
  have hu := normalized_convex hr hv
  refine ⟨convex_Icc _ _,?_⟩
  intro s hs t ht c d hc hd hcd
  have he : x+(c*s+d*t)•h = c•(x+s•h)+d•(x+t•h) := by
    ext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (-(x j))*hcd
  change normalized F r (x+(c*s+d*t)•h) ≤
    c*normalized F r (x+s•h)+d*normalized F r (x+t•h)
  rw [he]
  exact hu.2 (positive_subset_nonneg (hseg s hs)) (positive_subset_nonneg (hseg t ht))
    hc hd hcd

theorem line_continuous {F : (Fin J → ℝ) → ℝ} (r : ℝ)
    (hc : ContDiffOn ℝ 1 F posOrthant) (x h : Fin J → ℝ) {a b : ℝ}
    (hseg : Gen.Piecewise.PositiveSegment x h a b) :
    ContinuousOn (fun s : ℝ => normalized F r (x+s•h)) (Icc a b) := by
  intro t ht
  have hF := (hc.contDiffAt (posOrthant_isOpen.mem_nhds (hseg t ht))).div_const r
  have hline := (contDiff_line_map x h).contDiffAt (x := t) |>.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  exact (hF.comp t hline).continuousAt.continuousWithinAt

end BlockFlow.Applications.Scaling.Piecewise

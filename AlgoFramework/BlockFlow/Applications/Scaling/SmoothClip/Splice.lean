import BlockFlow.Applications.Scaling.SmoothClip.Basic

/-! # Calculus of two functions joined at one

The left and right branches agree at the junction, as do their
first derivatives. This is sufficient for the derivative of
their splice to be the splice of their derivatives.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

open Filter
open scoped Topology

-- Sketch: Away from the junction one branch holds in an open
-- neighborhood. At the junction restrict to each closed half-line
-- and combine the matching one-sided derivative statements.
theorem hasDerivAt_splice {f g df dg : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (dg t) t)
    (he : f 1 = g 1) (hd : df 1 = dg 1) (t : ℝ) :
    HasDerivAt (splice f g) (splice df dg t) t := by
  rcases lt_trichotomy t 1 with ht | ht | ht
  · have hE : splice f g =ᶠ[𝓝 t] f := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with y hy
      exact if_pos (le_of_lt hy)
    simpa only [splice,if_pos ht.le] using (hf t).congr_of_eventuallyEq hE
  · subst t
    have hl : HasDerivWithinAt (splice f g) (df 1) (Set.Iic 1) 1 :=
      (hf 1).hasDerivWithinAt.congr (fun y hy => if_pos hy) (if_pos le_rfl)
    have hr : HasDerivWithinAt (splice f g) (dg 1) (Set.Ici 1) 1 := by
      refine (hg 1).hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · by_cases hy' : y ≤ 1
        · have hy1 : y = 1 := le_antisymm hy' hy
          simpa only [hy1,splice,if_pos le_rfl] using he
        · exact if_neg hy'
      · simpa only [splice,if_pos le_rfl] using he
    rw [← hd] at hr
    have hc := hl.union hr
    have hU : Set.Iic (1 : ℝ) ∪ Set.Ici 1 = Set.univ := by
      ext y
      exact iff_of_true (le_total y 1) trivial
    rw [hU] at hc
    simpa only [splice,if_pos le_rfl] using hc.hasDerivAt Filter.univ_mem
  · have hE : splice f g =ᶠ[𝓝 t] g := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
      exact if_neg (not_le_of_gt hy)
    simpa only [splice,if_neg (not_le_of_gt ht)] using (hg t).congr_of_eventuallyEq hE

theorem continuous_splice {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : f 1 = g 1) : Continuous (splice f g) := by
  have h : Continuous ((Set.Iic (1 : ℝ)).piecewise f g) := by
    apply hf.piecewise _ hg
    intro t ht
    rw [frontier_Iic] at ht
    have h1 : t = 1 := ht
    simpa only [h1] using he
  exact h

end BlockFlow.Applications.Scaling.SmoothClip

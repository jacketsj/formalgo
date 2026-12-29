import BlockFlow.Gen.Curvature.General

/-! # Restrict a block cost to local coordinates
An extension can project any local coordinate or fill a missing
coordinate with one. The same piecewise curvature constant works,
including when the local index set is empty. -/
namespace BlockFlow.Gen.Curvature
open Set

variable {J k : ℕ} {L : ℝ} {C : (Fin J → ℝ) → ℝ}

theorem CurvatureBound.restrictCoords (hc : CurvatureBound L C)
    (E : (Fin k → ℝ) → Fin J → ℝ)
    (he : ∀ j, (∀ x, E x j = 1) ∨ ∃ i, ∀ x, E x j = x i) :
    CurvatureBound L (fun x => C (E x)) := by
  have hpos : MapsTo E posOrthant posOrthant := by
    intro x hx j
    rcases he j with h|⟨i,h⟩
    · rw [h]; exact one_pos
    · rw [h]; exact hx i
  have hd : ContDiff ℝ 1 E := by
    apply contDiff_pi.mpr
    intro j
    rcases he j with h|⟨i,h⟩
    · simp only [h]; exact contDiff_const
    · simp only [h]; exact contDiff_apply ℝ ℝ i
  refine ⟨hc.1,hc.2.1.comp hd.contDiffOn hpos,fun x hx => hc.2.2.1 _ (hpos hx),
    ⟨posOrthant_convex,?_⟩,?_⟩
  · intro x hx y hy a b ha hb hab
    have heq : E (a • x + b • y) = a • E x + b • E y := by
      ext j
      rcases he j with h|⟨i,h⟩
      · simp [h,hab]
      · simp [h]
    dsimp only
    rw [heq]
    exact hc.2.2.2.1.2 (hpos hx) (hpos hy) ha hb hab
  · intro x h a b hs
    let v := E h - E 0
    have line (t : ℝ) : E (x+t•h) = E x+t•v := by
      ext j
      rcases he j with hj|⟨i,hj⟩ <;> simp [v,hj]
    have hp : Piecewise.PositiveSegment (E x) v a b := by
      intro t ht
      rw [← line]
      exact hpos (hs t ht)
    obtain ⟨bad,hbad⟩ := hc.2.2.2.2 _ _ _ _ hp
    refine ⟨bad,?_⟩
    intro t ht ht'
    simp only [line]
    refine ⟨(hbad t ht ht').1,?_⟩
    intro r hr hrx
    apply (hbad t ht ht').2 r hr
    intro j
    rcases he j with hj|⟨i,hj⟩
    · simp [v,hj,hr.le]
    · simpa [v,hj] using hrx i

end BlockFlow.Gen.Curvature

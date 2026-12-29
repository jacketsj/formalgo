import SdpBounds.Proofs.PolygonalEndpointDevelopment

/-!
# Selecting a sector from an unwrapped cone angle

The positive developed sectors partition the half-open interval from zero
to the total cone angle.  This file makes the corresponding finite choice
explicit.  It is the combinatorial inverse used by the endpoint cone chart.
-/

namespace SdpBounds
namespace PolygonalEndpointAngularSelection

open PolygonalEndpointDevelopment
open PolygonalEndpointCombinatorics
open PolygonalEndpointLink

variable {G : Multigraph}

/-- Developed sectors whose right endpoint lies strictly after `A`. -/
noncomputable def angularCandidates
    (B : RibbonBlueprint G) (u : EndpointVertex B) (A : ℝ) :
    Finset (Fin (Fintype.card (Sector B u))) := by
  classical
  exact Finset.univ.filter fun i =>
    A <
      directedAngleOffset B u i +
        developedDirectedAngle B u i

theorem angularCandidates_nonempty
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    {A : ℝ} (hA : A < directedConeAngle B u) :
    (angularCandidates B u A).Nonempty := by
  classical
  refine ⟨lastDevelopedIndex B u, ?_⟩
  simp only [angularCandidates, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rwa [directedAngleOffset_last_add]

/-- The first developed sector whose right endpoint is after `A`. -/
noncomputable def angularSector
    (B : RibbonBlueprint G) (u : EndpointVertex B)
  (A : Set.Ico (0 : ℝ) (directedConeAngle B u)) :
    Fin (Fintype.card (Sector B u)) :=
  (angularCandidates B u A.1).min'
    (angularCandidates_nonempty B u A.property.2)

theorem angularSector_right
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (A : Set.Ico (0 : ℝ) (directedConeAngle B u)) :
    (A : ℝ) <
      directedAngleOffset B u (angularSector B u A) +
        developedDirectedAngle B u (angularSector B u A) := by
  classical
  have hmem :=
    Finset.min'_mem
      (angularCandidates B u A.1)
      (angularCandidates_nonempty B u A.property.2)
  exact (Finset.mem_filter.mp hmem).2

theorem angularSector_left
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (A : Set.Ico (0 : ℝ) (directedConeAngle B u)) :
    directedAngleOffset B u (angularSector B u A) ≤
      (A : ℝ) := by
  classical
  let i := angularSector B u A
  change directedAngleOffset B u i ≤ (A : ℝ)
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
    rw [hi, directedAngleOffset_zero]
    exact A.property.1
  · let p : Fin (Fintype.card (Sector B u)) :=
      ⟨i.val - 1, by omega⟩
    have hpSucc : p.val + 1 = i.val := by
      dsimp only [p]
      omega
    have hpNot :
        p ∉ angularCandidates B u A.1 := by
      intro hpMem
      have hmin :
          i ≤ p := by
        exact Finset.min'_le
          (angularCandidates B u A.1) p hpMem
      have hpi : p < i := by
        change p.val < i.val
        dsimp only [p]
        omega
      exact (not_le_of_gt hpi) hmin
    have hpEnd :
        directedAngleOffset B u p +
            developedDirectedAngle B u p ≤ (A : ℝ) := by
      simpa only [angularCandidates, Finset.mem_filter,
        Finset.mem_univ, true_and, not_lt] using hpNot
    have hoff :
        directedAngleOffset B u i =
          directedAngleOffset B u p +
            developedDirectedAngle B u p := by
      have hs :=
        directedAngleOffset_succ B u p.val
          (show p.val + 1 <
              Fintype.card (Sector B u) by
            rw [hpSucc]
            exact i.isLt)
      have hpiFin :
          (⟨p.val + 1, by
              rw [hpSucc]
              exact i.isLt⟩ :
            Fin (Fintype.card (Sector B u))) = i :=
        Fin.ext hpSucc
      rw [hpiFin] at hs
      exact hs
    rw [hoff]
    exact hpEnd

/-- The closed right endpoint of an earlier developed sector is no later
than the left endpoint of any later sector. -/
theorem directedAngleEnd_le_offset_of_lt
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    {i j : Fin (Fintype.card (Sector B u))}
    (hij : i < j) :
    directedAngleOffset B u i +
        developedDirectedAngle B u i ≤
      directedAngleOffset B u j := by
  let k : Fin (Fintype.card (Sector B u)) :=
    ⟨i.val + 1, by
      change i.val + 1 < Fintype.card (Sector B u)
      exact lt_of_le_of_lt (Nat.succ_le_iff.mpr hij) j.isLt⟩
  have hk :
      directedAngleOffset B u k =
        directedAngleOffset B u i +
          developedDirectedAngle B u i := by
    have hs := directedAngleOffset_succ B u i.val k.isLt
    have hi :
        (⟨i.val,
            lt_trans (Nat.lt_succ_self i.val) k.isLt⟩ :
          Fin (Fintype.card (Sector B u))) = i :=
      Fin.ext rfl
    simpa only [k, hi] using hs
  rw [← hk]
  apply (directedAngleOffset_strictMono B u).monotone
  change i.val + 1 ≤ j.val
  omega

/-- A point strictly between the two angular boundaries of sector `i`
selects exactly `i` in the canonical half-open angular partition. -/
theorem angularSector_eq_of_mem
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (A : Set.Ico (0 : ℝ) (directedConeAngle B u))
    (i : Fin (Fintype.card (Sector B u)))
    (hleft : directedAngleOffset B u i ≤ (A : ℝ))
    (hright :
      (A : ℝ) <
        directedAngleOffset B u i +
          developedDirectedAngle B u i) :
    angularSector B u A = i := by
  classical
  unfold angularSector
  rw [Finset.min'_eq_iff]
  constructor
  · simp only [angularCandidates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact hright
  · intro j hj
    have hjright :
        (A : ℝ) <
          directedAngleOffset B u j +
            developedDirectedAngle B u j := by
      simpa only [angularCandidates, Finset.mem_filter,
        Finset.mem_univ, true_and] using hj
    by_contra hnot
    have hji : j < i := lt_of_not_ge hnot
    have hend :
        directedAngleOffset B u j +
            developedDirectedAngle B u j ≤
          directedAngleOffset B u i :=
      directedAngleEnd_le_offset_of_lt B u hji
    linarith

/-- The selected sector supplies a local half-open angular coordinate. -/
noncomputable def localAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (A : Set.Ico (0 : ℝ) (directedConeAngle B u)) :
    Set.Ico (0 : ℝ)
      (developedDirectedAngle B u (angularSector B u A)) :=
  ⟨(A : ℝ) -
      directedAngleOffset B u (angularSector B u A),
    sub_nonneg.mpr (angularSector_left B u A),
    by
      have h := angularSector_right B u A
      linarith⟩

theorem offset_add_localAngle
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (A : Set.Ico (0 : ℝ) (directedConeAngle B u)) :
    directedAngleOffset B u (angularSector B u A) +
        (localAngle B u A : ℝ) = (A : ℝ) := by
  unfold localAngle
  ring

end PolygonalEndpointAngularSelection
end SdpBounds

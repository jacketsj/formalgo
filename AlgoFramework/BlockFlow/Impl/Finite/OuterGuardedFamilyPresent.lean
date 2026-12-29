import BlockFlow.Impl.Finite.OuterGuardedFamilyBranch
import BlockFlow.Impl.Finite.OuterFamilyVolume

/-! All-path resource observations of the present guarded family
preparation. Only the actual finite tape budget and sparse input
volume are needed by the subsequent work theorem. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.FixedGrid.Storage BlockFlow.Gen BlockFlow.Impl
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization

variable (P : Input)

/-- A present prepared family satisfies the tape and complete retry
allowances without any mathematical success hypothesis. -/
-- Sketch: The outer countdown guard merely selects the prepared
-- settings callback, whose opaque postcondition gives the limits.
theorem checkedFamilyPrepare_limits {L : ℕ} (b : P.Setup) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (rows : Vector (List (Fin (P.n+P.redEdges))) L)
    (v : P.CheckedCall L) (hv : (P.checkedFamilyPrepare b S a g c q rows).value=some v) :
    tapeSize b.ell a v.settings ≤ tapeCap a b.ell (P.n+P.redEdges) ∧
    ∀ xs : List (Fin 2), Retry.controllerWork
      (v.header,(a+15)*b.ell,v.settings.trial.K*2*v.settings.trial.bits,xs.map Fin.val) ≤ retryCap a b.ell (P.n+P.redEdges) := by
  by_cases hl : c.left ≤ 169*b.ell
  · rw [P.checkedFamilyPrepare_positive b S a g c q rows hl] at hv
    let t := P.rationalIndexPlan b
    let u := settingsPlan a (P.familyShape b c L)
    let x := P.rationalInput b t.value q S c.stage rows u.value.param
    let fee : FiniteWork := ⟨t.cost+8,0,u.cost⟩
    change (P.checkedSettingsPrepare b a g x u.value fee).value=some v at hv
    exact (P.checkedSettingsPrepare_present b a g x u.value fee v hv).2.2.2
  · rw [P.checkedFamilyPrepare_negative b S a g c q rows hl] at hv
    contradiction

/-- The actual retained sparse input has precisely the original
family's weighted volume, on any present guarded reply. -/
-- Sketch: The checked settings callback retains its supplied input
-- unchanged, and the raw finite frame's volume is its weighted family.
theorem checkedFamilyPrepare_volume {L : ℕ} (b : P.Setup) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (rows : Vector (List (Fin (P.n+P.redEdges))) L)
    (v : P.CheckedCall L) (hv : (P.checkedFamilyPrepare b S a g c q rows).value=some v) :
    Point.volume v.input=familyWeight (P.familyWeightAt b) ⟨L,rows⟩ := by
  by_cases hl : c.left ≤ 169*b.ell
  · rw [P.checkedFamilyPrepare_positive b S a g c q rows hl] at hv
    let t := P.rationalIndexPlan b
    let u := settingsPlan a (P.familyShape b c L)
    let x := P.rationalInput b t.value q S c.stage rows u.value.param
    let fee : FiniteWork := ⟨t.cost+8,0,u.cost⟩
    change (P.checkedSettingsPrepare b a g x u.value fee).value=some v at hv
    have h := (P.checkedSettingsPrepare_present b a g x u.value fee v hv).1
    exact congrArg Point.volume h
  · rw [P.checkedFamilyPrepare_negative b S a g c q rows hl] at hv
    contradiction

end BlockFlow.MaxFlow.Input

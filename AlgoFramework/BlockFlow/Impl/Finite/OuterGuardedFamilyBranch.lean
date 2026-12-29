import BlockFlow.Impl.Finite.OuterGuardedFamily

/-! Opaque branch equations for the guarded family preparation.
The actual deterministic frame, settings and sparse input remain
shared; these lemmas expose only the selected outer guard branch. -/

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer
variable (P : Input)

/-- The positive countdown test delegates to the exact shared
settings preparation. -/
-- Sketch: Select the displayed branch of the actual method.
theorem checkedFamilyPrepare_positive {L : ℕ} (b : P.Setup) (S a g : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (rows : Vector (List (Fin (P.n+P.redEdges))) L) (hl : c.left ≤ 169*b.ell) :
    P.checkedFamilyPrepare b S a g c q rows =
    P.checkedSettingsPrepare b a g (P.familyInput b S a c q rows)
      (settingsPlan a (P.familyShape b c L)).value
      ⟨(P.rationalIndexPlan b).cost+8,0,(settingsPlan a (P.familyShape b c L)).cost⟩ :=
  if_pos hl

/-- A rejected countdown check returns immediately with its
constant recorded work. -/
-- Sketch: Select the false branch of the actual guard.
theorem checkedFamilyPrepare_negative {L : ℕ} (b : P.Setup) (S a g : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (rows : Vector (List (Fin (P.n+P.redEdges))) L) (hl : ¬c.left ≤ 169*b.ell) :
    P.checkedFamilyPrepare b S a g c q rows=⟨none,⟨1,0,0⟩⟩ :=
  if_neg hl

/-- Passing the checked settings count guard delegates to the
same numerical header preparation, retaining its prior fee. -/
-- Sketch: Select the count check's passing branch.
theorem checkedSettingsPrepare_positive {L : ℕ} (b : P.Setup) (a g : ℕ)
    (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges) (u : SettingsData) (fee : FiniteWork)
    (hc : u.trial.K ≤ iterationCap a b.ell (P.n+P.redEdges) ∧
      u.trial.bits ≤ digitCap a b.ell) :
    P.checkedSettingsPrepare b a g x u fee=(P.checkedNumericalPrepare b a g x u).prepend fee :=
  if_pos hc

end BlockFlow.MaxFlow.Input

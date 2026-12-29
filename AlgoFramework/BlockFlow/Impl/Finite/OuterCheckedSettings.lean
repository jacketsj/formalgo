import BlockFlow.Impl.Finite.OuterCheckedNumerical

/-! Pre-execution count guard between the actual public settings
planner and the width-capped numerical preparation. Its abstract
input/output theorem is independent of the representation of
settingsPlan. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.FixedGrid.Storage BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization

variable (P : Input)

/-- Check both public counts before any numerical preparation. -/
def checkedSettingsPrepare {L : ℕ} (b : P.Setup) (a g : ℕ)
    (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges) (u : SettingsData) (fee : FiniteWork) :
    FiniteMeter (Option (P.CheckedCall L)) :=
  let size := P.n+P.redEdges
  if u.trial.K ≤ iterationCap a b.ell size ∧ u.trial.bits ≤ digitCap a b.ell then
    (P.checkedNumericalPrepare b a g x u).prepend fee
  else ⟨none,fee⟩

/-- A present output has the exact input and settings, bounded
random tape and uniform complete retry work. -/
-- Sketch: The passing count guard multiplies its two inequalities;
-- use the checked numerical preparation's separate value theorem.
theorem checkedSettingsPrepare_present {L : ℕ} (b : P.Setup) (a g : ℕ)
    (x : IpmIn ℚ P.n P.redEdges P.redEdges L P.redEdges) (u : SettingsData) (fee : FiniteWork)
    (v : P.CheckedCall L) (hv : (P.checkedSettingsPrepare b a g x u fee).value=some v) :
    v.input=x ∧ v.settings=u ∧ (prepare v.input b.ell a v.settings).value=some v.header ∧
    tapeSize b.ell a v.settings ≤ tapeCap a b.ell (P.n+P.redEdges) ∧
    ∀ xs : List (Fin 2), Retry.controllerWork
      (v.header,(a+15)*b.ell,v.settings.trial.K*2*v.settings.trial.bits,xs.map Fin.val) ≤
        retryCap a b.ell (P.n+P.redEdges) := by
  unfold checkedSettingsPrepare at hv
  dsimp only at hv
  split at hv
  · rename_i hcount
    obtain ⟨hx,hu,hh,hw⟩ := P.checkedNumericalPrepare_present b a g x u v hv
    have hT : tapeSize b.ell a u ≤ tapeCap a b.ell (P.n+P.redEdges) := by
      unfold tapeSize tapeCap
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hcount.1 (Nat.add_le_add hcount.2 hcount.2))
    have hE : tapeSize b.ell a v.settings=tapeSize b.ell a u := congrArg (tapeSize b.ell a) hu
    exact ⟨hx,hu,hh,hE.le.trans hT,hw⟩
  · contradiction

end BlockFlow.MaxFlow.Input

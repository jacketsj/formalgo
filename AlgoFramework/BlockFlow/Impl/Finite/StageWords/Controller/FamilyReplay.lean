import BlockFlow.Impl.Finite.StageWords.Controller.FamilyObservation

/-! Replay the whole actual family-local guarded provider. No
arithmetic operation consumes randomness, and a numerical tape
is allocated only after all source preparation tests have passed. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage BlockFlow.Gen BinaryReplay
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Finite.Serialization
open BlockFlow.MaxFlow.Input
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
attribute [local irreducible] prepareChecked retryCheck settingsPlan preparedRun
attribute [local irreducible] BlockFlow.MaxFlow.Input.rationalIndexPlan BlockFlow.MaxFlow.Input.rationalInput
attribute [local irreducible] BlockFlow.MaxFlow.Input.familyShape BlockFlow.MaxFlow.Input.checkedSettingsPrepare

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (cfg : Config) (xs : List ℕ) (i : ℕ) (f : Family (P.n+P.redEdges))

attribute [local irreducible] sourceSettings BlockFlow.MaxFlow.Input.familyInput
attribute [local irreducible] BlockFlow.MaxFlow.Input.checkedFamilyPrepare

-- Sketch: Inspect the source count, optional header and retry
-- checks separately. Only the passing preparation consumes bits.
theorem familyObserved_eq (hc : c.left ≤ 169*b.ell) :
    familyObserved P b S c q cfg xs i f=
      if countOK (sourceSF P b S c q cfg xs i f) then
        headerAnswer P b S c q cfg xs i f
          (prepareChecked (P.familyInput b S cfg.1 c q f.rows) b.ell cfg.1
            (serializerWidth cfg.1 b.ell cfg.2.1) (sourceSettings P b c cfg f)).value
      else (none,i) := by
  have hv := checkedFamily_value P b S c q cfg f hc
  dsimp only at hv
  by_cases hcount : countOK (sourceSF P b S c q cfg xs i f)
  · rw [if_pos hcount]
    have hcount' := (count_source P b S c q cfg xs i f).mp hcount
    rw [if_pos hcount'] at hv
    generalize hh : (prepareChecked (P.familyInput b S cfg.1 c q f.rows) b.ell cfg.1
      (serializerWidth cfg.1 b.ell cfg.2.1) (sourceSettings P b c cfg f)).value = o at hv ⊢
    cases o with
    | none => exact familyObserved_none P b S c q cfg xs i f hv
    | some hdr =>
      unfold headerAnswer checkAnswer
      dsimp only
      simp only [Option.bind_some] at hv
      by_cases ok : (retryCheck hdr ((cfg.1+15)*b.ell)
          ((sourceSettings P b c cfg f).trial.K*2*(sourceSettings P b c cfg f).trial.bits)
          (sourceSettings P b c cfg f).geom.mass (localCoeff cfg.1*b.ell)
          (retryCap cfg.1 b.ell (P.n+P.redEdges))).value=true
      · rw [if_pos ok] at hv ⊢
        exact familyObserved_some P b S c q cfg xs i f hdr hv
      · rw [if_neg ok] at hv ⊢
        exact familyObserved_none P b S c q cfg xs i f hv
  · rw [if_neg hcount]
    have hcount' := fun h=>(hcount ((count_source P b S c q cfg xs i f).mpr h))
    rw [if_neg hcount'] at hv
    exact familyObserved_none P b S c q cfg xs i f hv

variable (F : ℕ) (hF : F≤P.capSum) (hcap : ∀ e,0<P.cap e)
    (hb : Setup.Rep P F b) (hc : P.PhysicalStage b.ell c) (hf : P.FamilyWithin b f)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤cfg.2.2)
    (hS : 0<S) (hgrid : S≤2^(cfg.2.1*b.ell)) (hq : (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value=true)

include hF hcap hb hc hf hC hS hgrid hq in
/-- The actual packed family dispatch exactly follows the linked
source provider at every physically represented reached stage. -/
-- Sketch: Substitute the exact public settings, then use the
-- actual sparse builder and all subsequent guard equalities.
theorem runSettings_source :
    runSettings (sourceFamily P b S c q cfg xs i f)=
      sourceRefined P b S c q xs (familyObserved P b S c q cfg xs i f) := by
  have hs := (settings_bounds P b S c q cfg xs i f F hF hcap hb hc hf hC).1
  unfold runSettings
  rw [settings_source_eq P b S c q cfg xs i f hs]
  rw [familyObserved_eq P b S c q cfg xs i f hc.1]
  by_cases h : countOK (sourceSF P b S c q cfg xs i f)
  · rw [if_pos h,if_pos h]
    exact runBuilder_source P b S c q cfg xs i f F hF hcap hb hc hf hC hS hgrid hq
  · rw [if_neg h,if_neg h]
    rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine

import BlockFlow.Impl.Finite.StageWords.Controller.FamilyPreparation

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

/-- Read the actual family-local source preparation's value
through its stage, settings count, header and retry tests. -/
-- Sketch: Substitute the actual computed shape settings and
-- rational input into the independently checked value theorem.
theorem checkedFamily_value (hc : c.left ≤ 169*b.ell) :
    (P.checkedFamilyPrepare b S cfg.1 cfg.2.1 c q f.rows).value=
      let u := sourceSettings P b c cfg f
      let x := P.familyInput b S cfg.1 c q f.rows
      if u.trial.K ≤ iterationCap cfg.1 b.ell (P.n+P.redEdges) ∧ u.trial.bits ≤ digitCap cfg.1 b.ell then
        (prepareChecked x b.ell cfg.1 (serializerWidth cfg.1 b.ell cfg.2.1) u).value.bind (fun hdr =>
          if (retryCheck hdr ((cfg.1+15)*b.ell) (u.trial.K*2*u.trial.bits) u.geom.mass
            (localCoeff cfg.1*b.ell) (retryCap cfg.1 b.ell (P.n+P.redEdges))).value then some ⟨x,u,hdr⟩ else none)
      else none := by
  simp only [BlockFlow.MaxFlow.Input.checkedFamilyPrepare,hc,if_true,
    sourceSettings,BlockFlow.MaxFlow.Input.familyInput,checkedSettings_value]


end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine

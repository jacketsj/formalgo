import BlockFlow.Impl.Finite.StageWords.Controller.FamilyShapeReplay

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

-- The observation of an independently prepared header is a
-- pure function of the checked value and remaining binary tape.
def observePrepared {L : ℕ} (pre : FiniteMeter (Option (P.CheckedCall L))) :
    Option (PointData P.n P.redEdges P.redEdges) × ℕ :=
  match pre.value with
  | none => (none,i)
  | some v =>
    let z := run xs (repeatDraw drawDigit (Serialization.tapeSize b.ell cfg.1 v.settings)) i
    (pointFilter (pointBits cfg.1 b.ell cfg.2.1)
      (preparedRun q v.input S b.ell cfg.1 v.settings v.header z.1).value,z.2)

/-- Pure indexed observation forgets the work of the source
preparation and retains its exact numerical requests. -/
-- Sketch: Match the abstract checked preparation and link the
-- actual repeated source bit draw in the successful branch.
theorem observePrepared_link {L : ℕ} (pre : FiniteMeter (Option (P.CheckedCall L))) :
    let m : Method FiniteRandomRet (FiniteMeter (Option (PointData P.n P.redEdges P.redEdges))) := do
      match pre.value with
      | none => pure ⟨none,pre.work⟩
      | some v =>
        let bs ← repeatDraw finiteBit (Serialization.tapeSize b.ell cfg.1 v.settings)
        let out := preparedRun q v.input S b.ell cfg.1 v.settings v.header bs
        pure ⟨out.value,pre.work+⟨4*bs.length+4,0,out.cost⟩⟩
    let z := run xs (m.link drawRandom) i
    (pointFilter (pointBits cfg.1 b.ell cfg.2.1) z.1.value,z.2)=observePrepared P b S q cfg xs i pre := by
  dsimp only
  unfold observePrepared
  cases hp : pre.value with
  | none => rfl
  | some v =>
    simp only [Method.link_bind,repeatDraw_link,run_bind]
    rfl

-- Sketch: Specialize the abstract observation to the actual
-- checked family preparation, without expanding its arithmetic.
theorem familyObserved_prepared : familyObserved P b S c q cfg xs i f=
    observePrepared P b S q cfg xs i (P.checkedFamilyPrepare b S cfg.1 cfg.2.1 c q f.rows) := by
  exact observePrepared_link P b S q cfg xs i _

-- Sketch: A failed preparation consumes no bits.
theorem familyObserved_none (h : (P.checkedFamilyPrepare b S cfg.1 cfg.2.1 c q f.rows).value=none) :
    familyObserved P b S c q cfg xs i f=(none,i) := by
  rw [familyObserved_prepared P b S c q cfg xs i f]
  unfold observePrepared
  rw [h]

-- Sketch: A present header has exactly the original point input
-- and public settings. Replay its full numerical segment.
theorem familyObserved_some (hdr : Retry.Header)
    (h : (P.checkedFamilyPrepare b S cfg.1 cfg.2.1 c q f.rows).value=
      some ⟨P.familyInput b S cfg.1 c q f.rows,sourceSettings P b c cfg f,hdr⟩) :
    familyObserved P b S c q cfg xs i f=preparedAnswer P b S c q cfg xs i f hdr := by
  rw [familyObserved_prepared P b S c q cfg xs i f]
  unfold observePrepared
  rw [h]
  rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine

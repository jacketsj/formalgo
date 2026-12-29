import BlockFlow.Impl.Finite.StageWords.Controller.RefineReadoutRegion

/-! The actual header guard precedes the independent tape
slice, retry launch and checked readout. The guard returns
its original header, while the completed digit slice
returns the original tape. The solver consumes the header
and retains only the state needed by physical readout. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Finite BlockFlow.Gen.BinaryReplay
open BlockFlow.Impl.Settings

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

noncomputable def retryPowerPrep := verified_moving_action(fun x : RetryFrame=>
  ((localCoeff (a x.1.1.1)*ell x.1.1.1,C x.1.1.1),x))
noncomputable def retryPowerRegion := retryPowerPrep.thenDo (powerRegion.first RetryFrame)
/-- The row scan consumes only its header and scalar controls,
returning the same header to the original settings frame. -/
def retryGuardKeep (z : RetryCheckFrame) : RetryGuard.Input × SettingsFrame :=
  ((retryGuardPrepareOutput z).1,z.2.1)
noncomputable def retryGuardKeepRegion := verified_moving_action(retryGuardKeep)
noncomputable def retryGuardFinish := verified_moving_action(fun z : (Retry.Header × ℕ) × SettingsFrame=>
  ((z.2,z.1.1),z.1.2))
noncomputable def retryGuardStage : VerifiedRegion (fun x : RetryFrame => (x,RetryGuard.ok (retryGuardInput x))) :=
  (((retryPowerRegion.thenDo retryGuardKeepRegion).thenDo (retryGuardRegion.first SettingsFrame)).thenDo retryGuardFinish)

/-- Hold precisely the original point and graph family needed
by accepted readout, the actual solver header and the two
independent digit-count scalars. The original tape is owned
by the slice region until it returns. -/
abbrev DrawKeep := Retry.Header × Config × Boundary.Input × (List ℕ × List ℕ) × Words.Param × ℕ × ℕ
def drawSplit (x : RetryFrame) : TapeWords.Input × DrawKeep :=
  (draw x,x.2,x.1.1.1.1,x.1.1.1.2.1,x.1.1.2,x.1.2.1,retries x.1,sliceWidth x.1)
noncomputable def drawPrepRegion := verified_moving_action(drawSplit)
def drawFinish (z : (TapeWords.Input × List ℕ) × DrawKeep) : Retry.Input × RetryView :=
  let h := z.2.1
  let k := z.2.2
  let t := z.1.1
  ((h,k.2.2.2.2.1,k.2.2.2.2.2,z.1.2),
    (k.1,(k.2.1,t.1,t.2.1+t.2.2)),k.2.2.1,k.2.2.2.1,h.1.2.1.1)
noncomputable def drawFinishRegion := verified_moving_action(drawFinish)
/-- The actual slice's returned input supplies the retained
original tape and the complete consumed offset. No clone of
the large retry header is needed at the outer call boundary. -/
noncomputable def drawRegion : VerifiedRegion (fun x : RetryFrame => (retryInput x,retryView x)) :=
  ((drawPrepRegion.thenDo (tapeRegion.first DrawKeep)).thenDo drawFinishRegion).congr (fun _=>rfl)
noncomputable def retrySwap := verified_moving_action(fun z : (Engine.FixedGrid.Storage.Dynamic × ℕ) × RetryView => (z.2,z.1))
noncomputable def retryStageRegion (r : VerifiedRegion Retry.flagResult) : VerifiedRegion (fun x : RetryFrame => (retryView x,Retry.flagResult (retryInput x))) :=
  ((drawRegion.thenDo (r.first RetryView)).thenDo retrySwap)
noncomputable def retryAcceptPrep := verified_moving_action(fun z : RetryFrame × ℕ=>z.1)
noncomputable def acceptedRetryRegion (r : VerifiedRegion Retry.flagResult) :
    VerifiedRegion (fun z : RetryFrame × ℕ => afterRetry z.1 (Retry.flagResult (retryInput z.1))) :=
  ((retryAcceptPrep.thenDo (retryStageRegion r)).thenDo afterViewRegion).congr
    (fun z=>afterView_eq (z.1,Retry.flagResult (retryInput z.1)))
noncomputable def rejectedRetryRegion := verified_moving_action(fun z : RetryFrame × ℕ=>failed z.1.1.1.1.2)
noncomputable def retryProbe := compile_checked_probe(fun z : RetryFrame × ℕ=>z.2=1)
/-- The actual guarded retry stage, with real charges for
accepted and rejected paths. -/
noncomputable def runRetryRegion (r : VerifiedRegion Retry.flagResult) : VerifiedRegion runRetry :=
  (retryGuardStage.thenDo (VerifiedRegion.branch (fun z : RetryFrame × ℕ=>z.2=1) retryProbe
    (acceptedRetryRegion r) rejectedRetryRegion)).congr (fun x=>by unfold runRetry; rfl)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine

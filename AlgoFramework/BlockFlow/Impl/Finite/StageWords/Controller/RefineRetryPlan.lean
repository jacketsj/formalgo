import BlockFlow.Impl.Finite.StageWords.Controller.RefineReadoutPlan

/-! Pre-execution retry guard and actual independent tape slice.
No tape entries are copied until the serialized header passes
its declared-support, arithmetic-size and work checks. -/
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Gen.BinaryReplay

abbrev RetryCheckFrame := ℕ × RetryFrame

def retryGuardPower : Algorithm (fun x : RetryFrame =>
    (power x.1.1.1 (localCoeff (a x.1.1.1)*ell x.1.1.1),x)) :=
  (Library.cappedPowerPlan.first RetryFrame).prepare (fun x : RetryFrame =>
    ((localCoeff (a x.1.1.1)*ell x.1.1.1,C x.1.1.1),x))
def retryGuardPrepareOutput (z : RetryCheckFrame) : RetryGuard.Input × RetryFrame :=
  let f := z.2
  let k := f.1.1.1
  ((f.2,retries f.1,sliceWidth f.1,BlockFlow.Impl.Settings.Words.mass f.1.2.2.1,
    localCoeff (a k)*ell k,z.1,retryCap (a k) (ell k) (n k+m k)),f)
def retryGuardPrepare : Algorithm retryGuardPrepareOutput :=
  ((ClonePlan.plan RetryFrame).second ℕ).map (fun z =>
    let f := z.2.1
    let k := f.1.1.1
    ((f.2,retries f.1,sliceWidth f.1,BlockFlow.Impl.Settings.Words.mass f.1.2.2.1,
      localCoeff (a k)*ell k,z.1,retryCap (a k) (ell k) (n k+m k)),z.2.2))

def retryGuardPlan : Algorithm (fun x : RetryFrame => (x,RetryGuard.ok (retryGuardInput x))) :=
  ((retryGuardPower.thenDo retryGuardPrepare).thenDo (RetryGuard.plan.first RetryFrame)).map
    (fun z => (z.2,z.1.2))

/-- Preserve the actual retry frame for the later sparse
readout; the independent slice has its own storage. -/
def drawPrepare : Algorithm (fun x : RetryFrame => (draw x,x)) :=
  (ClonePlan.plan RetryFrame).map (fun x => (draw x.1,x.2))
abbrev DrawFrame := (TapeWords.Input × List ℕ) × RetryFrame

def drawStage : Algorithm (fun x : RetryFrame => (TapeWords.output (draw x),x)) :=
  (drawPrepare.thenDo (TapeWords.plan.first RetryFrame)).map (fun z => (z.1.2,z.2))
def retryPrepare : Algorithm (fun x : RetryFrame => (retryInput x,x)) :=
  (drawStage.thenDo ((ClonePlan.plan RetryFrame).second (List ℕ))).map (fun z =>
    ((z.2.1.2,retries z.2.1.1,sliceWidth z.2.1.1,z.1),z.2.2))
def retryStage : Algorithm (fun x : RetryFrame => (x,Retry.flagResult (retryInput x))) :=
  (retryPrepare.thenDo (Retry.ownedPlan.first RetryFrame)).map Prod.swap

def acceptedRetry : Algorithm (fun z : RetryFrame × ℕ => afterRetry z.1 (Retry.flagResult (retryInput z.1))) :=
  (retryStage.thenDo afterRetryPlan).prepare Prod.fst

def runRetryPlan : Algorithm runRetry :=
  (retryGuardPlan.thenDo (Algorithm.branch (fun z : RetryFrame × ℕ => z.2=1)
    acceptedRetry (Algorithm.act (fun z => failed z.1.1.1.1.2)))).congr (fun x => by unfold runRetry; rfl)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine

import BlockFlow.Impl.Finite.OuterPhysicalProvider
import BlockFlow.Impl.Finite.StageWords.Controller.Action
import BlockFlow.Impl.Finite.StageWords.Controller.Split
import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrame
import BlockFlow.Impl.Finite.StageWords.Controller.RetryGuard
import BlockFlow.Impl.Finite.StageWords.Controller.Readout
import BlockFlow.Impl.Settings.Words.Plan
import BlockFlow.Impl.BuildWords.BuilderProgramGrowth
import BlockFlow.Impl.Finite.Serialization.PayloadHeaderWord
import BlockFlow.Gen.BinaryReplayWords

/-! Complete physical refinement dispatch with a modular raw
hierarchy callback. Every deterministic local service uses its
authoritative primitive input: actual public settings, actual
sparse builder rows, guarded header serialization, bounded
owned retry on its own digit slice, and accepted sparse
readout. The only open computation is the dyadic graph family. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Impl.Finite.Serialization BlockFlow.Impl.BuildWords
open BlockFlow.Impl.Settings BlockFlow.Ipm.Driver BlockFlow.Approx.Level
open BlockFlow.Impl.Finite

/-- Hierarchy capacity bound, risk exponent, scale bits,
common weight denominator and public raw magnitude cap;
then the actual split endpoint/weight arrays, tape and index. -/
abbrev GraphInput := (ℕ × ℕ × ℕ × ℕ × ℕ) × Split.Output × List ℕ × ℕ
abbrev GraphOutput := ℕ × (List ℕ × List ℕ) × ℕ
abbrev GraphCall := GraphInput → GraphOutput

def a (x : Configured) := x.1.1
def g (x : Configured) := x.1.2.1
def C (x : Configured) := x.1.2.2
def ell (x : Configured) := Boundary.ell x.2.1
def S (x : Configured) := Boundary.S x.2.1
def n (x : Configured) := Boundary.n x.2.1
def m (x : Configured) := Boundary.m x.2.1

def power (x : Configured) (e : ℕ) := Library.cappedPower e (C x)
def pointCap (x : Configured) := power x (pointBits (a x) (ell x) (g x))
def pointOK (p : PointWords) (B : ℕ) : Prop :=
  (∀ z∈p.1,z ≤ B) ∧ ∀ z∈p.2, magnitude z ≤ B
def pointFlag (p : PointWords) (B : ℕ) : Bool :=
  p.1.all (fun z => decide (z ≤ B)) && p.2.all (fun z => decide (magnitude z ≤ B))

def splitFlag (x : Configured) : Bool :=
  let z := power x (25*ell x)
  let B := power x (35*ell x)
  decide (0<S x) && (Split.nums x.2.1).all
    (fun u => decide (S x ≤ z*u ∧ z*u ≤ S x*(B+1)))

def graphInput (x : Configured) : GraphInput :=
  ((power x (35*ell x),gameExponent (a x+1),ell x,S x,C x),Split.output x.2.1,
    x.2.2.1,x.2.2.2)

def atIndex (x : State) (i : ℕ) : State := (x.1,x.2.1,i)
def failed (x : State) : Refined := (x,0)

abbrev FamilyFrame := Configured × (List ℕ × List ℕ)
def settingInput (x : FamilyFrame) : Words.Input :=
  ((a x.1,C x.1),(m x.1,ell x.1,x.1.2.1.2.1.2.2,x.2.1.length))
def u (x : FamilyFrame) := Words.settings (settingInput x)
abbrev SettingsFrame := FamilyFrame × Words.Output

def iters (x : SettingsFrame) := x.2.2.2.2.2.2.2.1
def bits (x : SettingsFrame) := x.2.2.2.1
def countOK (x : SettingsFrame) : Prop :=
  iters x ≤ iterationCap (a x.1.1) (ell x.1.1) (n x.1.1+m x.1.1) ∧
  bits x ≤ digitCap (a x.1.1) (ell x.1.1)
instance (x : SettingsFrame) : Decidable (countOK x) := by unfold countOK; infer_instance

def frameInput (x : SettingsFrame) : Frame.Input :=
  (x.1.1.2.1,(C x.1.1,Words.alpha x.2.1,Words.h x.2.1),x.1.2)
def builderOutput (x : SettingsFrame) := BuilderFrame.output (Frame.output (frameInput x))
def retries (x : SettingsFrame) := (a x.1.1+15)*ell x.1.1
def sliceWidth (x : SettingsFrame) := iters x*2*bits x
def tapeSize (x : SettingsFrame) := retries x*sliceWidth x

abbrev HeaderFrame := SettingsFrame × PayloadWords.Raw
def solverGrid (x : SettingsFrame) := power x.1.1 ((106*cutDegree (a x.1.1)+3286)*ell x.1.1)
def alphabet (x : SettingsFrame) := power x.1.1 (bits x)
def headerScalars (x : SettingsFrame) : HeaderWords.Scalars :=
  let k := cutDegree (a x.1.1)
  let e := ell x.1.1
  let N := solverGrid x
  let p := x.2.1
  let y := x.2.2.1
  let c := x.2.2.2
  ((N,e,k,106*k+3286,max (N*N) (alphabet x)),
    (Words.mu p,Words.h p,Words.eta p),
    (Words.N y,Words.pCount y,Words.qCount y,Words.U y,Words.mass y,Words.lo y,Words.hi y),
    (c.1,c.2.1,c.2.2.1,c.2.2.2.2.1))
def headerInput (x : HeaderFrame) : PayloadHeader.Input := (headerScalars x.1,x.2)
def headerCap (x : SettingsFrame) := power x.1.1
  (serializerWidth (a x.1.1) (ell x.1.1) (g x.1.1))
abbrev RetryFrame := SettingsFrame × Retry.Header
def retryGuardInput (x : RetryFrame) : RetryGuard.Input :=
  let z := x.1
  let a := a z.1.1
  let ell := ell z.1.1
  let b := localCoeff a*ell
  (x.2,retries z,sliceWidth z,Words.mass z.2.2.1,b,power z.1.1 b,
    retryCap a ell (n z.1.1+m z.1.1))
def draw (x : RetryFrame) : BlockFlow.Gen.BinaryReplay.TapeWords.Input :=
  (x.1.1.1.2.2.1,x.1.1.1.2.2.2,tapeSize x.1)
def retryInput (x : RetryFrame) : Retry.Input :=
  (x.2,retries x.1,sliceWidth x.1,BlockFlow.Gen.BinaryReplay.TapeWords.output (draw x))
def readoutInput (x : RetryFrame) (z : Engine.FixedGrid.Storage.Dynamic) : Readout.Input :=
  (x.1.1.1.2.1,x.1.1.2,x.1.2.1,x.2.1.2.1.1,z)

/-- Successful retry always consumes the entire independently
requested numerical bit segment, even if it stops at its
first good numerical attempt. -/
def afterRetry (x : RetryFrame) (z : Engine.FixedGrid.Storage.Dynamic × ℕ) : Refined :=
  let old := x.1.1.1.2
  let next := atIndex old (old.2.2+tapeSize x.1)
  if z.2=1 then
    let p := Readout.output (readoutInput x z.1)
    if pointFlag p (pointCap x.1.1.1) then (withPoint next p,1) else failed next
  else failed next

def runRetry (x : RetryFrame) : Refined :=
  if RetryGuard.ok (retryGuardInput x)=1 then afterRetry x (Retry.flagResult (retryInput x))
  else failed x.1.1.1.2

def runHeader (x : HeaderFrame) : Refined :=
  if HeaderGuard.ok (headerInput x,headerCap x.1)=1 then
    runRetry (x.1,PayloadHeader.build (headerInput x))
  else failed x.1.1.1.2

def runBuilder (x : SettingsFrame) : Refined :=
  let z := builderOutput x
  if z.1=1 then runHeader (x,z.2) else failed x.1.1.2

def runSettings (x : FamilyFrame) : Refined :=
  let z := (x,u x)
  if countOK z then runBuilder z else failed x.1.2

def afterGraph (x : Configured) (z : GraphOutput) : Refined :=
  let next := atIndex x.2 z.2.2
  if z.1=1 ∧ next.1.2.1.2.2 ≤ 169*ell x then runSettings ((x.1,next),z.2.1)
  else failed next

/-- Complete numerical callback, with all physical checks and
deterministic data transformations in their source order. -/
def output (call : GraphCall) (x : Configured) : Refined :=
  if pointFlag x.2.1.2.2.1 (pointCap x) && splitFlag x then
    afterGraph x (call (graphInput x))
  else failed x.2

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine

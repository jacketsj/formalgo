import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyPlan

/-! Complete deterministic refinement dispatcher over the
actual flat state, with a single modular graph call. The
initial point scan precedes the split scan, and each test
precedes its corresponding expensive call. -/
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library MachineKit.Control
open BlockFlow.Approx.Level

def pointPower : Algorithm (fun x : Configured => (pointCap x,x)) :=
  (Library.cappedPowerPlan.first Configured).prepare (fun x : Configured =>
    ((pointBits (a x) (ell x) (g x),C x),x))
def pointPrepare : Algorithm (fun z : ℕ × Configured => ((z.2.2.1.2.2.1,z.1),z.2)) :=
  ((ClonePlan.plan Configured).second ℕ).map (fun z => ((z.2.1.2.1.2.2.1,z.1),z.2.2))
def pointStage : Algorithm (fun x : Configured => (x,PointGuard.test (x.2.1.2.2.1,pointCap x))) :=
  (((pointPower.thenDo pointPrepare).thenDo (PointGuard.plan.first Configured)).map
    (fun z => (z.2,z.1.2)))

abbrev SplitFrame := Split.Output × Configured

def splitPrepare : Algorithm (fun x : Configured => (x.2.1,x)) :=
  (ClonePlan.plan Configured).map (fun z => (z.1.2.1,z.2))
def splitStage : Algorithm (fun x : Configured => (Split.output x.2.1,x)) :=
  splitPrepare.thenDo (Split.plan.first Configured)
def zPower (x : Configured) := power x (25*ell x)
def bPower (x : Configured) := power x (35*ell x)
def scaledStage : Algorithm (fun z : SplitFrame => (zPower z.2,z)) :=
  (Library.cappedPowerPlan.first SplitFrame).prepare (fun z : SplitFrame => ((25*ell z.2,C z.2),z))
abbrev ScaledFrame := ℕ × SplitFrame
def boundStage : Algorithm (fun z : ScaledFrame => (bPower z.2.2,z)) :=
  (Library.cappedPowerPlan.first ScaledFrame).prepare (fun z : ScaledFrame => ((35*ell z.2.2,C z.2.2),z))
abbrev SplitBounds := ℕ × ScaledFrame
abbrev GraphTail := ArcRowsWords.Input × Configured × ℕ

def splitGuardPrepare (z : SplitBounds) : SplitGuard.Input × GraphTail :=
  ((z.2.2.1.2,S z.2.2.2,z.2.1,z.1),z.2.2.1.1,z.2.2.2,z.1)
def splitScan : Algorithm (fun x : Configured =>
    let y := ((Split.nums x.2.1,S x,zPower x,bPower x) : SplitGuard.Input)
    ((y,SplitGuard.test y),(Split.output x.2.1).1,x,bPower x)) :=
  ((((splitStage.thenDo scaledStage).thenDo boundStage).map splitGuardPrepare).thenDo
    (SplitGuard.plan.first GraphTail))

abbrev CheckedSplit := (SplitGuard.Input × ℕ) × GraphTail

def graphPrepare (z : CheckedSplit) : GraphInput × Configured :=
  let x := z.2.2.1
  (((z.2.2.2,gameExponent (a x+1),ell x,S x,C x),(z.2.1,z.1.1.1),x.2.2.1,x.2.2.2),x)

/-- Retain the original configuration across the actual
hierarchy callback. The original tape is copied only once
here, with the copy charged on its real length. -/
def graphPreparePlan : Algorithm graphPrepare :=
  (ClonePlan.plan CheckedSplit).map (fun z =>
    let x := z.1.2.2.1
    (((z.1.2.2.2,gameExponent (a x+1),ell x,S x,C x),(z.1.2.1,z.1.1.1.1),x.2.2.1,x.2.2.2),z.2.2.2.1))

def graphStage (call : GraphCall) (p : Algorithm call) : Algorithm (fun z : CheckedSplit =>
    afterGraph z.2.2.1 (call (graphPrepare z).1)) :=
  ((graphPreparePlan.thenDo (p.first Configured)).map Prod.swap).thenDo afterGraphPlan

def afterSplitPlan (call : GraphCall) (p : Algorithm call) : Algorithm (fun x : Configured =>
    if splitFlag x then afterGraph x (call (graphInput x)) else failed x.2) :=
  (splitScan.thenDo (Algorithm.branch (fun z : CheckedSplit => z.1.2=1)
    (graphStage call p) (Algorithm.act (fun z => failed z.2.2.1.2)))).congr (fun x => by
      unfold splitFlag graphPrepare graphInput zPower bPower
      dsimp only
      simp only [SplitGuard.test_eq]
      split_ifs <;> simp_all [Split.output])

def plan (call : GraphCall) (p : Algorithm call) : Algorithm (output call) :=
  (pointStage.thenDo (Algorithm.branch (fun z : Configured × ℕ => z.2=1)
    ((afterSplitPlan call p).prepare Prod.fst) (Algorithm.act (fun z => failed z.1.2)))).congr
      (fun x => by unfold output PointGuard.test; dsimp only; split_ifs <;> simp_all [Split.output])

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine

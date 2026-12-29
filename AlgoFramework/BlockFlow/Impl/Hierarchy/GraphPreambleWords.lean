import BlockFlow.Impl.Hierarchy.ControlWords
import BlockFlow.Impl.Hierarchy.GraphRequest
import MachineKit.Retain
import MachineKit.VerifiedMoving
import MachineKit.MobileGrowth

/-! Physical boundary from the raw split graph request to the
hierarchy driver's resident graph, public numerical controls,
and indexed sign tape. The tape is moved unchanged. -/
namespace BlockFlow.Impl.Hierarchy.GraphPreambleWords

open Engine Engine.Library MachineKit.Control

abbrev Output := DriverWords.Input

def B (x : Input) := x.1.1
def r (x : Input) := x.1.2.1
def ell (x : Input) := x.1.2.2.1
def S (x : Input) := x.1.2.2.2.1
def C (x : Input) := x.1.2.2.2.2
def graph (x : Input) := x.2.1.1
def nums (x : Input) := x.2.1.2
def tape (x : Input) := x.2.2.1
def index (x : Input) := x.2.2.2
def n (x : Input) := (graph x).1
def m (x : Input) := (graph x).2.1

/-- The source dimension branch, plus the metadata conditions
of the actual flat split graph. The source grid and cap are positive. -/
def preambleOK (x : Input) : Prop :=
  n x ≤ B x ∧ m x ≤ B x ∧ 0<S x ∧ 0<C x ∧
    (graph x).2.2.length=m x ∧ (nums x).length=m x
instance (x : Input) : Decidable (preambleOK x) := by unfold preambleOK; infer_instance

def controlInput (x : Input) : ControlWords.Input := (n x,m x,B x,r x,ell x,S x,C x)
abbrev Saved := Nat × Nat × SplitInput × List Nat × Nat
abbrev Controlled := ControlWords.Output × Saved
def controlPrepare (x : Input) : ControlWords.Input × Saved :=
  (controlInput x,C x,S x,x.2.1,tape x,index x)
def controlled (x : Input) : Controlled :=
  (ControlWords.output (controlInput x),(controlPrepare x).2)

def controlCore : Algorithm ControlWords.output :=
  ⟨ControlWords.plan.kernel,ControlWords.work,ControlWords.solves⟩
def preparePlan : Algorithm controlPrepare := Algorithm.act controlPrepare
def controlPlan : Algorithm controlled := preparePlan.thenDo (controlCore.first Saved)
def controlWork (x : Input) := 1+ControlWords.work (controlInput x)
theorem controls : controlPlan.kernel.Solves (fun x y => y=controlled x) controlWork :=
  controlPlan.correct

abbrev Held := Nat × Nat × DriverWords.Control × List Nat × Nat
def graphPrepare (z : Controlled) : GraphInputWords.Input × Held :=
  ((z.1.2.1,z.2.2.1,z.2.2.2.1.1,z.2.2.2.1.2),
    z.1.1,z.2.1,z.1.2.2,z.2.2.2.2.1,z.2.2.2.2.2)
def publish (z : DriverWords.Graph × Held) : Output :=
  (z.2.1,z.2.2.1,z.2.2.2.1,z.1,z.2.2.2.2)

def graphCore : Algorithm GraphInputWords.output :=
  ⟨GraphInputWords.plan.kernel,GraphInputWords.work,GraphInputWords.solves⟩
def graphStage (x : Controlled) : Output := publish (GraphInputWords.output (graphPrepare x).1,(graphPrepare x).2)
def graphPlan : Algorithm graphStage := ((graphCore.first Held).prepare graphPrepare).map publish

def output (x : Input) : Output := graphStage (controlled x)
def plan : Algorithm output := controlPlan.thenDo graphPlan
def work (x : Input) := controlWork x+GraphInputWords.work (graphPrepare (controlled x)).1+2

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change controlWork x+(1+GraphInputWords.work (graphPrepare (controlled x)).1+1) ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound plan_cost

-- The retained tape and graph arrays use verified moving actions.
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 16384

noncomputable def prepareTree : InvariantProgram preparePlan.kernel := .infer _
noncomputable def prepareRegion : VerifiedRegion controlPrepare := verified_moving_action(controlPrepare)
noncomputable def prepareCode : Mobile preparePlan.kernel prepareRegion.limit := prepareRegion.code

theorem prepares : preparePlan.kernel.Solves (fun x y => y=controlPrepare x) (fun _ => 1) :=
  preparePlan.correct

instance : Growth controlWork := by
  letI : Growth (fun y : ControlWords.Input × Saved => ControlWords.work y.1) :=
    Growth.fst (B := Saved) ControlWords.work
  letI : Growth (fun x : Input => ControlWords.work (controlInput x)) :=
    prepareCode.nextGrowth prepares (fun y => ControlWords.work y.1)
  unfold controlWork
  infer_instance

noncomputable def controlTree : InvariantProgram controlPlan.kernel :=
  .thenDo (.cached prepareCode prepareTree) (.retain ControlWords.code ControlWords.tree Saved)
noncomputable def controlRegion : VerifiedRegion controlled :=
  prepareRegion.thenDo (ControlWords.region.first Saved)
noncomputable def controlCode : Mobile controlPlan.kernel controlRegion.limit := controlRegion.code

def graphPreparePlan : Algorithm graphPrepare := Algorithm.act graphPrepare
noncomputable def graphPrepareTree : InvariantProgram graphPreparePlan.kernel := .infer _
noncomputable def graphPrepareRegion : VerifiedRegion graphPrepare := verified_moving_action(graphPrepare)
noncomputable def graphPrepareCode : Mobile graphPreparePlan.kernel graphPrepareRegion.limit :=
  graphPrepareRegion.code

theorem graphPrepares : graphPreparePlan.kernel.Solves (fun x y => y=graphPrepare x) (fun _ => 1) :=
  graphPreparePlan.correct

instance : Growth work := by
  letI : Growth (fun y : GraphInputWords.Input × Held => GraphInputWords.work y.1) :=
    Growth.fst (B := Held) GraphInputWords.work
  letI : Growth (fun z : Controlled => GraphInputWords.work (graphPrepare z).1) :=
    graphPrepareCode.nextGrowth graphPrepares (fun y => GraphInputWords.work y.1)
  letI : Growth (fun x : Input => GraphInputWords.work (graphPrepare (controlled x)).1) :=
    controlCode.nextGrowth controls (fun z => GraphInputWords.work (graphPrepare z).1)
  unfold work
  infer_instance

noncomputable def graphTree : InvariantProgram graphPlan.kernel :=
  .thenDo (.thenDo (.cached graphPrepareCode graphPrepareTree)
    (.retain GraphInputWords.code GraphInputWords.tree Held)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.cached controlCode controlTree) graphTree
noncomputable def graphRegion : VerifiedRegion graphStage :=
  ((graphPrepareRegion.thenDo
    ((VerifiedRegion.ofBound graphCore GraphInputWords.code GraphInputWords.work (fun _ => le_rfl)).first Held)).thenDo
      (verified_moving_action(publish)))
noncomputable def physicalRegion : VerifiedRegion output := controlRegion.thenDo graphRegion
noncomputable def code : Mobile plan.kernel physicalRegion.limit := physicalRegion.code
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

noncomputable def region : VerifiedRegion output :=
  VerifiedRegion.ofBound plan code work plan_cost

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Hierarchy.GraphPreambleWords

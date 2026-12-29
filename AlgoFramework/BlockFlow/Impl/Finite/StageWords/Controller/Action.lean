import BlockFlow.Impl.Finite.StageWords.Controller.Step
import BlockFlow.Impl.Finite.StageWords.Controller.TrimMachine
import BlockFlow.Impl.Finite.StageWords.BoundaryMachine
import Engine.ClonePlan
import MachineKit.Retain

/-! Physical configured stage action. The shared provider
configuration is a runtime scalar frame of hierarchy reliability,
outer grid degree and public arithmetic cap. No caller tape
or static arrays are duplicated by a stage transition. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.Library MachineKit.Control

abbrev Config := ℕ × ℕ × ℕ
abbrev Configured := Config × State
abbrev ConfiguredReply := Config × Reply
abbrev ConfiguredRefine := Configured → Refined

def configuredStep (call : ConfiguredRefine) (x : Configured) : ConfiguredReply :=
  (x.1,step (fun y => call (x.1,y)) x.2)

/-- Primitive boundary consumes the numerical cursor and static
frame, retaining exactly the caller tape and its index. -/
def boundaryStage : Algorithm (fun x : Configured => (x.1,boundaryReply x.2)) :=
  ((Boundary.plan.first (Config × List ℕ × ℕ)).prepare
    (fun x : Configured => (x.2.1,x.1,x.2.2.1,x.2.2.2))).map
      (fun z => (z.2.1,((z.1.1,z.1.2.2.1),z.2.2.1,z.2.2.2),z.1.2.1,z.1.2.2.2))

abbrev TrimTail := Config × Boundary.Env × (ℕ × ℕ × ℕ) × StagePairs × List ℕ × ℕ
abbrev TrimResult := Config × Refined

/-- Trim consumes the old primal and prices and supplies
the returned flat point while retaining untouched stage
controls and the original tape. -/
def trimStage : Algorithm (fun x : Configured =>
    let r := Trim.output (trimInput x.2)
    (x.1,withPoint x.2 r.2,r.1)) :=
  ((Trim.plan.first TrimTail).prepare (fun x : Configured =>
    (trimInput x.2,x.1,x.2.1.1,x.2.1.2.1,x.2.1.2.2.2,x.2.2.1,x.2.2.2))).map
      (fun z => (z.2.1,((z.2.2.1,z.2.2.2.1,z.1.2,z.2.2.2.2.1),
        z.2.2.2.2.2.1,z.2.2.2.2.2.2),z.1.1))

def advancePhysical (z : TrimResult) : Config × State × ℕ :=
  if z.2.2=1 then (z.1,withLeft z.2.1 (z.2.1.1.2.1.2.2-1),0)
  else (z.1,z.2.1,1)

def finishRefine : Algorithm (fun z : TrimResult => (z.1,afterRefine z.2)) :=
  ((Algorithm.act advancePhysical).thenDo
    (Algorithm.appendRowsNat (fun _ : Config × State × ℕ => 0) (fun _ => 0))).map
      (fun z => (z.1.1,z.1.2.1,z.1.2.2,z.2)) |>.congr
    (fun z => by unfold advancePhysical afterRefine; split_ifs <;> rfl)

def abortTrim : Algorithm (fun z : TrimResult => (z.1,z.2.1,1,([] : List ℕ))) :=
  (Algorithm.appendRowsNat (fun _ : TrimResult => 0) (fun _ => 0)).map
    (fun z => (z.1.1,z.1.2.1,1,z.2))

/-- Successful trim is passed to the actual numerical callback;
the result's flag alone determines continuing/terminal code. -/
def callStage (call : ConfiguredRefine) (p : Algorithm call) :
    Algorithm (fun z : TrimResult => (z.1,afterRefine (call (z.1,z.2.1)))) :=
  ((p.first Config).prepare (fun z : TrimResult => ((z.1,z.2.1),z.1))).thenDo
    (finishRefine.prepare (fun z => (z.2,z.1)))

def activeStage (call : ConfiguredRefine) (p : Algorithm call) :
    Algorithm (fun x : Configured => (x.1,activeOutput (fun y => call (x.1,y)) x.2)) :=
  (trimStage.thenDo (Algorithm.branch (fun z : TrimResult => z.2.2=1)
    (callStage call p) abortTrim)).congr (fun x => by
      unfold activeOutput
      dsimp only
      split_ifs <;> rfl)

def stepPlan (call : ConfiguredRefine) (p : Algorithm call) : Algorithm (configuredStep call) :=
  (Algorithm.branch (fun x : Configured => x.2.1.2.1.2.2=0)
    boundaryStage (activeStage call p)).congr (fun x => by
      unfold configuredStep step
      split_ifs <;> rfl)

/-- One step uses the already compiled deterministic boundary
and singleton trim, and retains the numerical call's own
precompiled region independently. -/
noncomputable def boundaryTree : InvariantProgram boundaryStage.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Boundary.machineCode Boundary.tree
    (Config × List ℕ × ℕ))) (.infer _)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller

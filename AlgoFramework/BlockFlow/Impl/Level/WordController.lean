import Engine.MeteredBranch
import BlockFlow.Impl.Level.WordVisit
import BlockFlow.Impl.Level.WordArena
import Engine.MeteredCountdown
import MachineKit.Retain

/-! # Depth-first level controller on a resident graph

One global arena stores the disjoint pending parents. Each task
carries its little-endian split-label prefix and remaining depth.
A split writes its children in stable order and pushes right before
left, exactly the source traversal. A leaf scatters labels directly
into original positions. Stack space is bounded by the public depth.
-/
namespace BlockFlow.Impl.Level.WordController
open Engine MachineKit.Control
open BlockFlow.Impl.CMGGame
open WordArena

abbrev Input := WordVisit.Input
abbrev Output := Input × List Nat × Nat
abbrev Store := List Nat × List Nat × List Frame × Nat
abbrev State := Input × NaturalPackedParent.Scratch × Store × Nat

def input (s : State) := s.1
def scratch (s : State) := s.2.1
def arena (s : State) := s.2.2.1.1
def labels (s : State) := s.2.2.1.2.1
def stack (s : State) := s.2.2.1.2.2.1
def sp (s : State) := s.2.2.1.2.2.2
def fuel (s : State) := s.2.2.2
def flag (s : State) : Nat := if sp s=0 then 1 else 0

def graphN (x : Input) := x.2.1.1
def cap (x : Input) := LocalSetupWords.cap x.1
def H (x : Input) := LocalSetupWords.depth x.1
def budget (x : Input) := 2*graphN x*(H x+1)+1
def root (x : Input) : Frame := (0,graphN x,H x,0,1)
def frame (s : State) : Frame := Coordinates.read (stack s) (sp s-1)

def init (x : Input) : State :=
  (x,(List.replicate (graphN x) 0,List.replicate (graphN x) 0),
    ((List.range (graphN x)),List.replicate (graphN x) 0,(List.replicate (H x+1) (default : Frame)).set 0 (root x),1),budget x)
def marksPlan := Algorithm.appendRowsDefault Nat graphN
abbrev Marks := Input × List Nat
def ranksPlan := Algorithm.appendRowsDefault Nat (fun z : Marks => graphN z.1)
abbrev Ranks := Marks × List Nat
def arenaPlan := Algorithm.fillRows (fun z : Ranks => graphN z.1.1) (fun _ i => i)
abbrev Arena := Ranks × List Nat
def labelsPlan := Algorithm.appendRowsDefault Nat (fun z : Arena => graphN z.1.1.1)
abbrev Labelled := Arena × List Nat
def stackPlan := Algorithm.appendRowsDefault Frame (fun z : Labelled => H z.1.1.1.1+1)
abbrev Allocated := Labelled × List Frame

def initFrame (z : Allocated) :=
  let x := z.1.1.1.1.1
  (x,(z.1.1.1.1.2,z.1.1.1.2),(z.1.1.2,z.1.2,z.2,1),budget x)
def setRoot (z : State) : State := (input z,scratch z,(arena z,labels z,(stack z).set 0 (root (input z)),1),fuel z)
def initPlan : Algorithm init := ((((((marksPlan.thenDo ranksPlan).thenDo arenaPlan).thenDo labelsPlan).thenDo stackPlan).map initFrame).map setRoot).congr (by intro x; simp [initFrame,setRoot,init,arena,labels,stack,input,scratch,fuel])
def initWork (x : Input) := 6*graphN x+H x+12

theorem init_solves : initPlan.kernel.Solves (fun x y => y=init x) initWork := by
  apply initPlan.correct.bound; intro x
  change graphN x+1+(graphN x+1)+(graphN x+1+(2*graphN x+3))+(graphN x+1)+(H x+1+1)+1+1≤_
  unfold initWork; omega

abbrev LeafSaved := Input × NaturalPackedParent.Scratch × List Frame × Nat × Nat

def leafPrepare (s : State) : Leaf × LeafSaved := (((frame s,arena s),labels s),input s,scratch s,stack s,sp s,fuel s)
def leafFinish (z : (Slice × List Nat) × LeafSaved) : State :=
  (z.2.1,z.2.2.1,(z.1.1.2,z.1.2,z.2.2.2.1,z.2.2.2.2.1-1),z.2.2.2.2.2-1)
def leaf (s : State) := leafFinish (((leafPrepare s).1.1,scatter (leafPrepare s).1),(leafPrepare s).2)

def leafCore : Algorithm (fun x : Leaf => (x.1,scatter x)) := ⟨scatterPlan.kernel,scatterWork,scatter_solves⟩
def leafPlan : Algorithm leaf := ((leafCore.first LeafSaved).prepare leafPrepare).map leafFinish

def simpleLeaf (s : State) : Prop := depth (frame s)=0 ∨ len (frame s)=0
instance (s : State) : Decidable (simpleLeaf s) := inferInstanceAs (Decidable (_ ∨ _))

abbrev ReadSaved := Input × NaturalPackedParent.Scratch × List Nat × List Frame × Nat × Nat
abbrev Readed := (Slice × List Nat) × ReadSaved

def readPrepare (s : State) : Slice × ReadSaved := ((frame s,arena s),input s,scratch s,labels s,stack s,sp s,fuel s)
def readStage (s : State) : Readed := (((frame s,arena s),read (frame s,arena s)),(readPrepare s).2)
def readCore : Algorithm (fun x : Slice => (x,read x)) := ⟨readPlan.kernel,readWork,read_solves⟩
def takePlan : Algorithm readStage := (readCore.first ReadSaved).prepare readPrepare

abbrev VisitedSaved := Frame × List Nat × List Nat × List Frame × Nat × Nat
abbrev Visited := WordVisit.Output × VisitedSaved

def visitPrepare (z : Readed) : WordVisit.Work × VisitedSaved :=
  ((z.2.1,z.2.2.1,z.1.2),z.1.1.1,z.1.1.2,z.2.2.2.1,z.2.2.2.2)
def visitStage (node : WordVisit.NodeInput → WordVisit.NodeOutput) (z : Readed) : Visited :=
  (WordVisit.output node (visitPrepare z).1,(visitPrepare z).2)
def visitPlan {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) : Algorithm (visitStage node) :=
  ((⟨(WordVisit.plan p).kernel,WordVisit.work p,WordVisit.solves p⟩ : Algorithm (WordVisit.output node)).first VisitedSaved).prepare visitPrepare

def restore (z : Visited) : State := (z.1.1.1,z.1.1.2.1,(z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1),z.2.2.2.2.2.2)
def failed (z : Visited) : Prop := z.1.2.1≠1
instance (z : Visited) : Decidable (failed z) := inferInstanceAs (Decidable (_ ≠ _))
def failStage (z : Visited) := leaf (restore z)
def failPlan : Algorithm failStage := leafPlan.prepare restore

abbrev SplitSaved := Input × NaturalPackedParent.Scratch × List Nat × List Frame × Nat × Nat × Nat

def splitPrepare (z : Visited) : WordArena.Input × SplitSaved :=
  let s := restore z
  (((z.2.1,z.1.1.2.2,z.1.2.2.2),arena s),input s,scratch s,labels s,stack s,sp s,fuel s,z.1.2.2.1)
def leftFrame (x : Input) (f : Frame) (k : Nat) : Frame := (start f,k,depth f-1,label f,min (cap x) (2*place f))
def rightFrame (x : Input) (f : Frame) (k cont : Nat) : Frame :=
  (min (graphN x) (start f+k),len f-k,if cont=1 then depth f-1 else 0,min (cap x) (label f+place f),min (cap x) (2*place f))

def stackRight (z : (Local × Nat × List Nat) × SplitSaved) : (Local × Nat × List Nat) × SplitSaved :=
  let x := z.2
  let f := z.1.1.1
  (z.1,x.1,x.2.1,x.2.2.1,x.2.2.2.1.set (x.2.2.2.2.1-1) (rightFrame x.1 f z.1.2.1 x.2.2.2.2.2.2),x.2.2.2.2)
def stackLeft (z : (Local × Nat × List Nat) × SplitSaved) : State :=
  let x := z.2
  let f := z.1.1.1
  (x.1,x.2.1,(z.1.2.2,x.2.2.1,x.2.2.2.1.set x.2.2.2.2.1 (leftFrame x.1 f z.1.2.1),min x.2.2.2.1.length (x.2.2.2.2.1+1)),x.2.2.2.2.2.1-1)
def splitFinish (z : (Local × Nat × List Nat) × SplitSaved) := stackLeft (stackRight z)
def splitStage (z : Visited) := splitFinish (partition (splitPrepare z).1,(splitPrepare z).2)
def partCore : Algorithm partition := ⟨partitionPlan.kernel,partitionWork,partition_solves⟩
def splitPlan : Algorithm splitStage := (((partCore.first SplitSaved).prepare splitPrepare).map stackRight).map stackLeft

def afterVisit (z : Visited) := if failed z then failStage z else splitStage z
def visitFinishPlan : Algorithm afterVisit := Algorithm.branchMetered failed failPlan splitPlan

def nonleaf (node : WordVisit.NodeInput → WordVisit.NodeOutput) (s : State) := afterVisit (visitStage node (readStage s))
def nonleafPlan {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) : Algorithm (nonleaf node) := (takePlan.thenDo (visitPlan p)).thenDo visitFinishPlan

def step (node : WordVisit.NodeInput → WordVisit.NodeOutput) (s : State) := if simpleLeaf s then leaf s else nonleaf node s
def stepPlan {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) : Algorithm (step node) := Algorithm.branchMetered simpleLeaf leafPlan (nonleafPlan p)

/-- The leaf fee is proportional to the occupied range. The nonleaf
fee uses its actual packed parent request and local mask traversal. -/
def price {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) (s : State) : Nat :=
  if simpleLeaf s then scatterWork (leafPrepare s).1+3 else
    let z := readStage s
    let y := visitStage node z
    readWork (readPrepare s).1 + WordVisit.work p (visitPrepare z).1+
      (if failed y then scatterWork (leafPrepare (restore y)).1+3 else partitionWork (splitPrepare y).1+3)+4

-- Sketch: Add the two frame actions per retained pass and the
-- branch guard. Only the chosen local terminal region is charged.
theorem step_price {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) (s : State) : (stepPlan p).cost s ≤ price p s := by
  change 1+(if simpleLeaf s then 1+scatterWork (leafPrepare s).1+1 else
      (1+readWork (readPrepare s).1)+(1+WordVisit.work p (visitPrepare (readStage s)).1)+
      (1+(if failed (visitStage node (readStage s)) then 1+(1+scatterWork (leafPrepare (restore (visitStage node (readStage s)))).1+1)
        else 1+partitionWork (splitPrepare (visitStage node (readStage s))).1+1+1))) ≤ _
  unfold price
  dsimp only
  by_cases h : simpleLeaf s
  · simp only [if_pos h]; omega
  · simp only [if_neg h]
    by_cases hh : failed (visitStage node (readStage s)) <;> simp [hh] <;> omega

theorem step_solves {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) : (stepPlan p).kernel.Solves (fun x y => y=step node x) (price p) := (stepPlan p).correct.bound (step_price p)

-- Sketch: Both child pushes and all terminal visits use one unit
-- of the public traversal fuel.
theorem fuel_step (node : WordVisit.NodeInput → WordVisit.NodeOutput) (s : State) : fuel (step node s)=fuel s-1 := by
  unfold step nonleaf afterVisit
  split
  · rfl
  · split <;> rfl

def controller {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) := Countdown.controller fuel flag (step node) (price p)
def run (node : WordVisit.NodeInput → WordVisit.NodeOutput) := Countdown.output fuel flag (step node)
def runWork {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) := Countdown.metered fuel flag (step node) (price p)

theorem run_solves {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) : (controller p).Solves (fun x y => y=run node x) (runWork p) := Countdown.solves_metered fuel flag (step node) (price p) (fun x _ => fuel_step node x)

def finish (s : State) : Output := (input s,labels s,flag s)
def output (node : WordVisit.NodeInput → WordVisit.NodeOutput) (x : Input) := finish (run node (init x))
def plan {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) : Algorithm (output node) :=
  ((⟨initPlan.kernel,initWork,init_solves⟩ : Algorithm init).thenDo (⟨controller p,runWork p,run_solves p⟩ : Algorithm (run node))).map finish
def work {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) (x : Input) := initWork x+runWork p (init x)+1

theorem solves {node : WordVisit.NodeInput → WordVisit.NodeOutput} (p : Algorithm node) : (plan p).kernel.Solves (fun x y => y=output node x) (work p) := (plan p).correct

end BlockFlow.Impl.Level.WordController

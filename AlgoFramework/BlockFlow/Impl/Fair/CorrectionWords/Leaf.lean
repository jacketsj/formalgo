import Engine.MeteredBranch
import BlockFlow.Impl.Fair.CorrectionWords.Loop
import Engine.Library.RationalForestRouteWord

/-! # Attach the retained postorder at the contraction boundary

Only a zero stop flag permits the forest call. The original graph
endpoints supply its graph directly. The correction column is
consumed in a final guarded addition to the accumulated prefix.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords.Leaf
open Engine Engine.Library Engine.RationalWords MachineKit.Control WeightLoop

abbrev Order := RationalForestRoute.Postorder
abbrev Input := Loop.State × Order
abbrev Output := Nat × Column
abbrev Held := Nat × Nat × Column
abbrev Prepared := RationalForestRoute.Input × Held

def ready (x : Input) : Prepared :=
  let a := x.1.1
  let r := a.1.1.1
  let c := a.2.2.1.2.2.1
  ((((r.1.length,r.2.length,r.2),x.2),c,a.1.2),c,r.2.length,a.2.2.2.2)

def align (y : RationalForestRoute.Output × Held) : ZipFold.Input :=
  ((y.2.1,y.2.2.1,1,y.1.2.2),y.1.2.1,y.2.2.2)

def sumRequest (x : Input) :=
  align (RationalForestRoute.output (ready x).1,(ready x).2)
def complete (x : Input) : Output := (ZipFold.output (sumRequest x)).2
def failed (x : Input) : Output := (0,x.1.1.2.2.2.2)
def useTree (x : Input) := x.1.2.2 = 0
instance : DecidablePred useTree := fun _ => Nat.decEq _ _

def output (x : Input) := if useTree x then complete x else failed x

def route : Algorithm RationalForestRoute.output :=
  ⟨RationalForestRoute.plan.kernel,RationalForestRoute.work,RationalForestRoute.solves⟩
def execute : Algorithm complete :=
  ((((route.first Held).prepare ready).map align).thenDo Broadcast.zip).map Prod.snd
def plan : Algorithm output := Algorithm.branchMetered useTree execute (.act failed)

def price (x : Input) :=
  1+RationalForestRoute.work (ready x).1+1+ZipFold.work (sumRequest x)+1
def work (x : Input) := 1 + if useTree x then price x else 1

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

instance : Growth price := by
  unfold price RationalForestRoute.work ZipFold.work ScatterFold.work ZipFold.size
    sumRequest align ready Guard.work Guard.cap
  dsimp only
  infer_instance

instance : Growth work := by
  have hg : Growth (fun x => 1 + max (price x) 1) := by infer_instance
  exact Growth.of_le (g := fun x => 1 + max (price x) 1)
    (Algorithm.branchMetered_le useTree execute (.act failed))

attribute [charge_atom] work

noncomputable def executeTree : InvariantProgram execute.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer (Kernel.act ready))
    (.retain RationalForestRoute.code RationalForestRoute.tree Held))
      (.infer (Kernel.act align))) (.cached ZipFold.code ZipFold.tree)) (.infer _)

noncomputable def tree : InvariantProgram plan.kernel :=
  .branch useTree executeTree (.infer (Kernel.act failed))

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.CorrectionWords.Leaf

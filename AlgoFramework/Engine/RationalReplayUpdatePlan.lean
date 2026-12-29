import Engine.RationalReplayDelta
import Engine.RationalReplayPack
import Engine.RationalZipFold
import Engine.RationalFloorFoldWord
import Engine.RationalRowBatchBuild

/-! # Physical stages of one rounded matching update

The execution order is significant. First compute all deltas from
the immutable old coordinates. Reuse the old coordinate storage
for the base product with the retained degrees. Pack the deltas,
perform endpoint additions/subtractions, divide by the retained
degrees, and floor the complete new coordinate array. Each stage
passes retained arrays into the next region without copying them.
-/

namespace Engine.RationalWords.ReplayUpdate

abbrev Input := Nat × Nat × Nat × Nat × List Words × List Words × List ReplayDelta.Edge
abbrev DeltaSaved := Nat × Nat × List Words
abbrev DeltaOut := ReplayDelta.Input × DeltaSaved
abbrev BaseSaved := Nat × Nat × List ReplayDelta.Edge × List IndexFold.Acc
abbrev BaseOut := ZipFold.Input × BaseSaved
abbrev PackSaved := Nat × Nat × Nat × Nat × List Words × ScatterFold.Acc
abbrev PackOut := (EndpointFold.Records × Nat) × PackSaved
abbrev EndpointSaved := Nat × Nat × List Words
abbrev EndpointOut := EndpointFold.Input × EndpointSaved
abbrev DivOut := ZipFold.Input × Nat
abbrev Output := Nat × List Words

def cap (x : Input) : Nat := x.1
def grid (x : Input) : Nat := x.2.1
def vertices (x : Input) : Nat := x.2.2.1
def edges (x : Input) : Nat := x.2.2.2.1
def degree (x : Input) : List Words := x.2.2.2.2.1
def old (x : Input) : List Words := x.2.2.2.2.2.1
def matching (x : Input) : List ReplayDelta.Edge := x.2.2.2.2.2.2

def deltaPrepare (x : Input) : RowBatch.Env (List Words) ReplayDelta.Edge × DeltaSaved :=
  ((cap x,old x,edges x,matching x),grid x,vertices x,degree x)

def deltaStage (x : Input) : DeltaOut :=
  let z := deltaPrepare x
  (RowBatch.build ReplayDelta.size ReplayDelta.term ReplayDelta.view ReplayDelta.post z.1,z.2)

def basePrepare (z : DeltaOut) : ZipFold.Input × BaseSaved :=
  let x := z.1.1
  (((x.1,z.2.2.1,3,z.2.2.2),1,x.2.1),z.2.1,x.2.2.1,x.2.2.2,z.1.2)

def baseStage (z : DeltaOut) : BaseOut :=
  let x := basePrepare z
  (ZipFold.output x.1,x.2)

def packPrepare (z : BaseOut) : ReplayPack.Input × PackSaved :=
  let x := z.1
  ((z.2.2.1,z.2.2.2.1,z.2.2.2.2),x.1.1,z.2.1,x.1.2.1,z.2.2.1,x.1.2.2.2,x.2)

def packStage (z : BaseOut) : PackOut :=
  let x := packPrepare z
  (ReplayPack.output x.1,x.2)

def endpointPrepare (z : PackOut) : EndpointFold.Input × EndpointSaved :=
  let x := z.2
  (((x.1,x.2.2.2.1,z.1.1),min z.1.2 x.2.2.2.2.2.1,x.2.2.2.2.2.2),
    x.2.1,x.2.2.1,x.2.2.2.2.1)

def endpointStage (z : PackOut) : EndpointOut :=
  let x := endpointPrepare z
  (EndpointFold.output x.1,x.2)

def divPrepare (z : EndpointOut) : ZipFold.Input × Nat :=
  (((z.1.1.1,z.2.2.1,4,z.2.2.2),z.1.2),z.2.1)

def divStage (z : EndpointOut) : DivOut :=
  let x := divPrepare z
  (ZipFold.output x.1,x.2)

def floorPrepare (z : DivOut) : FloorFold.Input :=
  ((z.1.1.1,z.2,z.1.1.2.1),z.1.2)

def floorStage (z : DivOut) : Output := (FloorFold.output (floorPrepare z)).2

def output (x : Input) : Output :=
  floorStage (divStage (endpointStage (packStage (baseStage (deltaStage x)))))

def deltaCore := RowBatch.buildPlan ReplayDelta.size ReplayDelta.term ReplayDelta.view ReplayDelta.post

def zipCore : Algorithm ZipFold.output := ⟨ZipFold.controller,ZipFold.work,ZipFold.solves⟩

def endpointCore : Algorithm EndpointFold.output :=
  ⟨EndpointFold.controller,EndpointFold.work,EndpointFold.solves⟩

def deltaPlan : Algorithm deltaStage := (deltaCore.first DeltaSaved).prepare deltaPrepare

def basePlan : Algorithm baseStage := (zipCore.first BaseSaved).prepare basePrepare

def packPlan : Algorithm packStage := (ReplayPack.plan.first PackSaved).prepare packPrepare

def endpointPlan : Algorithm endpointStage := (endpointCore.first EndpointSaved).prepare endpointPrepare

def divPlan : Algorithm divStage := (zipCore.first Nat).prepare divPrepare

def floorCore : Algorithm FloorFold.output := ⟨FloorFold.controller,FloorFold.work,FloorFold.solves⟩

def floorPlan : Algorithm floorStage := (floorCore.prepare floorPrepare).map Prod.snd

def plan : Algorithm output :=
  ((((deltaPlan.thenDo basePlan).thenDo packPlan).thenDo endpointPlan).thenDo divPlan).thenDo floorPlan

-- Sketch: The functional stage composition is exactly the
-- sequential kernel. Its cost adds the actual stage costs.
theorem solves : plan.kernel.Solves (fun x y => y = output x) plan.cost := plan.correct

end Engine.RationalWords.ReplayUpdate

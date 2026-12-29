import Engine.RationalScatterFoldBounds
import BlockFlow.Impl.Fair.DynamicWord
import Engine.RationalBroadcast
import Engine.ClonePlan

/-! # Retained columns for geometric correction

Each step starts with the original sparse tables, the residual
demand and an accumulated correction. The directed call takes
ownership of a copy of the tables and the demand. It reads a new
column of scaled capacities for both sides of the symmetric box.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

abbrev Shared := ProgressWords.Raw × Column
abbrev Header := Words × Nat × DynamicRoute.Config
abbrev Aux := Header × Words × Column
abbrev Input := Shared × Column × Aux
abbrev Carry := Shared × Aux
abbrev Scaled := Broadcast.Output × Carry
abbrev Source := Shared × Column
abbrev Ready := DynamicRoute.Input × Input
abbrev Routed := Solve.Output × Input

def scaleRequest (x : Input) : Broadcast.Input :=
  (x.2.2.1.2.2.1,3,x.2.2.2.1,x.2.1)

def stage (x : Input) : Broadcast.Input × Carry := (scaleRequest x,x.1,x.2.2)
def scaled (x : Input) : Scaled := (Broadcast.output (scaleRequest x),x.1,x.2.2)

def scalePlan : Algorithm scaled := (Broadcast.plan.first Carry).prepare stage

def splitData (x : Scaled) : Shared × (Column × Column × Aux) :=
  (x.2.1,x.1.2,x.1.1,x.2.2)

def restore (z : (Shared × Shared) × Column × Column × Aux) : Source × Input :=
  ((z.1.1,z.2.1),z.1.2,z.2.2)

def count (x : Source) := x.2.length

def symmetric (x : Source) (i : Nat) : OrientedBox.Edge :=
  let e := x.1.1.1.2[i]?.getD (0,0)
  let y := x.2[i]?.getD zero
  (e.1,e.2,y,y)

def assemble (z : (Source × RoutingWords.Edges) × Input) : Ready :=
  let s := z.1.1
  let a := z.2.2.2.1
  ((s.1.1,a.1,a.2.1,z.1.2,a.2.2,s.1.2,s.2),z.2)

def ready (x : Input) : Ready :=
  let s : Source := (x.1,(scaled x).1.2)
  assemble ((s,(List.range (count s)).map (symmetric s)),x)

abbrev Single := Column × Column × Aux
def fill := Algorithm.fillRows count symmetric
def clone := ClonePlan.plan Shared

def prepare : Algorithm ready :=
  ((((scalePlan.map splitData).thenDo (clone.first Single)).map restore).thenDo
    (fill.first Input)).map assemble

def pricePrep (x : Input) :=
  let m := x.2.1.length
  1+Broadcast.work (scaleRequest x)+1+ClonePlan.work x.1+1+(m+1+(2*m+3))+1

theorem prepares : prepare.kernel.Solves (fun x y => y = ready x) pricePrep := by
  apply prepare.correct.bound
  intro x
  have hl : (scaled x).1.2.length = x.2.1.length := by
    simp only [scaled,Broadcast.output,Broadcast.finish,ZipFold.output,
      ScatterFold.output_length,Broadcast.start,Broadcast.arrange,List.length_replicate,
      Broadcast.size,scaleRequest]
  change 1+Broadcast.work (scaleRequest x)+1+ClonePlan.work x.1+1+
    ((scaled x).1.2.length+1+(2*(scaled x).1.2.length+3))+1 ≤ _
  rw [hl]
  exact le_rfl

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

instance prepGrowth : Growth pricePrep := by
  unfold pricePrep Broadcast.work Broadcast.start Broadcast.arrange Broadcast.size
    scaleRequest ZipFold.work ZipFold.size ScatterFold.work Guard.work Guard.cap
  simp only [ClonePlan.work_prod,ClonePlan.work_nat,ClonePlan.work_list]
  infer_instance

end BlockFlow.Impl.Fair.CorrectionWords

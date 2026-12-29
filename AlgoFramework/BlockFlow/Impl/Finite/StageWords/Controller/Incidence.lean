import BlockFlow.Impl.Finite.StageWords.Controller.StaticCorrect
import Engine.Library.FamilyTransposeFinite

/-! Reduced original-edge incidence with self-loop coalescing.
The two endpoint occurrences are expanded in original edge
order and transposed by the sparse deduplicating family
primitive. Self-loops give only one original edge membership. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Incidence
open Engine Engine.Library MachineKit.Control

abbrev Input := ArcRowsWords.Input
abbrev CSR := List ℕ × List ℕ

def endRows (x : Input) := (List.range x.2.1).map (fun e => 2*(e+1))
def payload (x : Input) := (List.range (2*x.2.1)).map (fun i =>
  let e := Coordinates.read x.2.2 (i/2)
  if i%2=0 then e.1 else e.2)
def transposeInput (x : Input) : FamilyTranspose.Input := (x.1,x.2.1,endRows x,payload x)
def output (x : Input) : CSR := (FamilyTranspose.output (transposeInput x)).2

def endPlan : Algorithm (fun x : Input => (x,endRows x)) :=
  Algorithm.fillRows (fun x : Input => x.2.1) (fun _ e => 2*(e+1))
def payloadPlan : Algorithm (fun z : Input × List ℕ => (z,payload z.1)) :=
  Algorithm.fillRows (fun z : Input × List ℕ => 2*z.1.2.1) (fun z i =>
    let e := Coordinates.read z.1.2.2 (i/2)
    if i%2=0 then e.1 else e.2)
def preparePlan : Algorithm transposeInput :=
  (endPlan.thenDo payloadPlan).map (fun z => (z.1.1.1,z.1.1.2.1,z.1.2,z.2))
def plan : Algorithm output :=
  (preparePlan.thenDo FamilyTranspose.plan).map Prod.snd

-- Sketch: Two linear fills and one complete deduplicating
-- inverse-membership construction.
theorem plan_cost (x : Input) :
    plan.cost x ≤ 9*x.2.1+10+FamilyTranspose.work (transposeInput x) := by
  change (x.2.1+1+(2*x.2.1+3))+(2*x.2.1+1+(2*(2*x.2.1)+3))+1+
    FamilyTranspose.plan.cost (transposeInput x)+1≤_
  have h : FamilyTranspose.plan.cost (transposeInput x) ≤ FamilyTranspose.work (transposeInput x) := by
    let y := transposeInput x
    have hh := FamilyTranspose.plan_cost y
    unfold FlatRuns.work Compression.work Radix.work Radix.bits FlatRuns.len at hh
    change FamilyTranspose.plan.cost y ≤ ((FamilyTranspose.keyBound y).log2+1)*
      (5*((FamilyTranspose.expanded y).2.map (FamilyTranspose.swap y)).length+18)+
      3*((FamilyTranspose.expanded y).2.map (FamilyTranspose.swap y)).length+11+
      (4*((FamilyTranspose.expanded y).2.map (FamilyTranspose.swap y)).length+8)+
      5*((FamilyTranspose.expanded y).2.map (FamilyTranspose.swap y)).length+12+
      16*FamilyTranspose.volume y+14*FamilyTranspose.cutCount y+2*FamilyTranspose.vertexCount y+46 at hh
    simpa only [List.length_map,FamilyTranspose.expanded_length,FamilyTranspose.work] using hh
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Incidence

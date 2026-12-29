import BlockFlow.Impl.Finite.StageWords.Controller.BuilderRows
import BlockFlow.Impl.Finite.StageWords.Controller.Incidence
import Engine.ClonePlan

/-! Complete independent sparse builder input. The reduced
graph incidence is constructed by the deduplicating sparse
transpose. Singleton member rows and the block-to-coordinate
table are filled directly in original coordinate order.
All scalar fields are the actual GCD-normalized rational
words emitted by the row callbacks. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Frame
open Engine Engine.Library Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.BuildWords

/-- Raw reduced frame, public rational cap, alpha, h and
actual ordered hierarchy family CSR. -/
abbrev Input := Boundary.Input × (ℕ × ℕ × FractionWords) × Incidence.CSR

def dims (x : Input) : BuilderFrame.Dims :=
  (Boundary.n x.1,Boundary.m x.1,Boundary.m x.1,x.2.2.1.length,Boundary.m x.1)
def scalars (x : Input) : BuilderFrame.Scalars :=
  (x.2.1.1,((x.2.1.2.1,0),1),reduce (BuilderRows.frac x.2.1.2.2),
    reduce (BuilderRows.frac x.1.2.2.2.1))
def inc (x : Input) := Incidence.output x.1.1.1.1
def memberEnds (x : Input) := (List.range (Boundary.m x.1)).map (fun i => i+1)
def memberIds (x : Input) := List.range (Boundary.m x.1)
def coordinates (x : Input) := List.range (3*Boundary.m x.1)
def output (x : Input) : BuilderFrame.Input :=
  (dims x,scalars x,(inc x,(memberEnds x,memberIds x),x.2.2,coordinates x),
    BuilderRows.vertices x.1,BuilderRows.edges x.1,BuilderRows.groups x.1)

abbrev RowsFrame := Boundary.Input × List BuilderFrame.Vertex
abbrev EdgeFrame := RowsFrame × List BuilderFrame.Edge

/-- Compute the actual three independent row arrays, retaining
the immutable primitive frame as read-only input. -/
def rowPlan : Algorithm (fun x : Boundary.Input =>
    (x,BuilderRows.vertices x,BuilderRows.edges x,BuilderRows.groups x)) :=
  ((BuilderRows.vertexPlan.thenDo (BuilderRows.edgePlan.first (List BuilderFrame.Vertex))).thenDo
    ((BuilderRows.groupPlan.first (List BuilderFrame.Edge × List BuilderFrame.Vertex)).prepare
      (fun z : (Boundary.Input × List BuilderFrame.Edge) × List BuilderFrame.Vertex =>
        (z.1.1,z.1.2,z.2)))).map (fun z => (z.1.1,z.2.2,z.2.1,z.1.2))

/-- The topology scan receives its own independently owned
endpoint array. The original physical frame remains available
to the numerical caller for the later accepted readout. -/
def incPlan : Algorithm (fun x : Input => (inc x,x)) :=
  (ClonePlan.plan Input).thenDo
    ((Incidence.plan.prepare (fun x : Input => x.1.1.1.1)).first Input)

abbrev RowResult := Boundary.Input × List BuilderFrame.Vertex × List BuilderFrame.Edge × List BuilderFrame.Group
abbrev Rest := Incidence.CSR × (ℕ × ℕ × FractionWords) × Incidence.CSR
abbrev RetainedRows := RowResult × Rest

def rowStage : Algorithm (fun z : Incidence.CSR × Input =>
    ((z.2.1,BuilderRows.vertices z.2.1,BuilderRows.edges z.2.1,BuilderRows.groups z.2.1),
      z.1,z.2.2.1,z.2.2.2)) :=
  (rowPlan.first Rest).prepare (fun z : Incidence.CSR × Input => (z.2.1,z.1,z.2.2.1,z.2.2.2))

def memberEndsStage : Algorithm (fun z : RetainedRows =>
    (z,(List.range (Boundary.m z.1.1)).map (fun i => i+1))) :=
  Algorithm.fillRows (fun z : RetainedRows => Boundary.m z.1.1) (fun _ i => i+1)
abbrev EndsFrame := RetainedRows × List ℕ
def memberIdsStage : Algorithm (fun z : EndsFrame =>
    (z,List.range (Boundary.m z.1.1.1))) :=
  (Algorithm.fillRows (fun z : EndsFrame => Boundary.m z.1.1.1) (fun _ i => i)).congr (fun _ => by simp)
abbrev MemberFrame := EndsFrame × List ℕ
def coordinateStage : Algorithm (fun z : MemberFrame =>
    (z,List.range (3*Boundary.m z.1.1.1.1))) :=
  (Algorithm.fillRows (fun z : MemberFrame => 3*Boundary.m z.1.1.1.1) (fun _ i => i)).congr (fun _ => by simp)
abbrev CoordFrame := MemberFrame × List ℕ

/-- Normalize only the two nonintegral scalar fields while
retaining the already emitted builder arrays. -/
def scalarStage : Algorithm (fun z : CoordFrame =>
    ((reduce (BuilderRows.frac z.1.1.1.2.2.1.2.2),
      reduce (BuilderRows.frac z.1.1.1.1.1.2.2.2.1)),z)) :=
  (BuilderRows.pairReduce.first CoordFrame).prepare (fun z : CoordFrame =>
    ((BuilderRows.frac z.1.1.1.2.2.1.2.2,BuilderRows.frac z.1.1.1.1.1.2.2.2.1),z))

def plan : Algorithm output :=
  (((((incPlan.thenDo rowStage).thenDo memberEndsStage).thenDo memberIdsStage).thenDo
    coordinateStage).thenDo scalarStage).map (fun z =>
      let r := z.2.1.1.1
      let x := r.1.1
      ((Boundary.n x,Boundary.m x,Boundary.m x,r.2.2.2.1.length,Boundary.m x),
        (r.2.2.1.1,((r.2.2.1.2.1,0),1),z.1.1,z.1.2),
        (r.2.1,(z.2.1.1.2,z.2.1.2),r.2.2.2,z.2.2),
        r.1.2.1,r.1.2.2.1,r.1.2.2.2))

end BlockFlow.Impl.Finite.Outer.StageWords.Frame

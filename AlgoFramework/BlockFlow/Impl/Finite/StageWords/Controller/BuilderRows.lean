import BlockFlow.Impl.Finite.StageWords.BoundaryData
import BlockFlow.Impl.BuildWords.BuilderFrame
import Engine.RationalReductionWord
import Engine.Tabulate

/-! Actual scalar lowering for the sparse builder. The old
primal and price words share one grid and the stored stage
controls are already unreduced natural pairs. Only the
requested field fractions are normalized by the verified GCD
program; no residual, matrix, or solver coefficient is formed. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows
open Engine Engine.Library Engine.FixedGrid Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.BuildWords.BuilderFrame

abbrev Input := Boundary.Input
abbrev Raw := RationalWords.Words

def frac (p : FractionWords) : Raw := ((p.1,0),p.2)
def zeroOne : Raw := ((1,0),1)

def primal (x : Input) (i : ℕ) : Raw :=
  ((Coordinates.read x.2.2.1.1 i,0),Boundary.S x)
def price (x : Input) (i : ℕ) : Raw :=
  (Coordinates.read x.2.2.1.2 i,Boundary.S x)
def flowPenalty (x : Input) (i : ℕ) : Raw := frac (Coordinates.read x.2.2.2.2.1 i)
def slackPenalty (x : Input) (i : ℕ) : Raw := frac (Coordinates.read x.2.2.2.2.2 i)

def rawVertex (x : Input) (i : ℕ) : Vertex :=
  ((Coordinates.read x.1.1.2.2.1 i,x.1.1.2.1),price x i)

def rawEdge (x : Input) (i : ℕ) : Edge :=
  let uv := Coordinates.read x.1.1.1.2.2 i
  (uv.1,uv.2,i,primal x i,primal x (Boundary.m x+i),
    (Coordinates.read x.1.1.2.2.2.2.1 i,1),zeroOne,
    flowPenalty x i,slackPenalty x i,price x (Boundary.n x+i))

def rawGroup (x : Input) (i : ℕ) : Group :=
  (i,1,primal x (2*Boundary.m x+i),price x (Boundary.n x+Boundary.m x+i),
    (Coordinates.read x.1.1.2.2.2.2.2 i,1),flowPenalty x i)

def vertex (x : Input) (i : ℕ) : Vertex :=
  let z := rawVertex x i
  (reduce z.1,reduce z.2)
def edge (x : Input) (i : ℕ) : Edge :=
  let z := rawEdge x i
  (z.1,z.2.1,z.2.2.1,reduce z.2.2.2.1,reduce z.2.2.2.2.1,
    reduce z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,reduce z.2.2.2.2.2.2.2.1,
    reduce z.2.2.2.2.2.2.2.2.1,reduce z.2.2.2.2.2.2.2.2.2)
def group (x : Input) (i : ℕ) : Group :=
  let z := rawGroup x i
  (z.1,z.2.1,reduce z.2.2.1,reduce z.2.2.2.1,reduce z.2.2.2.2.1,reduce z.2.2.2.2.2)

/-- Every scalar fraction gets its own actual verified
normalization. Scalar record framing involves no table scans. -/
def pairReduce : Algorithm (fun x : Raw × Raw => (reduce x.1,reduce x.2)) :=
  (reducePlan.first Raw).thenDo (reducePlan.second Raw)

def groupReduce : Algorithm (fun z : Group =>
    (z.1,z.2.1,reduce z.2.2.1,reduce z.2.2.2.1,reduce z.2.2.2.2.1,reduce z.2.2.2.2.2)) :=
  let a := (pairReduce.first (ℕ × ℕ × Raw × Raw)).prepare
    (fun z : Group => ((z.2.2.1,z.2.2.2.1),z.1,z.2.1,z.2.2.2.2.1,z.2.2.2.2.2))
  (a.thenDo ((pairReduce.first (ℕ × ℕ × Raw × Raw)).prepare
    (fun z : (Raw × Raw) × (ℕ × ℕ × Raw × Raw) =>
      ((z.2.2.2.1,z.2.2.2.2),z.2.1,z.2.2.1,z.1.1,z.1.2)))).map
        (fun z => (z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,z.1.1,z.1.2))

abbrev EdgeTail := ℕ × ℕ × ℕ × Raw × Raw × Raw × Raw
abbrev EdgeMid := ℕ × ℕ × ℕ × Raw × Raw × Raw × Raw
def edgeReduce : Algorithm (fun z : Edge =>
    (z.1,z.2.1,z.2.2.1,reduce z.2.2.2.1,reduce z.2.2.2.2.1,
    reduce z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,reduce z.2.2.2.2.2.2.2.1,
    reduce z.2.2.2.2.2.2.2.2.1,reduce z.2.2.2.2.2.2.2.2.2)) :=
  -- First normalize the flow/slack pair and retain the remaining five scalar fields.
  let f := (pairReduce.first (ℕ × ℕ × ℕ × Raw × Raw × Raw × Raw × Raw)).prepare
    (fun z : Edge => ((z.2.2.2.1,z.2.2.2.2.1),z.1,z.2.1,z.2.2.1,
      z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.1,
      z.2.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2.2))
  -- Normalize capacity and flow penalty.
  let g := (pairReduce.first (ℕ × ℕ × ℕ × Raw × Raw × Raw × Raw × Raw)).prepare
    (fun z : (Raw × Raw) × (ℕ × ℕ × ℕ × Raw × Raw × Raw × Raw × Raw) =>
      ((z.2.2.2.2.1,z.2.2.2.2.2.2.1),z.2.1,z.2.2.1,z.2.2.2.1,
        z.1.1,z.1.2,z.2.2.2.2.2.1,z.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2))
  -- Normalize slack penalty and capacity price.
  let h := (pairReduce.first (ℕ × ℕ × ℕ × Raw × Raw × Raw × Raw × Raw)).prepare
    (fun z : (Raw × Raw) × (ℕ × ℕ × ℕ × Raw × Raw × Raw × Raw × Raw) =>
      ((z.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2),z.2.1,z.2.2.1,z.2.2.2.1,
        z.2.2.2.2.1,z.2.2.2.2.2.1,z.1.1,z.2.2.2.2.2.2.1,z.1.2))
  ((f.thenDo g).thenDo h).map
    (fun z => (z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,
      z.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2,z.1.1,z.1.2))

def vertexCall : Algorithm (fun z : Input × ℕ => vertex z.1 z.2) :=
  pairReduce.prepare (fun z : Input × ℕ => rawVertex z.1 z.2)
def edgeCall : Algorithm (fun z : Input × ℕ => edge z.1 z.2) :=
  edgeReduce.prepare (fun z : Input × ℕ => rawEdge z.1 z.2)
def groupCall : Algorithm (fun z : Input × ℕ => group z.1 z.2) :=
  groupReduce.prepare (fun z : Input × ℕ => rawGroup z.1 z.2)

def vertices (x : Input) := (List.range (Boundary.n x)).map (vertex x)
def edges (x : Input) := (List.range (Boundary.m x)).map (edge x)
def groups (x : Input) := (List.range (Boundary.m x)).map (group x)

def vertexPlan : Algorithm (fun x : Input => (x,vertices x)) :=
  Algorithm.appendEntries Boundary.n vertex vertexCall
def edgePlan : Algorithm (fun x : Input => (x,edges x)) :=
  Algorithm.appendEntries Boundary.m edge edgeCall
def groupPlan : Algorithm (fun x : Input => (x,groups x)) :=
  Algorithm.appendEntries Boundary.m group groupCall

end BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows

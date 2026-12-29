import BlockFlow.Impl.Fair.WeightSolvePlan
import Engine.RationalHalfSumWord
import Engine.RationalSparseMaxQuotientWord

/-!
# Assemble the physical inputs of a directed routing call

Carry the two incidence orientations separately. The first edge
column gives progress-row capacities and the second gives the
ordinary capacities. Both share the same ordered edge identifiers.
-/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.RationalWords WeightLoop

abbrev Edges := List OrientedBox.Edge
abbrev Seg := PotentialWords.Transpose
abbrev Graph := Nat × Nat × Nat × List (Nat × Nat) × List Nat
abbrev Frame := Nat × Edges × Graph × Seg
abbrev Tables := Column × Seg × Seg
abbrev Raw := Frame × Tables × Column
abbrev Input := Words × Raw

def cap (x : Frame) := x.2.2.1.1
def count (x : Frame) := x.2.1.length

def fwd (x : Edges) (i : Nat) : Words := (Coordinates.read x i).2.2.1
def back (x : Edges) (i : Nat) : Words := (Coordinates.read x i).2.2.2

def widths (x : Frame) : HalfSum.Input :=
  (cap x,count x,(List.range (count x)).map (fwd x.2.1),
    (List.range (count x)).map (back x.2.1))

def extract : Algorithm (fun x : Frame => (widths x,x)) :=
  ((Algorithm.fillRows count (fun x => fwd x.2.1)).thenDo
    (Algorithm.fillRows (fun z : Frame × Column => count z.1)
      (fun z => back z.1.2.1))).map (fun z =>
        ((cap z.1.1,count z.1.1,z.1.2,z.2),z.1.1))

def readPair (x : Column × Column) (i : Nat) :=
  if i < x.1.length then Coordinates.read x.1 i
  else Coordinates.read x.2 (i - x.1.length)

def joined (x : Column × Column) : Column :=
  (List.range (x.1.length+x.2.length)).map (readPair x)

def joinPlan : Algorithm joined :=
  (Algorithm.fillRows (fun x : Column × Column => x.1.length+x.2.length) readPair).map Prod.snd

def sums (C : Nat) (b : Column) (s : Seg) : SegmentSums.Env :=
  (C,(b,s.1),s.2)

abbrev Saved := Frame × Words
abbrev Request := SparseMaxQuotient.Input × Saved

def request (p : Saved) (t : Tables) (v : Column) : Request :=
  (( (sums (cap p.1) t.1 t.2.1,sums (cap p.1) v t.2.2), ((1,0),3)),p)

def assemble (x : SparseMaxQuotient.Output × Saved) : Solve.Input :=
  let f := x.2.1
  let g := f.2.2.1
  let a := x.1.2.1
  (f.1,(( (f.2.1,g.1,g.2.1,g.2.2.1,g.2.2.2.1,a.2.1.1,g.2.2.2.2),f.2.2.2),
    (( (a.2.1.2,a.2.2),x.2.2),x.1.1.2)))

def scales (x : Request) := assemble (SparseMaxQuotient.output x.1,x.2)
def scalePlan : Algorithm scales :=
  (SparseMaxQuotient.plan.first Saved).map assemble

def rate (x : Input) : Guard.Input := (cap x.2.1,4,x.1,((36,0),1))
def ratePlan : Algorithm (fun x : Input => ((Guard.run (rate x)).2.1,x.2)) :=
  ((Guard.plan.first Raw).prepare (fun x : Input => (rate x,x.2))).map
    (fun z => (z.1.2.1,z.2))

abbrev Context := Words × Tables × Column

def setup (x : Input) : HalfSum.Input × Frame × Context :=
  (widths x.2.1,x.2.1,(Guard.run (rate x)).2.1,x.2.2)

def setupPlan : Algorithm setup :=
  ((ratePlan.thenDo ((extract.first Context).prepare
    (fun z : Words × Raw => (z.2.1,z.1,z.2.2)))).map (fun z => (z.1.1,z.1.2,z.2)))

def paired (x : HalfSum.Input × Frame × Context) : (Column × Column) × Saved × Tables :=
  (((HalfSum.output x.1).2,x.2.2.2.2),(x.2.1,x.2.2.1),x.2.2.2.1)

def pairPlan : Algorithm paired :=
  (HalfSum.plan.first (Frame × Context)).map (fun z =>
    ((z.1.2,z.2.2.2.2),(z.2.1,z.2.2.1),z.2.2.2.1))

def prepare (x : Input) : Request :=
  let z := paired (setup x)
  request z.2.1 z.2.2 (joined z.1)

def prepPlan : Algorithm prepare :=
  ((setupPlan.thenDo pairPlan).thenDo (joinPlan.first (Saved × Tables))).map
    (fun z => request z.2.1 z.2.2 z.1)

def initialState (x : Input) := scales (prepare x)
def prefixPlan : Algorithm initialState := prepPlan.thenDo scalePlan

end BlockFlow.Impl.Fair.RoutingWords

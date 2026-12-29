import Engine.Library.ArcRowsWords.Plan
import Engine.Library.BoundedStack

/-! Constant-size depth-first traversal on physical word arrays.
The immutable oriented incidence CSR supplies each row. A cursor
counts consumed incidences in that row. Both the active stack and
completed-order array use fixed allocations, and every record
stores an original vertex or oriented edge ID. -/

namespace Engine.Library.ForestWords
open Engine

/-- Original endpoint records, enabled-edge words (one means
enabled), and actual oriented incidence CSR. -/
abbrev GraphInput := ArcRowsWords.Input × List ℕ
abbrev Input := GraphInput × (List ℕ × List ℕ)

/-- Next root index, per-vertex row cursors, visit marks,
parent direction codes (zero for no parent, code+1 otherwise),
active stack and completed-order buffer. -/
abbrev State := ℕ × List ℕ × List ℕ × List ℕ × BoundedStack.State × BoundedStack.State

def vertices (x : Input) := x.1.1.1
def edges (x : Input) := x.1.1.2.1
def rows (x : Input) := x.2
def head (x : Input) (a : ℕ) :=
  let e := NaturalIncidence.Endpoint.edge x.1.1 (ArcRowsWords.edgeId a)
  if a%2=0 then e.2 else e.1
def enabled (x : Input) (a : ℕ) := Coordinates.read x.1.2 (ArcRowsWords.edgeId a)

def root (s : State) := s.1
def cursors (s : State) := s.2.1
def visited (s : State) := s.2.2.1
def parents (s : State) := s.2.2.2.1
def stack (s : State) := s.2.2.2.2.1
def done (s : State) := s.2.2.2.2.2

def start (x : Input) : State :=
  (0,List.replicate (vertices x) 0,List.replicate (vertices x) 0,
    List.replicate (vertices x) 0,BoundedStack.empty (vertices x),BoundedStack.empty (vertices x))

def skipRoot (s : State) : State :=
  (root s+1,cursors s,visited s,parents s,stack s,done s)

def pushRoot (s : State) : State :=
  (root s+1,cursors s,(visited s).set (root s) 1,parents s,
    BoundedStack.push (stack s) (root s),done s)

def popRow (s : State) (v : ℕ) : State :=
  (root s,(cursors s).set v (Coordinates.read (cursors s) v+1),visited s,parents s,stack s,done s)

def descend (s : State) (u a : ℕ) : State :=
  (root s,cursors s,(visited s).set u 1,(parents s).set u (ArcRowsWords.flip a+1),
    BoundedStack.push (stack s) u,done s)

def finish (s : State) : State :=
  (root s,cursors s,visited s,parents s,BoundedStack.pop (stack s),
    BoundedStack.push (done s) (BoundedStack.top (stack s)))

/-- Consume at most one original incidence or one root/stack
event. Both the row position and every indexed update refer to
retained physical arrays. -/
def advance (x : Input) (s : State) : State :=
  if (stack s).1=0 then
    if root s < vertices x then
      if Coordinates.read (visited s) (root s)=1 then skipRoot s else pushRoot s
    else s
  else
    let v := BoundedStack.top (stack s)
    let k := Coordinates.read (cursors s) v
    if k < Segments.size (rows x) v then
      let a := Segments.get (rows x) v k
      let t := popRow s v
      let u := head x a
      if enabled x a=1 ∧ Coordinates.read (visited s) u=0 then descend t u a else t
    else finish s

def ticks (x : Input) := 2*vertices x+2*edges x
def run (x : Input) := (advance x)^[ticks x] (start x)

/-- Parent words and actual completed vertices in postorder.
Their arrays already have the declared vertex count. -/
def output (x : Input) : List ℕ × List ℕ := (parents (run x),(done (run x)).2)

end Engine.Library.ForestWords

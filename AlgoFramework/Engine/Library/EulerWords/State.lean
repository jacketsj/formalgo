import Engine.Library.ForestWords.State
import Engine.Library.Euler.State

/-! Physical Euler orientation using the shared immutable oriented
incidence table. A per-vertex cursor advances over each incident
direction once. Root/current indices and marks are primitive
natural words, so every greedy tick accesses only fixed-size
fields and a constant number of indexed cells. -/

namespace Engine.Library.EulerWords
open Engine

abbrev Input := ForestWords.Input
abbrev State := ℕ × ℕ × List ℕ × List ℕ

def root (s : State) := s.1
def current (s : State) := s.2.1
def cursors (s : State) := s.2.2.1
def marks (s : State) := s.2.2.2

def start (x : Input) : State :=
  (0,0,List.replicate (ForestWords.vertices x) 0,List.replicate (ForestWords.edges x) 0)

def pop (s : State) (v : ℕ) : State :=
  (root s,current s,(cursors s).set v (Coordinates.read (cursors s) v+1),marks s)

/-- Marks are one for the original direction and two for its
reverse. Zero is the unused-edge sentinel. -/
def mark (x : Input) (s : State) (a : ℕ) : State :=
  (root s,ForestWords.head x a,cursors s,(marks s).set (ArcRowsWords.edgeId a) (a%2+1))

def nextRoot (s : State) : State := (root s+1,root s+1,cursors s,marks s)

/-- Exact greedy orientation tick on the retained row cursor. -/
def advance (x : Input) (s : State) : State :=
  if current s < ForestWords.vertices x then
    let v := current s
    let k := Coordinates.read (cursors s) v
    if k < Segments.size (ForestWords.rows x) v then
      let a := Segments.get (ForestWords.rows x) v k
      let t := pop s v
      if ForestWords.enabled x a=1 ∧ Coordinates.read (marks s) (ArcRowsWords.edgeId a)=0 then
        mark x t a
      else t
    else nextRoot s
  else s

def ticks (x : Input) := ForestWords.vertices x+2*ForestWords.edges x
def run (x : Input) := (advance x)^[ticks x] (start x)
def output (x : Input) := marks (run x)

end Engine.Library.EulerWords

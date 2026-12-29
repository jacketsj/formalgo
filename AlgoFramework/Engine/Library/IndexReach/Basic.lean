import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Flat-array directed reachability

Build linked outgoing rows by prepending each indexed edge once.
Use one-based pointers with zero for the end of a row. A traversal
frame needs only a pointer to the remaining suffix. Every push
marks a new vertex, and there are at most n pops and m edge visits.
-/

namespace Engine.Library.IndexReach

/-- A read-only indexed view. Machine instantiations supply array
lookups for endpoints and a constant-size test for enabled edges. -/
structure Network where
  n : Nat
  m : Nat
  source : Nat
  tail : Nat → Nat
  dest : Nat → Nat
  use : Nat → Bool

namespace Network

variable (g : Network)

/-- All referenced endpoints and the source belong to the vertex table. -/
structure Valid : Prop where
  source : g.source < g.n
  tail : ∀ i, i < g.m → g.tail i < g.n
  dest : ∀ i, i < g.m → g.dest i < g.n

/-- One first pointer per vertex, one next pointer per edge. -/
abbrev Links := List Nat × List Nat

def vacant : Links := (List.replicate g.n 0, List.replicate g.m 0)

/-- Prepend edge i to its tail's outgoing row. -/
def link (a : Links) (i : Nat) : Links :=
  let u := g.tail i
  (a.1.set u (i + 1), a.2.set i (a.1.getD u 0))

def build : Links := (List.range g.m).foldl g.link g.vacant

/-- Marks, stack buffer and number of live stack entries. -/
abbrev State := List Nat × List Nat × Nat

def ticks : Nat := g.n + g.m

def start (a : Links) : State :=
  ((List.replicate g.n 0).set g.source 1,
    (List.replicate (g.ticks + 1) 0).set 0 (a.1.getD g.source 0), 1)

/-- Pop a finished row, skip an edge, or descend into a new row.
The old row's saved pointer advances before every descent. -/
def advance (a : Links) (z : State) : State :=
  let k := z.2.2 - 1
  let h := z.2.1.getD k 0
  if z.2.2 = 0 then z
  else if h = 0 then (z.1, z.2.1, k)
  else
    let i := h - 1
    let v := g.dest i
    let stack := z.2.1.set k (a.2.getD i 0)
    if g.use i && (z.1.getD v 0 == 0) then
      (z.1.set v 1, stack.set z.2.2 (a.1.getD v 0), z.2.2 + 1)
    else (z.1, stack, z.2.2)

/-- The mark vector for the source's reachable vertices. -/
def explore : List Nat :=
  let a := g.build
  ((g.advance a)^[g.ticks] (g.start a)).1

end Network
end Engine.Library.IndexReach

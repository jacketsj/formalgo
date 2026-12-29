import Engine.FixedGridFloor
import Engine.PlanAllocation
import Engine.RetainedFold
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! # Common-grid signed endpoint accumulation

Every edge carries a signed integer numerator on one shared
positive denominator. The two sequential endpoint writes
subtract it at the tail and add it at the head. Clipping
provides a total bounded-word controller; the exact application
supplies a cap covering all incidence prefix magnitudes.
-/

namespace Engine.NaturalGridInflow

open Engine Engine.FixedGrid MachineKit.Control

abbrev Input := Nat × Nat × Nat × List (Nat × Nat) × List Parts
abbrev Output := Input × List Parts

def cap (x : Input) : Nat := x.1
def n (x : Input) : Nat := x.2.1
def m (x : Input) : Nat := x.2.2.1
def ends (x : Input) : List (Nat × Nat) := x.2.2.2.1
def flow (x : Input) : List Parts := x.2.2.2.2

def clip (C : Nat) (a : Parts) : Parts := (min C a.1,min C a.2)

def step (x : Input) (s : List Parts) (i : Nat) : List Parts :=
  let uv := Coordinates.read (ends x) i
  let q := Coordinates.read (flow x) i
  let a := s.set uv.1 (clip (cap x) (FixedGrid.sub (Coordinates.read s uv.1) q))
  a.set uv.2 (clip (cap x) (FixedGrid.add (Coordinates.read a uv.2) q))

def seed (x : Input) : List Parts := List.replicate (n x) (0,0)
def output (x : Input) : Output := (x,(List.range (m x)).foldl (step x) (seed x))

def plan : Algorithm output :=
  (Algorithm.appendRowsDefault Parts n).thenDo ((Algorithm.rangeFoldKeeping step).prepare
    (fun z : Input × List Parts => (m z.1,z.1,z.2)))

def work (x : Input) : Nat := n x+2*m x+6

-- Sketch: Allocate exactly one endpoint accumulator per
-- local vertex; every edge visit uses two indexed writes.
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  change n x+1+(1+(2*m x+3+1)) ≤ _
  unfold work
  omega

instance : Growth work := by unfold work n m; infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 8000000 in
-- Compile the retained numerator accumulation in one region.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.NaturalGridInflow

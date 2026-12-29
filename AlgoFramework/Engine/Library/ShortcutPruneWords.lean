import Engine.Library.ShortcutStoreWords
import Engine.PlanAllocation
import Engine.RetainedFold
import MachineKit.WordDispatch
import MachineKit.QuoteInvariantProgram

/-! # Common-grid terminal extraction and greedy pruning

The final sparse store is traversed newest-first. Each live
terminal arc is projected to its original source and sink
indices and multiplied by the target denominator. Remaining
source targets are multiplied by the raw denominator at
initialization. Taking the smaller unsigned numerator and
subtracting it from one residual cell implements the exact
greedy pruning pass on their product grid. Dead rows are
skipped. Zero retained amounts remain occurrences. -/

namespace Engine.Library.ShortcutPruneWords

open Engine Engine.Library.ShortcutStoreWords MachineKit.Control

/-- Original vertex count, raw denominator, target denominator,
 target numerators, and the final linked record store. -/
abbrev Input := Nat × Nat × Nat × List Nat × Store
abbrev Acc := List Nat × Nat × List Record
abbrev Output := Input × Acc

def vertices (x : Input) : Nat := x.1
def rawGrid (x : Input) : Nat := x.2.1
def targetGrid (x : Input) : Nat := x.2.2.1
def targets (x : Input) : List Nat := x.2.2.2.1
def store (x : Input) : Store := x.2.2.2.2

def grid (x : Input) : Nat := rawGrid x*targetGrid x
def targetCell (x : Input) (i : Nat) : Nat := rawGrid x*Coordinates.read (targets x) i

def seed (x : Input) : Acc := ((List.range (vertices x)).map (targetCell x),0,List.replicate (used (store x)) default)

def step (x : Input) (z : Acc) (i : Nat) : Acc :=
  let r := slot (store x) (used (store x)-i)
  if r.1 = 1 then
    let u := tail r.2.1 - vertices x
    let v := head r.2.1 - 2*vertices x
    let a := targetGrid x*amount r.2.1
    let b := Coordinates.read z.1 u
    let q := min a b
    (z.1.set u (b-q),z.2.1+1,z.2.2.set z.2.1 (u,v,q))
  else z

def output (x : Input) : Output := (x,(List.range (used (store x))).foldl (step x) (seed x))

def initialPlan : Algorithm (fun x : Input => (x,seed x)) :=
  ((Algorithm.fillRows vertices targetCell).thenDo (Algorithm.appendRowsDefault Record (fun z : Input × List Nat => used (store z.1)))).map
    (fun z => (z.1.1,z.1.2,0,z.2))

def plan : Algorithm output := initialPlan.thenDo ((Algorithm.rangeFoldKeeping step).prepare (fun z : Input × Acc => (used (store z.1),z.1,z.2)))

def work (x : Input) : Nat := 3*vertices x+3*used (store x)+11

-- Sketch: Allocate and fill the residual vector, allocate
-- the maximum output row count, then visit each allocated
-- handle once. The output cursor counts retained live rows.
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  change (vertices x+1+(2*vertices x+3)+(used (store x)+1)+1)+(1+(2*used (store x)+3+1)) ≤ _
  unfold work
  omega

instance : Growth work := by unfold work vertices used store; infer_instance
attribute [charge_atom] work

noncomputable def initTree : InvariantProgram initialPlan.kernel := .infer _
noncomputable def scanTree : InvariantProgram ((Algorithm.rangeFoldKeeping step).prepare (fun z : Input × Acc => (used (store z.1),z.1,z.2))).kernel := .infer _
noncomputable def tree : InvariantProgram plan.kernel := .thenDo initTree scanTree

set_option maxHeartbeats 12000000 in
-- The two fixed allocations and one sparse handle pass are
-- compiled in the same retained frame.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.ShortcutPruneWords

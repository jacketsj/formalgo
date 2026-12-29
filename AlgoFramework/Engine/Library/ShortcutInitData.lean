import Engine.Library.ShortcutStoreWords
import Engine.NaturalRawFlow
import Engine.PlanAllocation
import Engine.RetainedFold
import MachineKit.Growth

/-! # Physical initial matching records

The original signed grid edges are oriented by their canonical
numerator sign; zero weights and loops are skipped. Dedicated
source and sink copies use the collected imbalance magnitudes.
Traversing the three groups in reverse gives the exact order
of the original store's reverse insertion. All slot and
incidence storage is allocated once at the public capacity.
-/

namespace Engine.Library.ShortcutInitWords

open Engine Engine.FixedGrid MachineKit.Control ShortcutStoreWords

abbrev Input := Nat × Nat × Nat × List (Nat × Nat) × List Parts × List Parts
abbrev Output := Input × Store

def n (x : Input) : Nat := x.1
def m (x : Input) : Nat := x.2.1
def pairBudget (x : Input) : Nat := x.2.2.1
def ends (x : Input) : List (Nat × Nat) := x.2.2.2.1
def flow (x : Input) : List Parts := x.2.2.2.2.1
def imbalance (x : Input) : List Parts := x.2.2.2.2.2

def count (x : Input) : Nat := m x+2*n x
def capacity (x : Input) : Nat := count x+2*pairBudget x

def edge (x : Input) (i : Nat) : Record :=
  let uv := Coordinates.read (ends x) i
  let q := Coordinates.read (flow x) i
  if uv.1 = uv.2 then (0,0,0)
  else if q.1 < q.2 then (uv.2,uv.1,q.2-q.1) else (uv.1,uv.2,q.1-q.2)

def source (x : Input) (v : Nat) : Record := (n x+v,v,(Coordinates.read (imbalance x) v).2)
def sink (x : Input) (v : Nat) : Record := (v,2*n x+v,(Coordinates.read (imbalance x) v).1)

def candidate (x : Input) (i : Nat) : Record :=
  if i < m x then edge x i else if i < m x+n x then source x (i-m x) else sink x (i-m x-n x)

def step (x : Input) (s : Store) (j : Nat) : Store :=
  let r := candidate x (count x-1-j)
  if amount r = 0 then s else insert s r

def seed (x : Input) : Store := empty (3*n x) (capacity x)
def output (x : Input) : Output := (x,(List.range (count x)).foldl (step x) (seed x))

def allocatePlan : Algorithm (fun x : Input => (x,seed x)) :=
  ((((Algorithm.appendRowsDefault Slot capacity).thenDo
    (Algorithm.appendRowsNat (fun z : Input × List Slot => 3*n z.1) (fun _ => 0))).thenDo
    (Algorithm.appendRowsNat (fun z : (Input × List Slot) × List Nat => 3*n z.1.1) (fun _ => 0))).thenDo
    (Algorithm.appendRowsNat (fun z : ((Input × List Slot) × List Nat) × List Nat => 3*n z.1.1.1) (fun _ => 0))).map
      (fun z => (z.1.1.1.1,0,z.1.1.1.2,z.1.1.2,z.1.2,z.2))

def plan : Algorithm output :=
  allocatePlan.thenDo ((Algorithm.rangeFoldKeeping step).prepare (fun z : Input × Store => (count z.1,z.1,z.2)))

def work (x : Input) : Nat := capacity x+9*n x+2*count x+10

-- Sketch: Four public-sized allocations initialize the
-- three per-vertex tables and the one persistent slot arena.
-- Every candidate is read and inserted at most once.
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  change ((capacity x+1)+(3*n x+1)+(3*n x+1)+(3*n x+1)+1)+(1+(2*count x+3+1)) ≤ _
  unfold work
  omega

instance : Growth work := by unfold work capacity count n m pairBudget; infer_instance
attribute [charge_atom] work


end Engine.Library.ShortcutInitWords

import BlockFlow.Gen.CutOverlap
import Engine.Segments
import Engine.Coordinates
import Engine.PlanAllocation
import Engine.RetainedFold
import Engine.CallRange
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! # Sparse cut-row validity test

One indexed table stores a last-visited row stamp and an occurrence
count per vertex. Each supplied member visits exactly one cell.
Repeating a vertex within a row leaves its occurrence count unchanged.
A final scan tests the count cap; a separate scan checks nonempty rows.
The work follows the actual sparse storage, including bad draws. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable.Validation

open Engine MachineKit.Control

/-- Vertex count, overlap cap, and packed natural member rows. -/
abbrev Input := Nat × Nat × (List Nat × List Nat)
abbrev Table := List (Nat × Nat)

def vertices (x : Input) := x.1
def rowCount (x : Input) := x.2.2.1.length

/-- Clip a malformed offset to the available payload. -/
def rowSize (x : Input) (i : Nat) :=
  min (Segments.size x.2.2 i) (x.2.2.2.length - Segments.start x.2.2 i)

def member (x : Input) (i j : Nat) :=
  Coordinates.read x.2.2.2 (Segments.start x.2.2 i + j)

def volume (x : Input) := ((List.range (rowCount x)).map (rowSize x)).sum

/-- On the first occurrence in a row, increment that vertex only.
Row stamps start at one, so every initial zero stamp is distinct. -/
def touch (stamp : Nat) (s : Table) (v : Nat) : Table :=
  let old := Coordinates.read s v
  if old.1 = stamp then s else s.set v (stamp,old.2+1)

def cellStep (z : Input × Nat) (s : Table) (j : Nat) : Table :=
  touch (z.2+1) s (member z.1 z.2 j)

def rowStep (x : Input) (s : Table) (i : Nat) : Table :=
  (List.range (rowSize x i)).foldl (cellStep (x,i)) s

def rowPlan : Algorithm (fun z : Input × Table × Nat => rowStep z.1 z.2.1 z.2.2) :=
  ((Algorithm.rangeFoldKeeping cellStep).prepare
    (fun z : Input × Table × Nat => (rowSize z.1 z.2.2,(z.1,z.2.2),z.2.1))).map Prod.snd

theorem rowPlan_cost (z : Input × Table × Nat) :
    rowPlan.cost z = 2 * rowSize z.1 z.2.2 + 6 := by
  change 1+(2*rowSize z.1 z.2.2+3+1)+1 = _
  omega

def countTable (x : Input) :=
  (List.range (rowCount x)).foldl (rowStep x) (List.replicate (vertices x) (0,0))

def countPlan : Algorithm (fun x : Input => (x,countTable x)) :=
  (Algorithm.appendRowsDefault (Nat × Nat) vertices).thenDo
    (Algorithm.rangeCallsBounded rowCount rowStep rowPlan
      (fun x i => 2*rowSize x i+6) (fun z => (rowPlan_cost z).le))

def rowCheck (x : Input) (ok : Bool) (i : Nat) : Bool :=
  ok && decide (0 < rowSize x i)

def countCheck (x : Nat × Table) (ok : Bool) (i : Nat) : Bool :=
  ok && decide ((Coordinates.read x.2 i).2 ≤ x.1)

def allRows (x : Input) :=
  (List.range (rowCount x)).foldl (rowCheck x) true

def allCounts (cap : Nat) (s : Table) (ok : Bool) :=
  (List.range s.length).foldl (countCheck (cap,s)) ok

/-- The structural guards for the actual row representation. -/
def output (x : Input) : Bool := allCounts x.2.1 (countTable x) (allRows x)

def plan : Algorithm output :=
  ((countPlan.thenDo (((Algorithm.rangeFoldKeeping rowCheck).first Table).prepare
    (fun z : Input × Table => ((rowCount z.1,z.1,true),z.2)))).thenDo
    ((Algorithm.rangeFoldKeeping countCheck).prepare
      (fun z : (Input × Bool) × Table => (z.2.length,(z.1.1.2.1,z.2),z.1.2)))).map Prod.snd

theorem touch_length (stamp : Nat) (s : Table) (v : Nat) :
    (touch stamp s v).length = s.length := by
  unfold touch
  dsimp only
  split <;> simp

theorem rowStep_length (x : Input) (s : Table) (i : Nat) :
    (rowStep x s i).length = s.length := by
  unfold rowStep
  have h (js : List Nat) (s : Table) :
      (js.foldl (cellStep (x,i)) s).length = s.length := by
    induction js generalizing s with
    | nil => rfl
    | cons j js ih => rw [List.foldl_cons,ih,cellStep,touch_length]
  exact h _ _

theorem countTable_length (x : Input) : (countTable x).length = vertices x := by
  have h (is : List Nat) (s : Table) :
      (is.foldl (rowStep x) s).length = s.length := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih => rw [List.foldl_cons,ih,rowStep_length]
  simp [countTable,h]

def work (x : Input) := 3*vertices x + 11*rowCount x + 2*volume x + 20

-- Sketch: One allocation, two row passes and one vertex pass.
-- The inner row work is charged to each actually visited member.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change (vertices x+1+(((List.range (rowCount x)).map
    (fun i => 2*rowSize x i+6+3)).sum+3))+
    (1+(2*rowCount x+3+1))+
    (1+(2*(countTable x).length+3+1))+1 ≤ _
  have h (is : List Nat) : ((is.map fun i => 2*rowSize x i+6+3).sum) =
      2*(is.map (rowSize x)).sum+9*is.length := by
    induction is with
    | nil => simp
    | cons i is ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  rw [h,List.length_range,countTable_length]
  unfold work volume
  omega

theorem volume_le (x : Input) : volume x ≤ rowCount x * x.2.2.2.length := by
  have h (is : List Nat) : (is.map (rowSize x)).sum ≤ is.length*x.2.2.2.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have hi : rowSize x i ≤ x.2.2.2.length := (min_le_right (Segments.size x.2.2 i)
        (x.2.2.2.length-Segments.start x.2.2 i)).trans (Nat.sub_le _ _)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  simpa [volume] using h (List.range (rowCount x))

theorem solves : plan.kernel.Solves (fun x b => b=output x) work :=
  plan.correct.bound plan_cost

attribute [charge_atom] work

instance : Growth work := by
  letI : Growth (fun x : Input => 3*vertices x+11*rowCount x+
      2*(rowCount x*x.2.2.2.length)+20) := by unfold vertices rowCount; infer_instance
  exact Growth.of_le (g:=fun x : Input => 3*vertices x+11*rowCount x+
      2*(rowCount x*x.2.2.2.length)+20) (by
    intro x
    unfold work
    gcongr
    exact volume_le x)

set_option maxHeartbeats 4000000 in
-- The compiler checks both nested loops and the indexed pair table.
set_option maxRecDepth 8192 in
build_word compiled from solves

end BlockFlow.Ipm.Nonlinear.Reachable.Validation

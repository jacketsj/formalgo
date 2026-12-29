import Engine.Library.FlatRuns.CSRCorrect
import Engine.Library.Radix.Correct
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! # Stable indexed fibers in compressed sparse row storage

Group primitive positions by their natural key. The composite
key is the destination row times one more than the source count,
plus the original position. One radix sort gives exact ascending
row/position order. The shared CSR backend then counts rows,
constructs offsets, and emits a single payload.
-/

namespace Engine.Library.NaturalIncidence

open Engine Engine.Library MachineKit.Control

abbrev Input := Nat × List Nat

def len (x : Input) : Nat := x.2.length

def radix (x : Input) : Nat := len x+1

def label (x : Input) (i : Nat) : Nat := Coordinates.read x.2 i

def key (x : Input) (i : Nat) : Nat := label x i*radix x+i

def bound (x : Input) : Nat := x.1*radix x+len x

def sortedKeys (x : Input) : List Nat := (Radix.order len bound key x).map (key x)

def csrInput (x : Input) : FlatRuns.CSR.Input := (radix x,x.1,sortedKeys x)

def output (x : Input) : List Nat × List Nat := FlatRuns.CSR.output (csrInput x)

-- Sketch: Read the sorted indices directly from the radix
-- permutation table; no search or key recomputation on whole rows.
def keyPlan : Algorithm (fun z : Input × List Nat => (z.1,z.2.map (key z.1))) :=
  ((Algorithm.fillRows (fun z : Input × List Nat => z.2.length)
      (fun z i => key z.1 (Coordinates.read z.2 i))).map
    (fun z => (z.1.1,z.2))).congr (fun z => by
      congr 1
      change (List.range z.2.length).map (key z.1 ∘ Coordinates.read z.2) = _
      rw [← List.map_map,FlatRuns.read_range])

def inputPlan : Algorithm csrInput :=
  ((Radix.plan len bound key).thenDo keyPlan).map (fun z => (radix z.1,z.1.1,z.2))

def plan : Algorithm output := inputPlan.thenDo FlatRuns.CSR.plan

-- Sketch: The sorted permutation has the same number of
-- positions as the source. The key fill and CSR backend charge
-- one linear pass each, after the public radix traversal.
theorem plan_cost (x : Input) :
    plan.cost x ≤ Radix.work len bound x+10*len x+2*x.1+24 := by
  have hl : (Radix.order len bound key x).length = len x := by
    simpa using (Radix.order_perm len bound key x).length_eq
  have hcsr := FlatRuns.CSR.plan_cost_le (csrInput x)
  change (Radix.plan len bound key).cost x +
    (((Radix.order len bound key x).length+1)+(2*(Radix.order len bound key x).length+3)+1)+1+
    FlatRuns.CSR.plan.cost (csrInput x) ≤ _
  rw [Radix.plan_cost,hl]
  change FlatRuns.CSR.plan.cost (csrInput x) ≤
    7*(sortedKeys x).length+2*x.1+18 at hcsr
  rw [show (sortedKeys x).length = len x by simp [sortedKeys,hl]] at hcsr
  omega

def work (x : Input) : Nat := Radix.work len bound x+10*len x+2*x.1+24

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound plan_cost

set_option synthInstance.maxHeartbeats 200000 in
-- The key bound includes the source count in two fields.
instance : Growth work := by
  unfold work Radix.work Radix.bits bound radix len
  infer_instance

set_option maxHeartbeats 4000000 in
-- Lower the retained radix permutation and the shared CSR passes.
build_word compiled from solves

end Engine.Library.NaturalIncidence

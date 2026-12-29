import BlockFlow.Impl.CMGSelector.ThresholdWords
import Engine.Library.Radix.Write
import Engine.PlanAllocation
import Engine.RetainedFold

/-! # Materialize the selected cut from physical threshold rows

A guarded sum of the near-mass contributions chooses the
near/far or sign branch. Two preallocated local output cursors
then read the classification rows in reverse active order,
which reproduces the selector's cons-built lists exactly.
The rows and active vertex list are retained by the region.
-/

namespace BlockFlow.Impl.CMGSelector.ThresholdAssemble

open Engine Engine.Library Engine.RationalWords MachineKit.Control
open ThresholdWords (Row wordLe)

abbrev Table := Nat × List Nat × List Row × Words
abbrev Input := Nat × Table
abbrev SumState := IndexFold.Input Table
abbrev Env := SumState × Nat
abbrev Cursors := Nat × Radix.Cursor × Radix.Cursor
abbrev Output := Env × Cursors

def size (x : Table) : Nat := x.1

def term (x : Table) (i : Nat) : Nat × Words := (1,(Coordinates.read x.2.2.1 i).2.2.2.2)

def sumInput (x : Input) : SumState := (x,1,zero)
def summed (x : Input) : SumState := (x,IndexFold.output size term (sumInput x))

def sumPlan : Algorithm summed :=
  (⟨IndexFold.keepController size term,IndexFold.work size,IndexFold.keepSolves size term⟩ : Algorithm _).prepare sumInput

def env (z : SumState) : Env := (z,if wordLe z.1.2.2.2.2 z.2.2 then 1 else 0)

def count (z : Env) : Nat := z.1.1.2.1

def read (z : Env) (i : Nat) : Row := Coordinates.read z.1.1.2.2.2.1 (count z-1-i)
def vertex (z : Env) (i : Nat) : Nat := Coordinates.read z.1.1.2.2.1 (count z-1-i)

def left (z : Env) (r : Row) : Prop := if z.2 = 1 then r.2.2.1 = 1 else r.2.2.2.1 = 1
instance (z : Env) (r : Row) : Decidable (left z r) := by unfold left; split <;> infer_instance

def right (z : Env) (r : Row) : Prop := if z.2 = 1 then r.2.1 = 1 else r.2.2.2.1 = 0
instance (z : Env) (r : Row) : Decidable (right z r) := by unfold right; split <;> infer_instance

def append (s : Radix.Cursor) (v : Nat) : Radix.Cursor := (s.1+1,s.2.set s.1 v)

def step (z : Env) (s : Cursors) (i : Nat) : Cursors :=
  let r := read z i
  let v := vertex z i
  let left' := if left z r then append s.2.1 v else s.2.1
  let right' := if right z r then append s.2.2 v else s.2.2
  (min s.1 r.1,left',right')

def seed (z : Env) : Cursors := (z.1.2.1,(0,List.replicate (count z) 0),(0,List.replicate (count z) 0))
def assembled (z : Env) : Output := (z,(List.range (count z)).foldl (step z) (seed z))

def allocatePlan : Algorithm (fun z : Env => (z,seed z)) :=
  ((Algorithm.appendRowsNat count (fun _ => 0)).thenDo
    (Algorithm.appendRowsNat (fun z : Env × List Nat => count z.1) (fun _ => 0))).map
    (fun z => (z.1.1,z.1.1.1.2.1,(0,z.1.2),0,z.2))

def scanPlan : Algorithm assembled :=
  (allocatePlan.thenDo ((Algorithm.rangeFoldKeeping step).prepare (fun z : Env × Cursors => (count z.1,z.1,z.2))))

def output (x : Input) : Output := assembled (env (summed x))
def plan : Algorithm output := (sumPlan.map env).thenDo scanPlan

def work (x : Input) : Nat := x.2.1*(Guard.work (x.1,0,zero,zero)+8)+14

-- Sketch: One rational addition for each active row, one
-- allocation for each cut cursor, and one fixed-cost indexed
-- scan of the already classified active rows.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change (1+IndexFold.work size (sumInput x)+1)+
    (((count (env (summed x))+1)+(count (env (summed x))+1)+1)+
    (1+(2*count (env (summed x))+3+1))) ≤ _
  change (1+(x.2.1*(Guard.work (x.1,0,zero,zero)+4)+3)+1)+
    (((x.2.1+1)+(x.2.1+1)+1)+(1+(2*x.2.1+3+1))) ≤ _
  unfold work
  ring_nf
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct.bound plan_cost

instance : Growth work := by
  unfold work Guard.work Guard.cap
  dsimp only
  infer_instance

noncomputable def sumTree : InvariantProgram sumPlan.kernel :=
  .thenDo (.infer _) (IndexFold.keepTree size term)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo sumTree (.infer _)) (.infer _)

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 2000000 in
-- The cut cursors are updated in place during the reverse scan.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGSelector.ThresholdAssemble

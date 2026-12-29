import Engine.Library.HeapMerge
import Engine.RetainedFold
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! # Preallocated physical leftist merge

The arena contains append-only nodes addressed from one, and
one reusable frame stack has public logarithmic capacity. A
merge follows the same right spine and reconstructs the same
leftist nodes as the mathematical recursion, but writes into
preallocated indexed rows. Both traversals are bounded by the
supplied depth, so no decoded pointer cycle can block the machine.
-/

namespace Engine.Library.HeapWords

open Engine Engine.Heap MachineKit.Control

abbrev Item := Nat × Nat
abbrev Node := Engine.Heap.Node Item
abbrev Frame := Engine.Heap.Frame Item
abbrev Arena := Nat × List Node
abbrev Input := Nat × Nat × Nat × Arena × List Frame
abbrev Down := Input × Nat
abbrev Up := Nat × Arena × List Frame × Nat
abbrev Output := Nat × Arena × List Frame

def depth (x : Input) : Nat := x.1
def left (x : Input) : Nat := x.2.1
def right (x : Input) : Nat := x.2.2.1
def arena (x : Input) : Arena := x.2.2.2.1
def frames (x : Input) : List Frame := x.2.2.2.2

/-- Ignore an address beyond the occupied prefix. -/
def read (a : Arena) (h : Nat) : Node :=
  if h = 0 then ((0,(0,0)),0,0) else if h ≤ a.1 then Coordinates.read a.2 (h-1) else ((0,(0,0)),0,0)

def allocate (a : Arena) (r : Node) : Nat × Arena :=
  if a.1 < a.2.length then (a.1+1,a.1+1,a.2.set a.1 r) else (0,a)

def choose (a b : Node) : Prop := a.1.2.2 ≤ b.1.2.2
instance (a b : Node) : Decidable (choose a b) := inferInstanceAs (Decidable (_ ≤ _))

def stop (x : Input) : Prop := left x = 0 ∨ right x = 0
instance (x : Input) : Decidable (stop x) := inferInstanceAs (Decidable (_ ∨ _))

/-- A bounded descent step records one immutable left child,
then advances precisely the selected right spine. -/
def downStep (z : Down) (_ : Nat) : Down :=
  let x := z.1
  if left x = 0 then z else if right x = 0 then z else
  if z.2 < (frames x).length then
    let a := read (arena x) (left x)
    let b := read (arena x) (right x)
    if choose a b then
      ((depth x,a.2.2,right x,arena x,(frames x).set z.2 (a.1.2,a.2.1)),z.2+1)
    else
      ((depth x,left x,b.2.2,arena x,(frames x).set z.2 (b.1.2,b.2.1)),z.2+1)
  else z

def descended (x : Input) : Down := (List.range (depth x)).foldl downStep (x,0)
def downPlan : Algorithm descended :=
  ((Algorithm.rangeFold downStep).prepare (fun x : Input => (depth x,x,0)))

def base (z : Down) : Up :=
  (if left z.1 = 0 then right z.1 else left z.1,arena z.1,frames z.1,z.2)

/-- The next saved frame creates a single balanced node with
its original leftist child order. The arena cursor is the only
allocation state and the frame slots are reused between calls. -/
def upStep (z : Up) (_ : Nat) : Up :=
  if z.2.2.2 = 0 then z else
  let a := z.2.1
  let f := Coordinates.read z.2.2.1 (z.2.2.2-1)
  let rl := (read a f.2).1.1
  let rr := (read a z.1).1.1
  let v := if rr ≤ rl then allocate a ((rr+1,f.1),f.2,z.1)
    else allocate a ((rl+1,f.1),z.1,f.2)
  (v.1,v.2,z.2.2.1,z.2.2.2-1)

def unwound (z : Down) : Up := (List.range (depth z.1)).foldl upStep (base z)
def upPlan : Algorithm unwound := ((Algorithm.rangeFold upStep).prepare (fun z : Down => (depth z.1,base z)))

def output (x : Input) : Output :=
  let z := unwound (descended x)
  (z.1,z.2.1,z.2.2.1)

def plan : Algorithm output := (downPlan.thenDo upPlan).map (fun z => (z.1,z.2.1,z.2.2.1))

def work (x : Input) : Nat := 4*depth x+11

-- Sketch: Each of the two fixed indexed passes costs at
-- most two control/step events per depth slot. No array is
-- scanned or allocated during a merge call.
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  have hstep (z : Down) (i : Nat) : depth (downStep z i).1 = depth z.1 := by
    unfold downStep
    dsimp only
    split_ifs <;> rfl
  have hd (i : Nat) : depth ((List.range i).foldl downStep (x,0)).1 = depth x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [hstep,ih]
  change (1+(2*depth x+3+1))+(1+(2*depth (descended x).1+3+1))+1 ≤ _
  rw [show depth (descended x).1 = depth x from hd _]
  unfold work
  omega

instance : Growth work := by unfold work depth; infer_instance
attribute [charge_atom] work

noncomputable def downTree : InvariantProgram downPlan.kernel := .infer _
noncomputable def upTree : InvariantProgram upPlan.kernel := .infer _
noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo downTree upTree) (.infer _)

set_option maxHeartbeats 10000000 in
-- Compile the bounded pointer walks using the retained node arena.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.HeapWords

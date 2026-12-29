import Engine.NaturalMassTreePlan

/-!
# Indexed descent in a packed forest of natural mass trees

Every static tree is stored in a bounded interval of one flat heap
array. Its query operates on local heap addresses and adds the base
only at the indexed read. It never constructs or copies a segment.
The logical slice is used solely to relate the query to the
existing exact integer-ticket tree theorem.
-/

namespace Engine.NaturalMassTree.Forest

/-- Shared heap array, tree base, and local cell count. -/
abbrev Segment := List Nat × Nat × Nat

/-- Read only inside this segment. Invalid intervals yield total default
reads, including when a local address reaches the end of its segment. -/
def readAt (s : Segment) (i : Nat) : Nat :=
  if i < s.2.2 then read s.1 (s.2.1+i) else 0

/-- Logical slice used for proof, never materialized by the query plan. -/
def slice (s : Segment) : List Nat :=
  (List.range s.2.2).map (fun i => read s.1 (s.2.1+i))

@[simp] theorem slice_length (s : Segment) : (slice s).length=s.2.2 := by simp [slice]

theorem read_slice (s : Segment) (i : Nat) : read (slice s) i=readAt s i := by
  unfold readAt read
  by_cases hi : i<s.2.2
  · rw [if_pos hi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hi)]
    simp [slice]
    rfl
  · rw [if_neg hi,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]
    rfl

def moveAt (s : Segment) (p : Cursor) : Cursor :=
  let left := min (2*p.1) s.2.2
  if p.2 ≤ readAt s left then (left,p.2)
  else (min (2*p.1+1) s.2.2,p.2-readAt s left)

theorem moveAt_eq (s : Segment) : moveAt s = NaturalMassTree.move (slice s) := by
  funext p
  simp only [moveAt,NaturalMassTree.move,slice_length,read_slice]

/-- Height, padded leaf count, shared segment, cap, draw alphabet, draw. -/
abbrev Request := Nat × Nat × Segment × Nat × Nat × Nat

def selectAt (x : Request) : Nat :=
  let u := ticket x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  if u ≤ readAt x.2.2.1 1 then
    ((moveAt x.2.2.1)^[x.1] (1,u)).1-x.2.1
  else x.2.1

theorem selectAt_eq (x : Request) :
    selectAt x = select (x.1,x.2.1,slice x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2) := by
  simp only [selectAt,select,descend,moveAt_eq,read_slice]

/-- The query uses the same bounded local descent as the single-tree
implementation. The heap segment is kept immutable throughout. -/
def selectAtPlan : Algorithm selectAt :=
  let descendPlan := (Algorithm.iterateWith moveAt).first (Nat × Bool)
  let init := descendPlan.prepare (fun x : Request =>
    let u := ticket x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
    ((x.1,x.2.2.1,(1,u)),(x.2.1,decide (u ≤ readAt x.2.2.1 1))))
  (init.map (fun z => if z.2.2 then z.1.1-z.2.1 else z.2.1)).congr (by
    intro x
    simp only [selectAt,decide_eq_true_eq])

def selectAtWork (x : Request) : Nat := 2*x.1+6

theorem selectAtPlan_cost_le (x : Request) : selectAtPlan.cost x ≤ selectAtWork x := by
  change 1+(2*x.1+4)+1≤_
  unfold selectAtWork
  omega

theorem selectAtSolves : selectAtPlan.kernel.Solves (fun x y => y=selectAt x) selectAtWork :=
  selectAtPlan.correct.bound selectAtPlan_cost_le

end Engine.NaturalMassTree.Forest

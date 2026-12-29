import Engine.Library.ForestWords.State
import Engine.Library.ArcRowsWords.Correct
import BlockFlow.Gen.ForestRoute.Discovery.Invariant

/-! Bridge from the primitive DFS arrays to the represented forest
traversal. Immutable CSR rows retain the ordered original arcs.
A cursor selects the exact unconsumed suffix. The two mutable
buffers represent the source's stack and reverse-completion list. -/

namespace BlockFlow.Gen.ForestRoute.Words
open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute.Discovery
open Engine.Library.ForestWords

variable {n m : ℕ}

/-- Primitive endpoint and enable-mask interface. -/
def sourceGraph (x : Euler.Input n m) : GraphInput :=
  (ArcRowsWords.sourceInput x,List.ofFn (fun e => if x.use e then 1 else 0))

/-- Actual graph input and physical oriented incidence output. -/
def source (x : Euler.Input n m) : Input :=
  (sourceGraph x,ArcRowsWords.output (sourceGraph x).1)

def parentCode (a : Option (Euler.Arc m)) : ℕ :=
  match a with
  | none => 0
  | some a => ArcRowsWords.code a+1

def markCode (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem source_vertices (x : Euler.Input n m) : vertices (source x)=n := rfl
@[simp] theorem source_edges (x : Euler.Input n m) : edges (source x)=m := rfl

-- Sketch: The primitive direction bit reads the opposite
-- endpoint from the retained original edge pair.
theorem source_head (x : Euler.Input n m) (a : Euler.Arc m) :
    head (source x) (ArcRowsWords.code a)=(x.graph.head a).val := by
  unfold head
  rw [ArcRowsWords.code_edge]
  rcases a with ⟨e,b⟩
  have h := ArcRowsWords.code_forward (m:=m) (e,b)
  unfold source sourceGraph ArcRowsWords.sourceInput NaturalIncidence.Endpoint.finiteInput
    NaturalIncidence.Endpoint.edge
  simp only [List.getElem?_ofFn,e.isLt,dif_pos,Fin.eta,Option.getD_some]
  cases b <;> simp [h,Incidence.head]

-- Sketch: The same original edge ID indexes the stored enable word.
theorem source_enabled (x : Euler.Input n m) (a : Euler.Arc m) :
    enabled (source x) (ArcRowsWords.code a)=markCode (x.use a.1) := by
  unfold enabled
  rw [ArcRowsWords.code_edge]
  simp [source,sourceGraph,Coordinates.read,a.1.isLt,markCode]

/-- Source row's original arc sequence is exactly the actual CSR
slice after encoding each direction. -/
-- Sketch: Apply the independently compiled oriented incidence
-- theorem and the exact segmented-array read identity.
theorem source_row_size (x : Euler.Input n m) (v : Fin n) :
    Segments.size (rows (source x)) v.val=(Buckets.row x.rows v).length := by
  have h : v.val < (List.ofFn (fun u : Fin n => (Buckets.row x.rows u).map ArcRowsWords.code)).length := by
    simpa using v.isLt
  change Segments.size (ArcRowsWords.output (ArcRowsWords.sourceInput x)) v.val=_
  rw [ArcRowsWords.source_output,Segments.size_encode h]
  simp

-- Sketch: Within the actual row, its selected cell reads the
-- exact encoded direction at the same source index.
theorem source_row_get (x : Euler.Input n m) (v : Fin n) (i : ℕ)
    (h : i < (Buckets.row x.rows v).length) :
    Segments.get (rows (source x)) v.val i=
      ArcRowsWords.code (Buckets.row x.rows v)[i] := by
  have hv : v.val < (List.ofFn (fun u : Fin n => (Buckets.row x.rows u).map ArcRowsWords.code)).length := by
    simpa using v.isLt
  have hi : i < ((List.ofFn (fun u : Fin n => (Buckets.row x.rows u).map ArcRowsWords.code))[v.val]).length := by
    simpa using h
  change Segments.get (ArcRowsWords.output (ArcRowsWords.sourceInput x)) v.val i=_
  rw [ArcRowsWords.source_output,Segments.get_encode hv hi]
  simp

/-- Every mutable physical table represents the corresponding
source fields with their actual fixed allocation. -/
structure Rep (x : Euler.Input n m) (s : Discovery.State n m) (z : ForestWords.State) : Prop where
  root_eq : root z=s.root
  cursor_len : (cursors z).length=n
  visited_len : (visited z).length=n
  parents_len : (parents z).length=n
  stack_len : (stack z).2.length=n
  done_len : (done z).2.length=n
  stack_bound : (stack z).1≤n
  done_bound : (done z).1≤n
  cursor_bound : ∀ v : Fin n, Coordinates.read (cursors z) v.val≤(Buckets.row x.rows v).length
  remaining : ∀ v : Fin n, Buckets.row s.remaining v =
    (Buckets.row x.rows v).drop (Coordinates.read (cursors z) v.val)
  seen_eq : ∀ v : Fin n, Coordinates.read (visited z) v.val=markCode (s.seen v)
  parent_eq : ∀ v : Fin n, Coordinates.read (parents z) v.val=parentCode (s.parent v)
  stack_eq : BoundedStack.view (stack z)=s.stack.map Fin.val
  done_eq : BoundedStack.view (done z)=s.doneRev.map Fin.val

-- Sketch: Blank buffers and zero row cursors represent the
-- original source start state, with all incidence rows pending.
theorem start_rep (x : Euler.Input n m) : Rep x (Discovery.start x) (ForestWords.start (source x)) := by
  refine ⟨rfl,by simp [ForestWords.start,cursors],by simp [ForestWords.start,visited],
    by simp [ForestWords.start,parents],by simp [ForestWords.start,stack,BoundedStack.empty],
    by simp [ForestWords.start,done,BoundedStack.empty],by simp [ForestWords.start,stack,BoundedStack.empty],
    by simp [ForestWords.start,done,BoundedStack.empty],?_,?_,?_,?_,rfl,rfl⟩
  · intro v
    simp [ForestWords.start,cursors,Coordinates.read,v.isLt]
  · intro v
    simp [ForestWords.start,cursors,Coordinates.read,v.isLt,Discovery.start]
  · intro v
    simp [ForestWords.start,visited,Coordinates.read,v.isLt,Discovery.start,State.seen,vectorFn,markCode]
  · intro v
    simp [ForestWords.start,parents,Coordinates.read,v.isLt,Discovery.start,State.parent,vectorFn,parentCode]

end BlockFlow.Gen.ForestRoute.Words

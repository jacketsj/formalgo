import BlockFlow.Gen.ForestRoute.Represented

/-!
# Rooted forest discovery by incidence-stack traversal

Starting with the stored enabled-edge mask, visit vertices
using a depth-first stack. Pop one incidence per edge visit.
For a fresh enabled destination, record the reversed arc as
its parent and push the new vertex. When an exhausted vertex
is popped, prepend it to the reverse postorder. Root indices
are scanned once, including isolated vertices.

All state transitions are bounded-size vector and list-head
operations. Row construction and the final reverse scan are
charged separately.
-/

namespace BlockFlow.Gen.ForestRoute.Discovery

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- The enabled mathematical edge set. -/
def enabledSet (x : Euler.Input n m) : Finset (Fin m) :=
  Finset.univ.filter fun e => x.use e = true

/-- Traversal state, with fixed-size indexed marks and parent pointers. -/
structure State (n m : ℕ) where
  root : ℕ
  remaining : Euler.Rows n m
  visited : Vector Bool n
  parents : Vector (Option (Euler.Arc m)) n
  stack : List (Fin n)
  doneRev : List (Fin n)

/-- Read the vertex visit mark. -/
def State.seen (s : State n m) (v : Fin n) : Bool := vectorFn s.visited v

/-- Read the vertex's stored parent arc. -/
def State.parent (s : State n m) (v : Fin n) : Option (Euler.Arc m) :=
  vectorFn s.parents v

/-- Mathematical order of completed vertices, followed by the
depth-first stack from deepest to shallowest. This is used
only in proofs; the traversal stores its two lists separately. -/
def State.orderList (s : State n m) : List (Fin n) := s.doneRev.reverse ++ s.stack

/-- The initial traversal state has all incidences pending. -/
def start (x : Euler.Input n m) : State n m :=
  ⟨0, x.rows, Vector.replicate n false, Vector.replicate n none, [], []⟩

/-- Discard the current root index when already visited. -/
def State.skipRoot (s : State n m) : State n m :=
  { s with root := s.root + 1 }

/-- Advance the root index and begin a fresh depth-first tree. -/
def State.pushRoot (s : State n m) (v : Fin n) : State n m :=
  { s with
    root := s.root + 1
    visited := s.visited.set v.val true
    stack := v :: s.stack }

/-- Pop the head of one remaining incidence row. -/
def State.popRow (s : State n m) (v : Fin n) (rest : List (Euler.Arc m)) : State n m :=
  { s with remaining := s.remaining.set v.val rest }

/-- Discover a new child through the enabled directed incidence,
storing the reversed arc as its parent. -/
def State.descend (x : Euler.Input n m) (s : State n m) (a : Euler.Arc m) : State n m :=
  let u := x.graph.head a
  { s with
    visited := s.visited.set u.val true
    parents := s.parents.set u.val (some (Incidence.flip a))
    stack := u :: s.stack }

/-- Complete the exhausted top vertex and append it to reverse postorder. -/
def State.finish (s : State n m) (v : Fin n) (rest : List (Fin n)) : State n m :=
  { s with stack := rest, doneRev := v :: s.doneRev }

/-- One constant-size traversal step. Incidences are consumed only
through row heads; the stack and reverse postorder use only cons/pop. -/
def advance (x : Euler.Input n m) (s : State n m) : State n m :=
  match s.stack with
  | [] =>
    if h : s.root < n then
      let v : Fin n := ⟨s.root, h⟩
      if s.seen v then s.skipRoot else s.pushRoot v
    else s
  | v :: vs =>
    match Buckets.row s.remaining v with
    | [] => s.finish v vs
    | a :: rest =>
      let next := s.popRow v rest
      if x.use a.1 && !(s.seen (x.graph.head a)) then
        next.descend x a
      else next

/-- Number of unused root visits, incidence visits and vertex
completion events. The decrease proof uses the visitation invariant. -/
def State.rank (s : State n m) : ℕ :=
  n - s.root + Buckets.size s.remaining + (n - s.doneRev.length)

/-- The traversal guard is local: unfinished stack or root scan. -/
def State.more (s : State n m) : Bool :=
  !s.stack.isEmpty || decide (s.root < n)

/-- A traversal finishes after at most n root visits, 2m incidence
visits and n completions. -/
def ticks (n m : ℕ) : ℕ := 2 * n + 2 * m

/-- Execute a bounded number of traversal ticks. -/
def run (x : Euler.Input n m) (k : ℕ) : State n m :=
  (advance x)^[k] (start x)

/-- The represented postorder value returned at the end. -/
def represent (x : Euler.Input n m) : Postorder n m :=
  let s := run x (ticks n m)
  ⟨s.parents, s.doneRev.reverse⟩

/-- The enabled edge set agrees with the stored mask. -/
-- Sketch: Expand the finite filter.
@[simp] theorem mem_enabledSet (x : Euler.Input n m) (e : Fin m) :
    e ∈ enabledSet x ↔ x.use e = true := by
  simp [enabledSet]

/-- A popped row is exactly an indexed replacement. -/
-- Sketch: Apply the fixed-vector lookup rule.
theorem State.popRow_read (s : State n m) (v u : Fin n) (rest : List (Euler.Arc m)) :
    Buckets.row (s.popRow v rest).remaining u =
      if v = u then rest else Buckets.row s.remaining u := by
  simp [State.popRow, Buckets.row, Vector.getElem_set, Fin.val_inj]

/-- Completing the current top preserves the mathematical partial
postorder list. -/
-- Sketch: Reverse the new completion cons and reassociate append.
theorem State.finish_orderList (s : State n m) {v : Fin n} {vs : List (Fin n)}
    (hs : s.stack = v :: vs) : (s.finish v vs).orderList = s.orderList := by
  simp [State.finish, State.orderList, hs, List.reverse_cons, List.append_assoc]

/-- The initial rank equals the full traversal allowance. -/
-- Sketch: The input rows have exactly two incidences per edge.
theorem start_rank (x : Euler.Input n m) : (start x).rank = ticks n m := by
  simp [start, State.rank, x.rows_size, ticks]
  omega

/-- Adding a tick applies advance once to the current prefix. -/
-- Sketch: The successor iterate equation.
theorem run_succ (x : Euler.Input n m) (k : ℕ) :
    run x (k + 1) = advance x (run x k) := by
  simp [run, Function.iterate_succ_apply']

end BlockFlow.Gen.ForestRoute.Discovery

import Engine.Library.Euler.Rows

/-!
# Euler orientation: greedy traversal

A current vertex consumes the first remaining incidence record.
If its edge is enabled and unused, orient it in that direction
and move to the other endpoint; otherwise discard the record.
When the current row is exhausted, advance the root index.
For an even enabled graph, correctness proves that an exhausted
current vertex equals the current root. All state changes use
fixed vectors and constant-size row-head operations.
-/

namespace Engine.Library.Euler

open Engine

variable {n m : ℕ}

abbrev Marks (m : ℕ) := Vector (Option Bool) m

/-- The signed quantity represented by an orientation mark. -/
def markSign : Option Bool → ℤ
  | none => 0
  | some true => 1
  | some false => -1

/-- The signed edge vector of a mark table. -/
def signed (marks : Marks m) (e : Fin m) : ℤ := markSign marks[e.val]

/-- The enabled-edge indicator used in the parity premise. -/
def Input.indicator (x : Input n m) (e : Fin m) : ℤ :=
  if x.use e then 1 else 0

/-- The input's directed indicator net is even at every vertex.
This is equivalent to even undirected enabled degree, since
orientations have the same parity and loops count twice. -/
def Input.EvenNet (x : Input n m) : Prop :=
  ∀ v, Even (x.graph.net x.indicator v)

/-- Contract for an orientation of all enabled edges and none of
the others, with zero signed net at every vertex. -/
def OrientationOK (x : Input n m) (marks : Marks m) : Prop :=
  (∀ e : Fin m, marks[e.val] ≠ none ↔ x.use e = true) ∧
  ∀ v, x.graph.net (signed marks) v = 0

/-- Root is the current root index, and current is the endpoint
of the open trail. The sentinel n means the traversal has finished. -/
structure State (n m : ℕ) where
  root : ℕ
  current : ℕ
  remaining : Rows n m
  marks : Marks m

/-- The initial state contains all incidence records and no marks. -/
def start (x : Input n m) : State n m := ⟨0, 0, x.rows, Vector.replicate m none⟩

/-- Remove the consumed head of one remaining row. -/
def State.pop (z : State n m) (v : Fin n) (rest : List (Arc m)) : State n m :=
  { z with remaining := z.remaining.set v.val rest }

/-- Record a fresh orientation and move to its destination. -/
def State.mark (x : Input n m) (z : State n m) (a : Arc m) : State n m :=
  { z with
    current := (x.graph.head a).val
    marks := z.marks.set a.1.val (some a.2) }

/-- Advance to the next root after consuming the current trail. -/
def State.nextRoot (z : State n m) : State n m :=
  { z with root := z.root + 1, current := z.root + 1 }

/-- One executable traversal tick. No incidence is searched for
inside a list; only the head is inspected. -/
def advance (x : Input n m) (z : State n m) : State n m :=
  if h : z.current < n then
    let v : Fin n := ⟨z.current, h⟩
    match Buckets.row z.remaining v with
    | [] => z.nextRoot
    | a :: rest =>
      let z' := z.pop v rest
      if x.use a.1 && (z.marks[a.1.val]).isNone then z'.mark x a else z'
  else z

/-- Number of unconsumed row records plus remaining root indices. -/
def State.rank (z : State n m) : ℕ := n - z.root + Buckets.size z.remaining

/-- At most n root advances and twice m incidence visits. -/
def tickBudget (n m : ℕ) : ℕ := n + 2 * m

/-- Executable fixed-budget traversal, absorbing the finished state. -/
def run (x : Input n m) (ticks : ℕ) : State n m :=
  (advance x)^[ticks] (start x)

/-- The computed orientation marks. -/
def orient (x : Input n m) : Marks m := (run x (tickBudget n m)).marks

end Engine.Library.Euler

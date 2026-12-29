import BlockFlow.Impl.BuildData
import Engine.Library.ForwardBuckets
import Engine.MethodExposes

/-!
# Dual sparse tables for the saddle-system builder

One entry creates a row record and a block record. Both are inserted
at the front of a vector-indexed bucket. Logical views below serve
only to compare the complete service trace with the reference builder.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

/-- The two physical tables share insertion order. -/
structure Tables (V : Type) (N p q : ℕ) where
  rows : Vector (List (Fin p × V × V)) N
  cols : Vector (List (Fin q × V)) p

namespace Tables

variable {V : Type} {N p q : ℕ}

/-- One empty bucket per key. -/
def empty : Tables V N p q :=
  ⟨Vector.replicate N [], Vector.replicate p []⟩

/-- Constant-size insertion in both directions. -/
def push (s : Tables V N p q) (i : Fin N) (j : Fin p) (b : Fin q) (v a : V) :
    Tables V N p q :=
  ⟨Buckets.put (i, j, v, a) s.rows, Buckets.put (j, b, a) s.cols⟩

/-- Compare open tables with the reference builder. -/
def view (s : Tables V N p q) :=
  (Buckets.forward s.rows, Buckets.forward s.cols)

-- Sketch: Each physical insertion realizes one logical append.
theorem view_push (s : Tables V N p q) (i : Fin N) (j : Fin p) (b : Fin q) (v a : V) :
    (s.push i j b v a).view =
      (Function.update s.view.1 i (s.view.1 i ++ [(j, v, a)]),
       Function.update s.view.2 j (s.view.2 j ++ [(b, a)])) := by
  simp only [view, push, Buckets.forward_put]

-- Sketch: Each insertion adds one record to each table.
theorem size_push (s : Tables V N p q) (i : Fin N) (j : Fin p) (b : Fin q) (v a : V) :
    Buckets.size (s.push i j b v a).rows = Buckets.size s.rows + 1 ∧
    Buckets.size (s.push i j b v a).cols = Buckets.size s.cols + 1 := by
  simp [push, Buckets.size_put]

end Tables

/-- Records indexed by IPM coordinates, prices and blocks. -/
abbrev Entries (V : Type) (m J L K : ℕ) :=
  Tables V (m + (m + J)) (L + J) (m + (m + K))

/-- Attach the vector of column values to the two open tables. -/
abbrev State (V : Type) (m J L K : ℕ) := Entries V m J L K × Vector V (L + J)

variable {V : Type} {m J L K : ℕ}

def observe (s : State V m J L K) :=
  (s.1.view.1, s.1.view.2, Method.readVector s.2)

/-- Keep or skip an optional method without changing the observation. -/
-- Sketch: Use the given simulation on the active branch and project
-- the original value directly on the inactive branch.
theorem conditional {A B : Type} {read : A → B} {p : Method (OpRet V) A}
    {q : Method (OpRet V) B} (b : Bool) (a : A) (h : Method.Exposes read p q) :
    Method.Exposes read (l3a_cond b p a) (l3a_cond b q (read a)) := by
  cases b
  · exact Method.Exposes.ret rfl
  · exact h

end BlockFlow.Impl.Build

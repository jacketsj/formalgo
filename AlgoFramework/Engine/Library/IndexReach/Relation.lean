import Engine.Library.IndexReach.Links
import Engine.Library.IndexReach.Stack

/-!
# Refinement relation for directed reachability

The concrete traversal stores just a bit at every vertex and a
pointer per unfinished row. The abstract traversal also records
parents and the consumed prefix length in each stack frame.
-/

namespace Engine.Library.IndexReach.Network

open Engine.Library Frontier PartialMap

/-- Zero exactly for unseen vertices, one for discovered vertices. -/
structure Marks (n : Nat) (ms : List Nat) (t : Table Nat) : Prop where
  size : ms.length = n
  length : t.length = n
  read : ∀ i, ms.getD i 0 = if (cells t i).isNone then 0 else 1

-- Sketch: Empty tables have zero bits, including at out-of-range lookups.
theorem marks_empty (n : Nat) :
    Marks n (List.replicate n 0) (List.replicate n none) := by
  refine ⟨by simp, by simp, ?_⟩
  intro i
  by_cases h : i < n <;> simp [List.getD_eq_getElem?_getD, h]

-- Sketch: Discovery sets one bit and the corresponding parent record.
theorem Marks.set {n : Nat} {ms : List Nat} {t : Table Nat}
    (h : Marks n ms t) (v : Nat) (hv : v < n) (p : Nat × Nat) :
    Marks n (ms.set v 1) (t.set v (some p)) := by
  refine ⟨by simp [h.size], by simp [h.length], ?_⟩
  intro i
  by_cases he : v = i
  · subst i
    rw [cells_set_self _ _ (by rw [h.length]; exact hv)]
    simp [List.getD_eq_getElem?_getD, h.size, hv]
  · rw [cells_set_ne _ _ he]
    simpa [List.getD_eq_getElem?_getD, he] using h.read i

-- Sketch: Test the two possible cell shapes.
theorem Marks.test {n : Nat} {ms : List Nat} {t : Table Nat}
    (h : Marks n ms t) (v : Nat) :
    (ms.getD v 0 == 0) = (cells t v).isNone := by
  rw [h.read]
  cases cells t v <;> rfl

variable (g : Network)

/-- Match a pointer to the suffix left by a frontier frame. -/
def FrameOK (p : Nat) (f : Frame) : Prop :=
  f.1 < g.n ∧ Follows g.build.2 p ((row g.rows f.1).drop f.2)

/-- Simultaneous refinement of the visited set and the call stack. -/
structure Rel (z : View) (w : Frontier.State Nat) : Prop where
  marks : Marks g.n z.1 w.1
  stack : List.Forall₂ g.FrameOK z.2 w.2

-- Sketch: Start at the first outgoing edge of the source, with no
-- consumed prefix, after marking the source.
theorem rel_start (h : g.Valid) :
    g.Rel (observe (g.start g.build)) (Frontier.start g.rows g.source) := by
  rw [g.observe_start]
  simp only [Frontier.start, rows_length]
  refine ⟨(marks_empty g.n).set _ h.source _, .cons ?_ .nil⟩
  exact ⟨h.source, g.follows_row _ h.source⟩

end Engine.Library.IndexReach.Network

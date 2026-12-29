import BlockFlow.Gen.ForestRoute.Discovery.State

/-!
# Traversal invariants for represented forest discovery

Visited vertices are precisely the completed vertices and
the current stack, without repetitions. Parent arcs go from
visited children to visited parents on enabled nonloop edges,
in child-before-parent order. Every consumed enabled incidence
has a visited destination. When the stack is empty, all visited
vertices have exhausted rows; consequently a new root belongs
to a different connected component from every visited root.
-/

namespace BlockFlow.Gen.ForestRoute.Discovery

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRouting

variable {n m : ℕ}

/-- The semantic traversal invariant. -/
structure Valid (x : Euler.Input n m) (s : State n m) : Prop where
  root_le : s.root ≤ n
  seen_order : ∀ v, s.seen v = true ↔ v ∈ s.orderList
  nodup : s.orderList.Nodup
  scanned : ∀ v : Fin n, v.val < s.root → s.seen v = true
  row_tail : ∀ v a, a ∈ Buckets.row s.remaining v → x.graph.tail a = v
  consumed : ∀ a : Euler.Arc m, a ∉ Buckets.row s.remaining (x.graph.tail a) →
    x.use a.1 = true → s.seen (x.graph.head a) = true
  done_empty : ∀ v ∈ s.doneRev, Buckets.row s.remaining v = []
  parent_arc : ∀ v a, s.parent v = some a →
    x.graph.tail a = v ∧ x.graph.head a ≠ v ∧
      s.seen v = true ∧ s.seen (x.graph.head a) = true ∧ x.use a.1 = true
  order : s.orderList.Pairwise (fun v u =>
    ∀ a, s.parent u = some a → x.graph.head a ≠ v)
  roots_disjoint : ∀ v u, s.seen v = true → s.seen u = true →
    s.parent v = none → s.parent u = none → v ≠ u →
    ¬ reach (storedGraph x) (enabledSet x) v u

/-- The blank traversal has all incidences pending and no visits. -/
-- Sketch: Each direction is present in its own initial row.
theorem start_valid (x : Euler.Input n m) : Valid x (start x) := by
  refine ⟨by simp [start], ?_, by simp [start, State.orderList], ?_, ?_, ?_, ?_, ?_,
    by simp [start, State.orderList], ?_⟩
  · intro v
    simp [start, State.seen, State.orderList, vectorFn]
  · intro v hv
    simp [start] at hv
  · intro v a ha
    exact (x.row_mem v a).mp ha
  · intro a ha huse
    exact False.elim (ha ((x.row_mem (x.graph.tail a) a).mpr rfl))
  · intro v hv
    simp [start] at hv
  · intro v a ha
    simp [start, State.parent, vectorFn] at ha
  · intro v u hv
    simp [start, State.seen, vectorFn] at hv

/-- A visited vertex belongs to one of the actual stack/completion lists. -/
-- Sketch: Expand the mathematical partial order list.
theorem Valid.seen_lists {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    (v : Fin n) : s.seen v = true ↔ v ∈ s.doneRev ∨ v ∈ s.stack := by
  rw [h.seen_order, State.orderList, List.mem_append, List.mem_reverse]

/-- A stack vertex is marked visited. -/
-- Sketch: It belongs to the stack side of seen_lists.
theorem Valid.seen_stack {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) {v : Fin n} (hv : v ∈ s.stack) : s.seen v = true :=
  (h.seen_lists v).mpr (Or.inr hv)

/-- A completed vertex cannot still be on the stack. -/
-- Sketch: The concatenated order is duplicate-free.
theorem Valid.stack_not_done {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) {v : Fin n} (hv : v ∈ s.stack) : v ∉ s.doneRev := by
  intro hd
  have hh := (List.nodup_append.mp h.nodup).2.2 v (List.mem_reverse.mpr hd) v hv
  exact hh rfl

/-- Unvisited vertices have no parent arc. -/
-- Sketch: A present parent arc has a visited child.
theorem Valid.unseen_parent_none {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) {v : Fin n} (hv : s.seen v = false) : s.parent v = none := by
  cases hp : s.parent v with
  | none => rfl
  | some a =>
    have ht := (h.parent_arc v a hp).2.2.1
    simp [hv] at ht

/-- If a vertex is not visited it cannot be the parent of any
existing parent arc. -/
-- Sketch: The parent-arc invariant marks both endpoints.
theorem Valid.unseen_not_parent {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) {v : Fin n} (hv : s.seen v = false) {u : Fin n}
    {a : Euler.Arc m} (ha : s.parent u = some a) : x.graph.head a ≠ v := by
  intro he
  have ht := (h.parent_arc u a ha).2.2.2.1
  rw [he, hv] at ht
  contradiction

/-- The active stack and completed list together contain at
most n vertices. -/
-- Sketch: Apply the finite cardinality bound to the nodup list.
theorem Valid.visited_length_le {x : Euler.Input n m} {s : State n m} (h : Valid x s) :
    s.doneRev.length + s.stack.length ≤ n := by
  have hh := h.nodup.length_le_card
  simpa [State.orderList] using hh

/-- Any enabled adjacency is represented by a directed arc. -/
-- Sketch: Pick the original edge in its forward or backward direction.
theorem adjIn_enabled_arc (x : Euler.Input n m) {v u : Fin n}
    (h : adjIn (storedGraph x) (enabledSet x) v u) :
    ∃ a : Euler.Arc m, x.graph.tail a = v ∧ x.graph.head a = u ∧ x.use a.1 = true := by
  rcases h with ⟨e, he, h | h⟩
  · exact ⟨(e, true), h.1, h.2, (mem_enabledSet x e).mp he⟩
  · exact ⟨(e, false), h.2, h.1, (mem_enabledSet x e).mp he⟩

/-- With an empty stack, adjacency from a visited vertex cannot
lead to an unvisited destination. -/
-- Sketch: Every visited vertex has completed its entire row,
-- so every enabled outgoing incidence has a visited head.
theorem Valid.seen_adj_of_stack_empty {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) (hs : s.stack = []) {v u : Fin n}
    (hv : s.seen v = true) (hadj : adjIn (storedGraph x) (enabledSet x) v u) :
    s.seen u = true := by
  have hd : v ∈ s.doneRev := by simpa [hs] using (h.seen_lists v).mp hv
  obtain ⟨a, ht, hh, he⟩ := adjIn_enabled_arc x hadj
  rw [← hh]
  apply h.consumed a _ he
  rw [ht, h.done_empty v hd]
  simp

/-- With an empty stack, the visited set is a union of whole
enabled connected components. -/
-- Sketch: Induct over the enabled adjacency reach relation.
theorem Valid.seen_reach_of_stack_empty {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) (hs : s.stack = []) {v u : Fin n}
    (hv : s.seen v = true) (hr : reach (storedGraph x) (enabledSet x) v u) :
    s.seen u = true := by
  induction hr with
  | refl => exact hv
  | tail _ he ih => exact h.seen_adj_of_stack_empty hs ih he

/-- Any currently active stack vertex has room to complete. -/
-- Sketch: Its presence makes the active stack length positive.
theorem Valid.done_length_lt {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    {v : Fin n} {vs : List (Fin n)} (hs : s.stack = v :: vs) :
    s.doneRev.length < n := by
  have hh := h.visited_length_le
  rw [hs, List.length_cons] at hh
  omega

end BlockFlow.Gen.ForestRoute.Discovery

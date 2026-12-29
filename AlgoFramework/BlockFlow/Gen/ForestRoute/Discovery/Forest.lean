import BlockFlow.Gen.ForestRoute.Discovery.Work
import BlockFlow.Gen.ForestSelect.Exchange

/-!
# Any discovered parent forest is acyclic and spanning

A valid parent-postorder representation describes a forest:
when vertices are inserted from the end of the postorder,
each new parent edge joins a vertex isolated from the
already inserted later edges to its distinct parent. Thus
the parent graph is acyclic independently of the enabled
input mask. Traversing the entire graph discovers a
spanning forest, without inspecting any edge weight.
-/

namespace BlockFlow.Gen.ForestRoute.Discovery

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRouting BlockFlow.Gen.ForestSelect

variable {n m : ℕ}

/-- The represented parent edges of a postorder suffix. -/
noncomputable def suffixEdges (p : Postorder n m) (vs : List (Fin n)) : Finset (Fin m) :=
  open Classical in Finset.univ.filter fun e => p.uses vs e

/-- Suffix parent-edge membership is represented use. -/
-- Sketch: Expand the finite filter.
@[simp] theorem mem_suffixEdges (p : Postorder n m) (vs : List (Fin n)) (e : Fin m) :
    e ∈ suffixEdges p vs ↔ p.uses vs e := by
  classical
  simp [suffixEdges]

/-- A root contributes no edge when extending a suffix. -/
-- Sketch: Rewrite represented membership using uses_cons_none.
theorem suffixEdges_cons_none (p : Postorder n m) {v : Fin n} {vs : List (Fin n)}
    (ha : p.parent v = none) : suffixEdges p (v :: vs) = suffixEdges p vs := by
  ext e
  rw [mem_suffixEdges, mem_suffixEdges, p.uses_cons_none ha]

/-- A nonroot contributes exactly its parent edge. -/
-- Sketch: Rewrite represented membership using uses_cons_some.
theorem suffixEdges_cons_some (p : Postorder n m) {v : Fin n} {vs : List (Fin n)}
    {a : Euler.Arc m} (ha : p.parent v = some a) :
    suffixEdges p (v :: vs) = insert a.1 (suffixEdges p vs) := by
  ext e
  rw [mem_suffixEdges, Finset.mem_insert, mem_suffixEdges, p.uses_cons_some ha]

/-- An isolated vertex cannot reach a distinct vertex. -/
-- Sketch: Induct on a reachability witness. Any adjacency from
-- the isolated vertex would have an incident edge.
theorem reach_from_isolated {G : Digraph n m} {A : Finset (Fin m)}
    {v u : Fin n} (h : ∀ e ∈ A, G.tail e ≠ v ∧ G.head e ≠ v)
    (hr : reach G A v u) : u = v := by
  induction hr with
  | refl => rfl
  | tail _ hadj ih =>
    rcases hadj with ⟨e, he, he' | he'⟩
    · exact False.elim ((h e he).1 (he'.1.trans ih))
    · exact False.elim ((h e he).2 (he'.2.trans ih))

/-- Every postorder suffix represents a forest. -/
-- Sketch: Induct over the suffix. A nonroot adds only its parent
-- edge. Its child has no incident edge in the remaining tail,
-- so the parent joins disconnected vertices and preserves
-- the forest property.
theorem suffixEdges_forest {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (hp : p.Rep x F)
    (vs : List (Fin n)) (hnd : vs.Nodup)
    (ho : vs.Pairwise (fun v u => ∀ a, p.parent u = some a → x.graph.head a ≠ v)) :
    IsForest (storedGraph x) (suffixEdges p vs) := by
  induction vs with
  | nil =>
    intro e he
    rw [mem_suffixEdges, Postorder.uses] at he
    simp at he
  | cons v vs ih =>
    have hforest := ih (List.nodup_cons.mp hnd).2 (List.pairwise_cons.mp ho).2
    cases ha : p.parent v with
    | none =>
      rw [suffixEdges_cons_none p ha]
      exact hforest
    | some a =>
      rw [suffixEdges_cons_some p ha]
      apply forest_insert_of_disconnected hforest
      intro hr
      have hiso : ∀ e ∈ suffixEdges p vs,
          (storedGraph x).tail e ≠ v ∧ (storedGraph x).head e ≠ v := fun e he =>
        hp.tail_edges_away hnd ho ((mem_suffixEdges p vs e).mp he)
      have hparent : reach (storedGraph x) (suffixEdges p vs)
          (x.graph.tail a) (x.graph.head a) := by
        rcases a with ⟨e, b⟩
        cases b
        · exact reach_symm hr
        · exact hr
      rw [hp.child v a ha] at hparent
      exact hp.nonloop v a ha (reach_from_isolated hiso hparent)

/-- The selected set of any valid postorder is a forest. -/
-- Sketch: Its suffix edge set at the full list equals the
-- represented set, and suffixEdges_forest applies.
theorem rep_isForest {x : Euler.Input n m} {p : Postorder n m} {F : Finset (Fin m)}
    (hp : p.Rep x F) : IsForest (storedGraph x) F := by
  have heq : suffixEdges p p.vertices = F := by
    ext e
    exact (mem_suffixEdges p p.vertices e).trans (hp.selected e)
  rw [← heq]
  exact suffixEdges_forest hp p.vertices hp.nodup hp.order

/-- Turn on all stored edges for a spanning-forest traversal. -/
def allInput (x : Euler.Input n m) : Euler.Input n m :=
  { x with enabled := Vector.replicate m true }

/-- All edges are enabled in the spanning-forest traversal. -/
-- Sketch: The enabled vector consists entirely of true entries.
@[simp] theorem enabledSet_allInput (x : Euler.Input n m) :
    enabledSet (allInput x) = Finset.univ := by
  ext e
  simp [allInput, Euler.Input.use]

/-- Construct a spanning-forest postorder of the entire stored
graph, charging the full mask allocation and the actual DFS plan. -/
def spanPlan (x : Euler.Input n m) : Charged (Postorder n m) :=
  (Charged.pay m (Vector.replicate m true)).thenDo fun mask =>
    (Charged.pay 1 { x with enabled := mask }).thenDo representPlan

/-- The spanning plan computes the all-enabled representation. -/
-- Sketch: Substitute the full-mask allocation and DFS-plan value.
@[simp] theorem spanPlan_value (x : Euler.Input n m) :
    (spanPlan x).value = represent (allInput x) := by
  simp [spanPlan, allInput]

/-- Spanning-forest discovery is linear in stored graph size. -/
-- Sketch: Add the mask allocation and record update to the
-- unconditional traversal work.
theorem spanPlan_cost (x : Euler.Input n m) :
    (spanPlan x).cost = m + 1 + workBudget n m := by
  simp [spanPlan, representPlan_cost, Nat.add_assoc]

/-- The actual spanning-forest plan yields a valid postorder
whose represented edges are a spanning forest. The selected
edge set is used only in the semantic contract. -/
-- Sketch: All edges were enabled, so every edge is spanned
-- by the discovered parent arcs. Its terminal invariant
-- supplies the representation, and rep_isForest gives acyclicity.
theorem spanPlan_correct (x : Euler.Input n m) :
    let p := (spanPlan x).value
    let F := selectedEdges p
    p.Rep x F ∧ IsForest (storedGraph x) F ∧ Spans (storedGraph x) F := by
  let a := allInput x
  let s := run a (ticks n m)
  have h : Valid a s := run_valid a _
  obtain ⟨hr, hs⟩ := h.finished_of_more_false (run_finished a)
  have hp := h.rep_selected hr hs
  have hpx : s.output.Rep x (selectedEdges s.output) :=
    ⟨hp.nodup, hp.cover, hp.child, hp.nonloop, hp.order, hp.unique, hp.selected⟩
  rw [spanPlan_value]
  change s.output.Rep x (selectedEdges s.output) ∧
    IsForest (storedGraph x) (selectedEdges s.output) ∧
      Spans (storedGraph x) (selectedEdges s.output)
  refine ⟨hpx, rep_isForest hpx, ?_⟩
  intro e
  have he : e ∈ enabledSet a := by simp [a]
  exact h.selected_spans hr hs e he

end BlockFlow.Gen.ForestRoute.Discovery

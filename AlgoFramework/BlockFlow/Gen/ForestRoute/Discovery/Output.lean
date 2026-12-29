import BlockFlow.Gen.ForestRoute.Discovery.ParentPath

/-!
# Completed discovery represents all enabled forest edges

The completed list and parent table already satisfy the
postorder representation of their selected parent edges.
Distinct roots lie in distinct enabled connected components;
therefore each enabled edge's two endpoints reach the same
root using selected parent edges. If the enabled graph is a
forest, omitting any enabled edge would contradict its bridge
property. Thus every enabled forest edge appears exactly once
as a represented parent edge.
-/

namespace BlockFlow.Gen.ForestRoute.Discovery

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRouting

variable {n m : ℕ}

/-- The postorder returned by the completed state. Its reversal
is the mathematical value of a separately charged scan. -/
def State.output (s : State n m) : Postorder n m :=
  ⟨s.parents, s.doneRev.reverse⟩

/-- A terminal state represents exactly its selected parent
edges, with every vertex occurring once in postorder. -/
-- Sketch: At exhaustion the stack is empty, so the partial
-- order list is exactly the complete postorder. Parent
-- uniqueness follows from parent ordering and endpoints.
theorem Valid.rep_selected {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    (hr : s.root = n) (hs : s.stack = []) :
    s.output.Rep x (selectedEdges s.output) := by
  have hnd : s.output.vertices.Nodup := by
    simpa [State.output, State.orderList, hs] using h.nodup
  have hc : ∀ v, v ∈ s.output.vertices := h.done_all hr hs
  have ht : ∀ v a, s.output.parent v = some a → x.graph.tail a = v :=
    fun v a ha => (h.parent_arc v a ha).1
  have hn : ∀ v a, s.output.parent v = some a → x.graph.head a ≠ v :=
    fun v a ha => (h.parent_arc v a ha).2.1
  have ho : s.output.vertices.Pairwise (fun v u =>
      ∀ a, s.output.parent u = some a → x.graph.head a ≠ v) := by
    change s.doneRev.reverse.Pairwise _
    simpa [State.output, Postorder.parent, State.parent, State.orderList, hs] using h.order
  exact ⟨hnd, hc, ht, hn, ho, parent_unique x s.output ht hc ho,
    fun e => (mem_selectedEdges s.output e).symm⟩

/-- Every selected parent edge is enabled. -/
-- Sketch: Apply the enabled-edge condition of the stored parent.
theorem Valid.selected_subset {x : Euler.Input n m} {s : State n m} (h : Valid x s) :
    selectedEdges s.output ⊆ enabledSet x := by
  intro e he
  rcases (mem_selectedEdges s.output e).mp he with ⟨v, _, a, ha, rfl⟩
  exact (mem_enabledSet x a.1).mpr (h.parent_arc v a ha).2.2.2.2

/-- Parent reachability spans every enabled edge, for any enabled
graph. -/
-- Sketch: Both endpoints reach roots via parent edges. These
-- roots are connected by the original enabled edge, hence
-- equal by the disjoint-root invariant. Concatenate parent paths.
theorem Valid.selected_spans {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    (hr : s.root = n) (hs : s.stack = []) :
    ∀ e ∈ enabledSet x,
      reach (storedGraph x) (selectedEdges s.output) (x.graph.src e) (x.graph.dst e) := by
  let p := s.output
  let A := selectedEdges p
  have hp := h.rep_selected hr hs
  have hparent (v : Fin n) (a : Euler.Arc m) (ha : p.parent v = some a) : a.1 ∈ A :=
    (mem_selectedEdges p a.1).mpr ⟨v, hp.cover v, a, ha, rfl⟩
  have hroot (v : Fin n) : ∃ r, p.parent r = none ∧ reach (storedGraph x) A v r :=
    parent_reaches_root x p A hp.child hp.nonloop hparent p.vertices hp.order
      (fun _ _ _ _ => hp.cover _) v (hp.cover v)
  intro e he
  obtain ⟨r, hpr, hreachr⟩ := hroot (x.graph.src e)
  obtain ⟨q, hpq, hreachq⟩ := hroot (x.graph.dst e)
  have hlink : adjIn (storedGraph x) (enabledSet x) (x.graph.src e) (x.graph.dst e) :=
    ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  have hrq : reach (storedGraph x) (enabledSet x) r q :=
    reach_trans (reach_symm (reach_mono h.selected_subset hreachr))
      (reach_trans (Relation.ReflTransGen.single hlink)
        (reach_mono h.selected_subset hreachq))
  have heq : r = q := by
    by_contra hne
    exact h.roots_disjoint r q (h.seen_all hr r) (h.seen_all hr q) hpr hpq hne hrq
  subst q
  exact reach_trans hreachr (reach_symm hreachq)

/-- When the enabled edges form a forest, every enabled edge
is a selected parent edge. -/
-- Sketch: If an enabled edge were omitted, the parent path
-- spanning it would lie in the forest with that edge erased,
-- contradicting the bridge property.
theorem Valid.selected_eq_forest {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    (hr : s.root = n) (hs : s.stack = [])
    (hf : IsForest (storedGraph x) (enabledSet x)) :
    selectedEdges s.output = enabledSet x := by
  classical
  apply Finset.Subset.antisymm h.selected_subset
  intro e he
  by_contra hn
  have hsub : selectedEdges s.output ⊆ (enabledSet x).erase e := by
    intro b hb
    exact Finset.mem_erase.mpr ⟨fun hbe => hn (hbe ▸ hb), h.selected_subset hb⟩
  exact hf e he (reach_mono hsub (h.selected_spans hr hs e he))

/-- The executable fixed-budget traversal returns a valid
postorder representation of the enabled forest. -/
-- Sketch: Its terminal invariant supplies the representation
-- and the bridge property identifies all selected edges.
theorem represent_correct (x : Euler.Input n m)
    (hf : IsForest (storedGraph x) (enabledSet x)) :
    (represent x).Rep x (enabledSet x) := by
  let s := run x (ticks n m)
  have h : Valid x s := run_valid x _
  obtain ⟨hr, hs⟩ := h.finished_of_more_false (run_finished x)
  change s.output.Rep x (enabledSet x)
  rw [← h.selected_eq_forest hr hs hf]
  exact h.rep_selected hr hs

/-- The framework traversal dynamics use the same executable
initial state and nonterminal ticks, returning a terminal state. -/
def dynamics (x : Euler.Input n m) : Dynamics (State n m) (State n m) where
  step s t := Valid x s ∧ s.more = true ∧ t = advance x s
  returns s out := Valid x s ∧ s.more = false ∧ out = s

/-- Every returned state represents the enabled forest. -/
-- Sketch: Apply the terminal invariant and bridge property.
theorem dynamics_correct (x : Euler.Input n m)
    (hf : IsForest (storedGraph x) (enabledSet x)) :
    (dynamics x).Correct (fun _ s => s.output.Rep x (enabledSet x)) := by
  intro _ _ _ s hret
  obtain ⟨h, hm, rfl⟩ := hret
  obtain ⟨hr, hs⟩ := h.finished_of_more_false hm
  rw [← h.selected_eq_forest hr hs hf]
  exact h.rep_selected hr hs

/-- All finite paths in the traversal dynamics satisfy the
remaining-event duration bound. -/
-- Sketch: Every transition lowers rank by one.
theorem dynamics_duration (x : Euler.Input n m) : (dynamics x).Duration State.rank := by
  apply Dynamics.byRank
  intro s t hstep
  obtain ⟨h, hm, rfl⟩ := hstep
  have hh := advance_rank h hm
  omega

end BlockFlow.Gen.ForestRoute.Discovery

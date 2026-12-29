import BlockFlow.MaxFlow.Pack.Canonical
import BlockFlow.MaxFlow.Normalize

/-!
# The packed table is the public graph of the normalized instance

The raw transformation preserves edge order and uses the same
zero-capacity replacement and active numbering as the mathematical
driver. The dictionary recovers original labels by indexed reads.
-/

namespace BlockFlow.MaxFlow.Pack

open Check Engine.Library

variable (P : Input)

-- Sketch: Both endpoint ranks agree with the canonical equivalence
-- before replacing a zero capacity by a loop at the tail.
theorem rewrite_eq (e : Fin P.m) :
    rewriteEdge (graph P, table (graph P)) e.val =
      ((P.normalized.G.tail e).val, (P.normalized.G.head e).val, P.normalized.cap e) := by
  have ht := rank_eq P (i := 2 + e.val) (by omega)
    ⟨P.G.tail e, P.tail_active e⟩ (key_tail P e)
  have hh := rank_eq P (i := P.m + 2 + e.val) (by omega)
    ⟨P.G.head e, P.head_active e⟩ (key_head P e)
  simp only [rewriteEdge, count_graph, ht, hh, edge_graph]
  by_cases h : P.cap e = 0
  · simp only [Input.normalized, Input.positive, Input.packed, h, ↓reduceIte]
  · simp only [Input.normalized, Input.positive, Input.packed, h, ↓reduceIte]

-- Sketch: Read both terminals and the count, then compare the
-- original edge order with the canonical graph table pointwise.
theorem pack_graph : (pack (graph P)).1 = graph P.normalized := by
  have hs := rank_eq P (i := 0) (by omega) ⟨P.s, P.source_active⟩ rfl
  have ht := rank_eq P (i := 1) (by omega) ⟨P.t, P.sink_active⟩ rfl
  simp only [pack, dictionary, Radix.padded, List.length_ofFn, hs, ht, count_graph]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  change (List.range P.m).map _ = List.ofFn (fun e : Fin P.m =>
    ((P.normalized.G.tail e).val, (P.normalized.G.head e).val, P.normalized.cap e))
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact rewrite_eq P ⟨i, by simpa using hj⟩

-- Sketch: The inverse labels occupy the valid prefix of the padded table.
theorem pack_label (i : Fin P.activeVertices.card) :
    (pack (graph P)).2.getD i.val 0 = label P i := by
  change (table (graph P)).1.2.getD i.val 0 = _
  rw [dictionary, Compression.padded_read _ _ _ (by simp)]
  exact read_ofFn (label P) i 0

/-- A raw request is executed as specified. Whenever a public graph
matches it, the output is the canonical compact graph and inverse. -/
def Valid (g : Graph) (r : Output) : Prop :=
  r = pack g ∧ ∀ Q : Input, g = graph Q →
    r.1 = graph Q.normalized ∧ ∀ i : Fin Q.activeVertices.card, r.2.getD i.val 0 = label Q i

-- Sketch: The plan's cost is independent of the label distribution.
theorem solves : plan.kernel.Solves Valid work := by
  refine (plan.solves ?_).bound (fun g => (plan_cost g).le)
  intro g
  refine ⟨rfl, ?_⟩
  rintro Q rfl
  exact ⟨pack_graph Q, pack_label Q⟩

end BlockFlow.MaxFlow.Pack

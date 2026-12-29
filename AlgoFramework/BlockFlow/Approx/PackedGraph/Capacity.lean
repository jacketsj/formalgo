import BlockFlow.Gen.IncidentPack
import BlockFlow.Approx.CMGContext

/-!
# Capacities and parent degrees in a compact graph

The incident-edge packing retains the complete original contribution
to each parent vertex's degree. Every exterior edge still crosses
the local parent, regardless of the exterior dummy's top label.
Induced capacities, cut boundaries and capacities into removed sets
therefore agree exactly under the parent bijection.
-/

namespace BlockFlow.Gen.IncidentPack

open BlockFlow.Approx Finset

variable {n m k l : ℕ} {G : Digraph n m} {A : Finset (Fin n)}
variable (p : IncidentPack G A k l) (c : Fin m → ℝ)

-- Sketch: The two endpoints' parent-membership bits have the same values.
theorem indCap_eq (i : Fin l) :
    indCap p.graph (p.cap c) p.localA i = indCap G c A (p.edge i) := by
  simp only [indCap, graph, cap, ← p.inside]

-- Sketch: In a fully internal edge, local and original cut membership agree.
theorem crosses_lift (U : Finset (Fin k)) (i : Fin l)
    (ht : G.tail (p.edge i) ∈ A) (hh : G.head (p.edge i) ∈ A) :
    p.graph.Crosses U i ↔ G.Crosses (p.liftSet U) (p.edge i) := by
  simp [Digraph.Crosses, graph, liftSet, ht, hh]

-- Sketch: On an internal edge, its crossing predicate and capacity agree.
-- Every exterior edge has induced capacity zero. Reindex the sum by
-- retained edges and add back the discarded zero contributions.
theorem boundary_eq (U : Finset (Fin k)) :
    p.graph.boundary (indCap p.graph (p.cap c) p.localA) U =
      G.boundary (indCap G c A) (p.liftSet U) := by
  let f := fun e => if G.Crosses (p.liftSet U) e then indCap G c A e else 0
  unfold Digraph.boundary
  calc
    _ = ∑ i, f (p.edge i) := by
      apply sum_congr rfl
      intro i _
      rw [p.indCap_eq c]
      by_cases hv : G.tail (p.edge i) ∈ A ∧ G.head (p.edge i) ∈ A
      · simp [f, p.crosses_lift U i hv.1 hv.2]
      · simp [f, indCap, hv]
    _ = ∑ e ∈ incidentEdges G A, f e := p.sum_edges f
    _ = ∑ e, f e := by
      apply sum_subset (subset_univ _)
      intro e _ he
      have hn : ¬ (G.tail e ∈ A ∧ G.head e ∈ A) := by
        intro h
        exact he (mem_filter.mpr ⟨mem_univ _, Or.inl h.1⟩)
      simp [f, indCap, hn]

-- Sketch: For an inside vertex, the packed equality of either endpoint
-- identifies its original endpoint. If the edge is internal, membership
-- in the local cut is the same as membership in its lift. Exterior edges
-- again contribute zero under the induced capacities.
theorem capTo_eq (U : Finset (Fin k)) (v : Fin n) (hv : v ∈ A) :
    capTo p.graph (indCap p.graph (p.cap c) p.localA) U (p.pack v) =
      capTo G (indCap G c A) (p.liftSet U) v := by
  let f := fun e => if (G.tail e = v ∧ G.head e ∈ p.liftSet U ∧ v ∉ p.liftSet U) ∨
      (G.head e = v ∧ G.tail e ∈ p.liftSet U ∧ v ∉ p.liftSet U)
    then indCap G c A e else 0
  unfold capTo
  rw [sum_filter, sum_filter]
  calc
    _ = ∑ i, f (p.edge i) := by
      apply sum_congr rfl
      intro i _
      rw [p.indCap_eq c]
      by_cases h : G.tail (p.edge i) ∈ A ∧ G.head (p.edge i) ∈ A
      · simp [f, graph, liftSet, hv, h.1, h.2, p.pack_eq_iff hv]
      · simp [f, indCap, h]
    _ = ∑ e ∈ incidentEdges G A, f e := p.sum_edges f
    _ = ∑ e, f e := by
      apply sum_subset (subset_univ _)
      intro e _ he
      have hn : ¬ (G.tail e ∈ A ∧ G.head e ∈ A) := by
        intro h
        exact he (mem_filter.mpr ⟨mem_univ _, Or.inl h.1⟩)
      simp [f, indCap, hn]

-- Sketch: An internal edge retains its top labels, so their inequality is
-- unchanged. An edge touching the exterior crosses the parent in both
-- graphs. The retained-edge condition excludes two exterior endpoints.
theorem cross_union_eq (P : Fin n → ℕ) (i : Fin l) :
    (CrossP p.graph (p.restrict P) i ∨ CrossS p.graph p.localA i) ↔
      CrossP G P (p.edge i) ∨ CrossS G A (p.edge i) := by
  have hi := (p.edge_mem (p.edge i)).mp ⟨i, rfl⟩
  have hinc := (mem_filter.mp hi).2
  unfold CrossP CrossS Digraph.Crosses
  by_cases ht : G.tail (p.edge i) ∈ A <;> by_cases hh : G.head (p.edge i) ∈ A
  · simp [graph, ← p.inside, ht, hh, p.restrict_pack]
  · simp [graph, ← p.inside, ht, hh]
  · simp [graph, ← p.inside, ht, hh]
  · exact (hinc.elim ht hh).elim

-- Sketch: On a parent vertex the per-edge degree contribution is preserved
-- by the packed endpoint equality and the crossing-union equivalence.
-- Reindex all incident edges; every omitted edge misses this vertex.
theorem weight_eq (P : Fin n → ℕ) (v : Fin n) (hv : v ∈ A) :
    dW p.graph (p.cap c) (p.restrict P) p.localA (p.pack v) = dW G c P A v := by
  let f := fun e => if (CrossP G P e ∨ CrossS G A e) ∧
      ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v)) then c e else 0
  unfold dW
  rw [if_pos ((p.inside v).mp hv), if_pos hv]
  unfold degIn
  rw [sum_filter, sum_filter]
  calc
    _ = ∑ i, f (p.edge i) := by
      apply sum_congr rfl
      intro i _
      have hcond :
          (CrossP p.graph (p.restrict P) i ∨ CrossS p.graph p.localA i) ∧
            ((p.graph.tail i = p.pack v ∧ p.graph.head i ≠ p.pack v) ∨
              (p.graph.head i = p.pack v ∧ p.graph.tail i ≠ p.pack v)) ↔
          (CrossP G P (p.edge i) ∨ CrossS G A (p.edge i)) ∧
            ((G.tail (p.edge i) = v ∧ G.head (p.edge i) ≠ v) ∨
              (G.head (p.edge i) = v ∧ G.tail (p.edge i) ≠ v)) := by
        exact and_congr (p.cross_union_eq P i) (by simp [graph, p.pack_eq_iff hv])
      unfold f
      by_cases hc : (CrossP G P (p.edge i) ∨ CrossS G A (p.edge i)) ∧
          ((G.tail (p.edge i) = v ∧ G.head (p.edge i) ≠ v) ∨
            (G.head (p.edge i) = v ∧ G.tail (p.edge i) ≠ v))
      · rw [if_pos (hcond.mpr hc), if_pos hc]
        rfl
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
    _ = ∑ e ∈ incidentEdges G A, f e := p.sum_edges f
    _ = ∑ e, f e := by
      apply sum_subset (subset_univ _)
      intro e _ he
      have ht : G.tail e ≠ v := fun h => he (mem_filter.mpr ⟨mem_univ _, Or.inl (h.symm ▸ hv)⟩)
      have hh : G.head e ≠ v := fun h => he (mem_filter.mpr ⟨mem_univ _, Or.inr (h.symm ▸ hv)⟩)
      simp [f, ht, hh]

end BlockFlow.Gen.IncidentPack

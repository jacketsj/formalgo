import BlockFlow.Gen.ForestSelect.ScanPlan

/-!
# Connectivity interpretation of the Kruskal union table

The table's find-equivalence classes agree exactly with
reachability in the selected-edge subgraph. A successful
join adds the scanned edge and merges precisely its two
old classes. A skipped edge has endpoints already connected.
-/

namespace BlockFlow.Gen.ForestSelect

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRouting Finset

variable {n m : ℕ}

/-- The exact interpretation of the stored union table. -/
structure Components (x : Euler.Input n m) (s : ScanState n m) : Prop where
  valid : UnionFind.Valid s.uf
  find_eq : ∀ u v, s.uf.find u = s.uf.find v ↔ reach (storedGraph x) s.selected u v

/-- Singleton classes agree with connectivity of the empty chosen set. -/
-- Sketch: The initial find labels are the vertices themselves.
theorem components_initial (x : Euler.Input n m) : Components x (start n m) := by
  refine ⟨UnionFind.start_valid n, ?_⟩
  intro u v
  change (UnionFind.start n).find u = (UnionFind.start n).find v ↔ _
  rw [UnionFind.start_find, UnionFind.start_find, start_selected, reach_empty_iff]

/-- A scan step has the corresponding endpoint-union table. -/
-- Sketch: The finishJoin operation only wraps the returned
-- union table alongside its selected mask.
theorem step_uf (x : Euler.Input n m) (s : ScanState n m) (e : Fin m) :
    (step x s e).uf = (s.uf.join (x.graph.src e) (x.graph.dst e)).state := rfl

/-- The exact effect on the selected edges is insertion iff
the two find labels were distinct. -/
-- Sketch: The join's merged flag compares exactly its root labels.
theorem step_selected (x : Euler.Input n m) (s : ScanState n m) (e : Fin m) :
    (step x s e).selected =
      if s.uf.find (x.graph.src e) = s.uf.find (x.graph.dst e)
        then s.selected else insert e s.selected := by
  unfold step
  rw [ScanState.finishJoin_selected, UnionFind.State.join_merged]
  split <;> simp_all

/-- The union table and selected mask continue to agree exactly
on connectivity under each actual scan step. -/
-- Sketch: For different endpoint classes, use the graph's
-- reach_union_edge identity and union-find's join_find_eq
-- relation. In the equal-class case the added relation is
-- already implied by connectivity.
theorem Components.step {x : Euler.Input n m} {s : ScanState n m}
    (h : Components x s) (e : Fin m) : Components x (step x s e) := by
  refine ⟨by rw [step_uf]; exact h.valid.join _ _, ?_⟩
  intro u v
  rw [step_uf, h.valid.join_find_eq]
  simp_rw [h.find_eq]
  rw [step_selected]
  by_cases he : s.uf.find (x.graph.src e) = s.uf.find (x.graph.dst e)
  · rw [if_pos he]
    have hr := (h.find_eq (x.graph.src e) (x.graph.dst e)).mp he
    constructor
    · rintro (huv | ⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact huv
      · exact reach_trans ha (reach_trans hr (reach_symm hb))
      · exact reach_trans ha (reach_trans (reach_symm hr) (reach_symm hb))
    · exact Or.inl
  · rw [if_neg he]
    have hen : e ∉ s.selected := by
      intro hh
      apply he
      exact (h.find_eq _ _).mpr (Relation.ReflTransGen.single
        ⟨e, hh, Or.inl ⟨rfl, rfl⟩⟩)
    rw [reach_union_edge hen]
    constructor <;> rintro (hh | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact Or.inl hh
    · exact Or.inr (Or.inl ⟨ha, reach_symm hb⟩)
    · exact Or.inr (Or.inr ⟨ha, reach_symm hb⟩)
    · exact Or.inl hh
    · exact Or.inr (Or.inl ⟨ha, reach_symm hb⟩)
    · exact Or.inr (Or.inr ⟨ha, reach_symm hb⟩)

/-- The actual step preserves the weight-greedy invariant
when the current edge has maximum unprocessed weight. -/
-- Sketch: The find comparison is exactly the reachability
-- test of the greedy skip or insert theorem.
theorem Components.greedy_step {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {x : Euler.Input n m} {s : ScanState n m} (h : Components x s)
    {done : Finset (Fin m)} {w : Fin m → 𝕜}
    (hg : GreedyInv (storedGraph x) w done s.selected) (e : Fin m)
    (hw : ∀ f, f ∉ done → w f ≤ w e) :
    GreedyInv (storedGraph x) w (insert e done) (ForestSelect.step x s e).selected := by
  rw [step_selected]
  by_cases he : s.uf.find (x.graph.src e) = s.uf.find (x.graph.dst e)
  · rw [if_pos he]
    exact hg.skip ((h.find_eq _ _).mp he)
  · rw [if_neg he]
    exact hg.insert (fun hr => he ((h.find_eq _ _).mpr hr)) hw

end BlockFlow.Gen.ForestSelect

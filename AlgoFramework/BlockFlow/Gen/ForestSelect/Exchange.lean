import BlockFlow.Gen.ForestRouting

/-!
# Maximum spanning forest exchange for the greedy scan

Kruskal's greedy insertion preserves acyclicity whenever the
edge endpoints are in separate selected components. In any
spanning forest extending the chosen edges, a new edge joining
separate chosen components can replace a forest edge outside
the chosen subset. The essential erased edge is obtained
without an executable path search; this is a mathematical
exchange proof for the later union-find scan.
-/

namespace BlockFlow.Gen.ForestSelect

open BlockFlow.Gen.ForestRouting

variable {n m : ℕ} {G : Digraph n m}

/-- Inserting an edge across distinct forest components retains
the forest bridge property. -/
-- Sketch: For an old edge g, any new bypass in the enlarged
-- forest must use the inserted edge and would give a path
-- between its formerly disconnected endpoints in the old forest.
theorem forest_insert_of_disconnected {T : Finset (Fin m)} {e : Fin m}
    (hT : IsForest G T) (he : ¬ reach G T (G.tail e) (G.head e)) :
    IsForest G (insert e T) := by
  classical
  have hen : e ∉ T := fun h =>
    he (Relation.ReflTransGen.single ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩)
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · rw [Finset.erase_insert hen]
    exact he
  · have hge : g ≠ e := fun h => hen (h ▸ hg)
    rw [Finset.erase_insert_of_ne (Ne.symm hge)]
    have hen' : e ∉ T.erase g := fun h => hen (Finset.mem_of_mem_erase h)
    intro hreach
    rw [reach_union_edge hen'] at hreach
    have hsub := Finset.erase_subset g T
    have hgpath : reach G T (G.tail g) (G.head g) :=
      Relation.ReflTransGen.single ⟨g, hg, Or.inl ⟨rfl, rfl⟩⟩
    rcases hreach with h | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hT g hg h
    · exact he (reach_trans (reach_symm (reach_mono hsub hu))
        (reach_trans hgpath (reach_symm (reach_mono hsub hv))))
    · exact he (reach_trans (reach_mono hsub hv)
        (reach_trans (reach_symm hgpath) (reach_mono hsub hu)))

/-- In a forest, if two vertices remain connected after an
edge is erased from the full forest, a connection within any
subforest can also avoid that edge. -/
-- Sketch: Decompose a subforest connection by whether it uses
-- the erased edge. Either direction through that edge,
-- together with the avoiding full-forest connection, would
-- violate its bridge property.
theorem reach_erase_subforest {H A : Finset (Fin m)} (hH : IsForest G H)
    (hA : A ⊆ H) {f : Fin m} (hf : f ∈ A) {v u : Fin n}
    (hreach : reach G A v u) (havoid : reach G (H.erase f) v u) :
    reach G (A.erase f) v u := by
  classical
  have hAeq : A = insert f (A.erase f) := (Finset.insert_erase hf).symm
  rw [hAeq, reach_union_edge (Finset.notMem_erase f A)] at hreach
  have hsub : A.erase f ⊆ H.erase f := fun e he =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he).1, hA (Finset.mem_of_mem_erase he)⟩
  rcases hreach with h | ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact h
  · exact False.elim (hH f (hA hf) (reach_trans (reach_symm (reach_mono hsub ht))
      (reach_trans havoid (reach_symm (reach_mono hsub hh)))))
  · exact False.elim (hH f (hA hf) (reach_trans (reach_mono hsub hh)
      (reach_trans (reach_symm havoid) (reach_mono hsub ht))))

/-- If every edge outside a specified subset is individually
avoidable in a forest, the connection already lies in that subset. -/
-- Sketch: Remove the extra edges one by one, using the bridge
-- property to preserve a connection within the shrinking subset.
theorem reach_subset_of_avoidable {H : Finset (Fin m)} (hH : IsForest G H)
    {v u : Fin n} (A : Finset (Fin m)) (T : Finset (Fin m))
    (hT : T ⊆ A) (hA : A ⊆ H) (hreach : reach G A v u)
    (havoid : ∀ f ∈ A, f ∉ T → reach G (H.erase f) v u) :
    reach G T v u := by
  classical
  induction A using Finset.strongInductionOn
  rename_i A ih
  by_cases hsub : A ⊆ T
  · exact reach_mono hsub hreach
  · obtain ⟨f, hf, hft⟩ := Finset.not_subset.mp hsub
    have hT' : T ⊆ A.erase f := fun e he =>
      Finset.mem_erase.mpr ⟨fun h => hft (h ▸ he), hT he⟩
    apply ih (A.erase f) (Finset.erase_ssubset hf) hT'
      ((Finset.erase_subset f A).trans hA)
      (reach_erase_subforest hH hA hf hreach (havoid f hf hft))
    intro b hb
    exact havoid b (Finset.mem_of_mem_erase hb)

/-- A connection in the full forest that cannot avoid an edge
crosses that edge's fundamental cut. -/
-- Sketch: Decompose the connection into the two sides of that
-- edge. Exactly one endpoint is reachable from its tail
-- in the erased forest.
theorem crosses_fundamental_of_essential {H : Finset (Fin m)} {f e : Fin m}
    (hf : f ∈ H) (hreach : reach G H (G.tail e) (G.head e))
    (hnot : ¬ reach G (H.erase f) (G.tail e) (G.head e)) :
    G.Crosses (fundamentalCut G H f) e := by
  classical
  have heq : H = insert f (H.erase f) := (Finset.insert_erase hf).symm
  rw [heq, reach_union_edge (Finset.notMem_erase f H)] at hreach
  rcases hreach with h | ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact False.elim (hnot h)
  · refine Or.inl ⟨mem_fundamentalCut.mpr (reach_symm ht), ?_⟩
    intro hhead
    exact hnot (reach_trans ht (mem_fundamentalCut.mp hhead))
  · refine Or.inr ⟨?_, mem_fundamentalCut.mpr hh⟩
    intro htail
    exact hnot (reach_trans (reach_symm (mem_fundamentalCut.mp htail)) hh)

/-- An edge connecting separate chosen components crosses the
fundamental cut of some unchosen edge of any extending spanning forest. -/
-- Sketch: Otherwise every extra forest edge is individually
-- avoidable on the connection between the new edge's endpoints.
-- Removing all of them would connect those endpoints in T.
theorem exists_exchange_edge {H T : Finset (Fin m)} {e : Fin m}
    (hH : IsForest G H) (hspan : Spans G H) (hT : T ⊆ H)
    (hen : ¬ reach G T (G.tail e) (G.head e)) :
    ∃ f ∈ H, f ∉ T ∧ G.Crosses (fundamentalCut G H f) e := by
  classical
  by_contra! h
  apply hen
  apply reach_subset_of_avoidable hH H T hT (Finset.Subset.refl _) (hspan e)
  intro f hf hft
  by_contra havoid
  exact h f hf hft (crosses_fundamental_of_essential hf (hspan e) havoid)

end BlockFlow.Gen.ForestSelect

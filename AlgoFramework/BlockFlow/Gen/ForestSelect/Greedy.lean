import BlockFlow.Gen.ForestSelect.Exchange

/-!
# Correctness of a decreasing-weight Kruskal scan

The processed edges are all spanned by the chosen forest,
which is a subset of the processed edges and can be extended
to some maximum spanning forest. On insertion, the exchange
lemma replaces an unchosen edge of such a maximum extension.
That replaced edge cannot have been processed before, since
all processed edges are already spanned by the chosen forest.
Its weight is therefore no larger than the new edge's weight.
-/

namespace BlockFlow.Gen.ForestSelect

open BlockFlow.Gen.ForestRouting Finset

variable {n m : ℕ} {G : Digraph n m}
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The greedy scan's forest, processed-set and maximum-extension
invariants. -/
structure GreedyInv (G : Digraph n m) (w : Fin m → 𝕜)
    (done T : Finset (Fin m)) : Prop where
  forest : IsForest G T
  processed : T ⊆ done
  span_done : ∀ e ∈ done, reach G T (G.tail e) (G.head e)
  extension : ∃ H, MaxSpanningForest G w H ∧ T ⊆ H

/-- Before any edge is inspected the empty forest satisfies the
greedy invariant. -/
-- Sketch: A maximum spanning forest exists and contains the
-- empty chosen set.
theorem greedy_initial (G : Digraph n m) (w : Fin m → 𝕜) :
    GreedyInv G w ∅ ∅ := by
  obtain ⟨H, hH⟩ := exists_maxSpanningForest G w
  exact ⟨fun _ h => by simp at h, Finset.Subset.refl _, fun _ h => by simp at h,
    ⟨H, hH, Finset.empty_subset _⟩⟩

omit [IsStrictOrderedRing 𝕜] in
/-- Skipping a new edge whose endpoints are connected preserves
the greedy invariant. -/
-- Sketch: That edge is already spanned, so only the processed
-- set changes.
theorem GreedyInv.skip {w : Fin m → 𝕜} {done T : Finset (Fin m)}
    (h : GreedyInv G w done T) {e : Fin m}
    (he : reach G T (G.tail e) (G.head e)) :
    GreedyInv G w (insert e done) T := by
  refine ⟨h.forest, h.processed.trans (subset_insert _ _), ?_, h.extension⟩
  intro f hf
  rcases mem_insert.mp hf with rfl | hf
  · exact he
  · exact h.span_done f hf

omit [IsStrictOrderedRing 𝕜] in
/-- Every processed edge belonging to a maximum extension
already belongs to the chosen forest. -/
-- Sketch: Otherwise its endpoints are connected by chosen
-- edges lying in the extension with this edge erased,
-- contradicting the extension's bridge property.
theorem GreedyInv.extension_processed {w : Fin m → 𝕜} {done T H : Finset (Fin m)}
    (h : GreedyInv G w done T) (hH : IsForest G H) (hsub : T ⊆ H)
    {e : Fin m} (he : e ∈ H) (hd : e ∈ done) : e ∈ T := by
  classical
  by_contra hn
  have hsub' : T ⊆ H.erase e := fun f hf =>
    mem_erase.mpr ⟨fun hh => hn (hh ▸ hf), hsub hf⟩
  exact hH e he (reach_mono hsub' (h.span_done e hd))

/-- The maximum extension persists when a new maximum-weight
unprocessed edge joins separate chosen components. -/
-- Sketch: Either an existing maximum extension contains the
-- edge, or replace an unchosen edge of that extension whose
-- fundamental cut the new edge crosses. The removed edge is
-- unprocessed, so weight monotonicity preserves optimality.
theorem GreedyInv.extension_insert {w : Fin m → 𝕜} {done T : Finset (Fin m)}
    (h : GreedyInv G w done T) {e : Fin m}
    (hen : ¬ reach G T (G.tail e) (G.head e))
    (hw : ∀ f, f ∉ done → w f ≤ w e) :
    ∃ H, MaxSpanningForest G w H ∧ insert e T ⊆ H := by
  classical
  obtain ⟨H, hH, hTH⟩ := h.extension
  by_cases he : e ∈ H
  · exact ⟨H, hH, insert_subset he hTH⟩
  · obtain ⟨f, hf, hft, hcross⟩ := exists_exchange_edge hH.1 hH.2.1 hTH hen
    have hfd : f ∉ done := fun hd => hft (h.extension_processed hH.1 hTH hf hd)
    let H' := insert e (H.erase f)
    have hforest : IsForest G H' := forest_insert_erase hH.1 hf hcross
    have hspan : Spans G H' := spans_insert_erase hH.1 hf hH.2.1 hcross
    have hsum : (∑ b ∈ H, w b) ≤ ∑ b ∈ H', w b := by
      unfold H'
      rw [sum_insert (fun hh => he (mem_of_mem_erase hh)), ← sum_erase_add H w hf]
      linarith [hw f hfd]
    refine ⟨H', ⟨hforest, hspan, fun H'' hh hhsp => (hH.2.2 H'' hh hhsp).trans hsum⟩, ?_⟩
    apply insert_subset (mem_insert_self _ _)
    intro b hb
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun hbf => hft (hbf ▸ hb), hTH hb⟩)

/-- Inserting a maximum-weight unprocessed edge across components
preserves the greedy invariant. -/
-- Sketch: The chosen forest stays acyclic, spans this edge
-- and every old processed edge, and retains a maximum extension.
theorem GreedyInv.insert {w : Fin m → 𝕜} {done T : Finset (Fin m)}
    (h : GreedyInv G w done T) {e : Fin m}
    (hen : ¬ reach G T (G.tail e) (G.head e))
    (hw : ∀ f, f ∉ done → w f ≤ w e) :
    GreedyInv G w (insert e done) (insert e T) := by
  refine ⟨forest_insert_of_disconnected h.forest hen, ?_, ?_, h.extension_insert hen hw⟩
  · exact Finset.insert_subset_insert _ h.processed
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact Relation.ReflTransGen.single ⟨f, mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩
    · exact reach_mono (subset_insert _ _) (h.span_done f hf)

omit [IsStrictOrderedRing 𝕜] in
/-- At exhaustion the greedy chosen set itself is maximum. -/
-- Sketch: All edges are processed, so no extending maximum
-- forest can contain any additional edge.
theorem GreedyInv.finished {w : Fin m → 𝕜} {T : Finset (Fin m)}
    (h : GreedyInv G w univ T) : MaxSpanningForest G w T := by
  obtain ⟨H, hH, hsub⟩ := h.extension
  have heq : H = T := Finset.Subset.antisymm
    (fun e he => h.extension_processed hH.1 hsub he (mem_univ e)) hsub
  simpa [heq] using hH

end BlockFlow.Gen.ForestSelect

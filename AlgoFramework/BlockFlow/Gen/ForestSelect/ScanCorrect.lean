import BlockFlow.Gen.ForestSelect.Components

/-!
# Correctness of the actual ordered Kruskal plan

A sorted-edge provider supplies a permutation of the finite
edge enumeration, ordered by nonincreasing weight. As the
charged scan proceeds, the remaining suffix covers every
unprocessed edge, so its head has maximum unprocessed weight.
The union table provides the exact connectivity decision and
the greedy invariant certifies maximum weight at exhaustion.
-/

namespace BlockFlow.Gen.ForestSelect

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute.Discovery BlockFlow.Gen.ForestRouting Finset

variable {n m : ℕ}

/-- Contract of the edge-order provider. A permutation covers
each edge exactly once, in decreasing weight order. -/
structure SortedEdges {𝕜 : Type} [LE 𝕜] (w : Fin m → 𝕜)
    (es : List (Fin m)) : Prop where
  perm : es.Perm (List.finRange m)
  order : es.Pairwise (fun e f => w f ≤ w e)

/-- The ordered enumeration has exactly m entries. -/
-- Sketch: Permutations preserve list length.
theorem SortedEdges.length {𝕜 : Type} [LE 𝕜] {w : Fin m → 𝕜} {es : List (Fin m)}
    (h : SortedEdges w es) : es.length = m := by
  simpa using h.perm.length_eq

/-- Every edge appears in the ordered enumeration. -/
-- Sketch: Use permutation membership and the full finite enumeration.
theorem SortedEdges.cover {𝕜 : Type} [LE 𝕜] {w : Fin m → 𝕜} {es : List (Fin m)}
    (h : SortedEdges w es) (e : Fin m) : e ∈ es :=
  h.perm.mem_iff.mpr (List.mem_finRange e)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Starting from the two scan invariants, scanning the sorted
suffix yields a maximum spanning forest when the suffix
covers all unprocessed edges. -/
-- Sketch: Its head is at least as heavy as every unprocessed
-- edge. Step the connectivity and greedy invariants; then the
-- remaining tail covers all edges not yet processed.
theorem scanFold_correct (x : Euler.Input n m) (w : Fin m → 𝕜)
    (es : List (Fin m)) (s : ScanState n m) (done : Finset (Fin m))
    (hc : Components x s) (hg : GreedyInv (storedGraph x) w done s.selected)
    (hcover : ∀ e, e ∉ done → e ∈ es)
    (horder : es.Pairwise (fun e f => w f ≤ w e)) :
    MaxSpanningForest (storedGraph x) w
      (scanFold x (UnionFind.findLimit n) es s).value.selected := by
  induction es generalizing s done with
  | nil =>
    have heq : done = univ := by
      ext e
      by_contra hn
      have he : e ∉ done := fun hb => hn (by simp [hb])
      exact List.not_mem_nil (hcover e he)
    subst done
    exact hg.finished
  | cons e es ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp horder
    have hw (f : Fin m) (hf : f ∉ done) : w f ≤ w e := by
      rcases List.mem_cons.mp (hcover f hf) with rfl | hmem
      · exact le_rfl
      · exact hfirst f hmem
    have hcover' (f : Fin m) (hf : f ∉ insert e done) : f ∈ es := by
      have hd : f ∉ done := fun hh => hf (mem_insert_of_mem hh)
      exact (List.mem_cons.mp (hcover f hd)).resolve_left
        (fun he => hf (he ▸ mem_insert_self e done))
    simp only [scanFold, Charged.thenDo_value, stepPlan_value]
    exact ih (step x s e) (insert e done) (hc.step e) (hc.greedy_step hg e hw) hcover' htail

/-- The actual charged Kruskal plan returns a mask representing
a maximum spanning forest of the original represented graph. -/
-- Sketch: Start the scan with singleton components and empty
-- processed forest; the ordered-edge contract supplies its
-- coverage and weight-order hypotheses.
theorem selectPlan_correct (x : Euler.Input n m) (w : Fin m → 𝕜)
    (es : List (Fin m)) (hs : SortedEdges w es) :
    MaxSpanningForest (storedGraph x) w (enabledSet (selectPlan x es).value) := by
  rw [selectPlan_selected]
  simpa only [start_selected] using scanFold_correct x w es (start n m) ∅
    (components_initial x) (by simpa only [start_selected] using greedy_initial (storedGraph x) w)
    (fun e _ => hs.cover e) hs.order

omit [Field 𝕜] [IsStrictOrderedRing 𝕜] in
/-- The ordered scan uses the same uniform near-linear budget
for every permutation of the edge enumeration. -/
-- Sketch: The sorted-edge provider guarantees exactly m entries.
theorem selectPlan_cost_sorted (x : Euler.Input n m) (w : Fin m → 𝕜)
    (es : List (Fin m)) (hs : SortedEdges w es) :
    (selectPlan x es).cost ≤ scanBudget n m m := by
  simpa only [hs.length] using selectPlan_cost x es

end BlockFlow.Gen.ForestSelect

import BlockFlow.Impl.Shortcut.Embed

/-!
# Exact signed-flow embedding

The opaque sign tests and nonzero tests reproduce the already verified
clean signed-flow embedding. All list traversals preserve the original
edge and vertex ordering, and the interpretation of the output is
exactly initialArcs of the mathematical decomposition.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut
open scoped Classical

variable {n m : ℕ}

/-- Exact interpretation of an optional positive terminal emission. -/
theorem positiveEmit_eval {V : Type} (a : ℝ) (u v : V) :
    (evalExact (positiveEmit 0 a u v)).map Record.arc =
      if 0 < a then some (Arc.mk u v a) else none := by
  by_cases h : 0 < a
  · simp [positiveEmit, evalOp, Record.arc, h, not_le.mpr h]
  · simp [positiveEmit, evalOp, h, le_of_not_gt h]

-- Sketch: A loop is always omitted. At nonloop endpoints, the sign test
-- picks the reference orientation, and the zero test or sign reversal
-- retains exactly the positive arc.
theorem edgeEmit_eval (G : Digraph n m) (f : Fin m → ℝ) (e : Fin m) :
    (evalExact (edgeEmit G f 0 e)).map Record.arc =
      if (edgeArc G f e).Valid then some (edgeArc G f e) else none := by
  classical
  by_cases hloop : G.tail e = G.head e
  · by_cases hf : 0 ≤ f e <;> simp [edgeEmit, edgeArc, Arc.Valid, hloop, hf]
  · by_cases hf : 0 ≤ f e
    · simp only [edgeEmit, hloop, if_false, evalExact_bind, evalExact_ask, evalOp, hf, decide_true,
        if_true, positiveEmit_eval, edgeArc]
      simp [Arc.Valid, hloop]
    · have hneg : f e < 0 := lt_of_not_ge hf
      have hpos : 0 < -f e := neg_pos.mpr hneg
      simp only [edgeEmit, hloop, if_false, evalExact_bind, evalExact_ask, evalOp, hf, decide_false,
        Bool.false_eq_true, if_false, edgeArc]
      rw [if_pos (by exact ⟨hpos, fun he => hloop (TerminalVertex.inner.inj he).symm⟩)]
      change some (Arc.mk (TerminalVertex.inner (G.head e)) (TerminalVertex.inner (G.tail e)) (0 - f e)) = _
      simp

-- Sketch: Dedicated source-copy arcs are never loops. Their exact positive
-- amount test is precisely the clean filter predicate.
theorem sourceEmit_eval (s : Fin n → ℝ) (v : Fin n) :
    (evalExact (sourceEmit s 0 v)).map Record.arc =
      if (sourceArc s v).Valid then some (sourceArc s v) else none := by
  unfold sourceEmit
  rw [positiveEmit_eval]
  simp [sourceArc, Arc.Valid]

-- Sketch: The same argument for the distinct sink-copy endpoints.
theorem sinkEmit_eval (t : Fin n → ℝ) (v : Fin n) :
    (evalExact (sinkEmit t 0 v)).map Record.arc =
      if (sinkArc t v).Valid then some (sinkArc t v) else none := by
  unfold sinkEmit
  rw [positiveEmit_eval]
  simp [sinkArc, Arc.Valid]

-- Sketch: Map the exact optional outputs along the traversal, then
-- use the one-record interpretation. The resulting filter-map selects
-- exactly the positive nonloop mathematical arcs.
theorem collect_clean_eval {X V : Type} [DecidableEq V]
    (emit : X → Method (OpRet ℝ) (Option (Record ℝ V))) (arc : X → Arc V)
    (xs : List X)
    (h : ∀ x, (evalExact (emit x)).map Record.arc =
      if (arc x).Valid then some (arc x) else none) :
    (evalExact (collectM emit xs)).map Record.arc = clean (xs.map arc) := by
  classical
  rw [collectM_eval, List.map_filterMap]
  simp only [h]
  unfold clean
  rw [← List.filterMap_some (l := (xs.map arc).filter fun a => decide a.Valid),
    List.filterMap_filter, List.filterMap_map]
  simp [decide_eq_true_eq]

-- Sketch: The three optional traversals implement their respective clean
-- filters. Concatenation commutes with this filter and preserves their order.
theorem initialRecords_eval (G : Digraph n m) (f : Fin m → ℝ) (s t : Fin n → ℝ) :
    (evalExact (initialRecords G f s t)).map Record.arc = initialArcs G f s t := by
  simp only [initialRecords, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero, evalExact_pure,
    List.map_append]
  rw [collect_clean_eval _ (edgeArc G f) _ (edgeEmit_eval G f),
    collect_clean_eval _ (sourceArc s) _ (sourceEmit_eval s),
    collect_clean_eval _ (sinkArc t) _ (sinkEmit_eval t)]
  simp [initialArcs, rawArcs, clean, List.filter_append]

end BlockFlow.Impl.Shortcut

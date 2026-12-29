import BlockFlow.Gen.Shortcut.Embed

/-!
# Routing certificate for the balanced-interior embedding

Each nonzero original record is routed on its signed original edge,
and each terminal record connects two copies of the same position at
zero edge load. The complete embedded list therefore has ghost load
at most the absolute original flow on every edge.
-/

namespace BlockFlow.Gen.Shortcut

open Finset

variable {n m : ℕ} (G : Digraph n m)

/-- Witness on a single original edge, signed with its original flow. -/
def edgeFlow (f : Fin m → ℝ) (e : Fin m) (i : Fin m) : ℝ := if i = e then f e else 0

-- Sketch: Only the designated edge contributes a nonzero inflow term.
theorem inflow_edgeFlow (f : Fin m → ℝ) (e : Fin m) (v : Fin n) :
    G.inflow (edgeFlow f e) v = (if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0) := by
  unfold Digraph.inflow edgeFlow
  rw [sum_eq_single e]
  · simp
  · intro i _ hi; simp [hi]
  · simp

-- Sketch: Match the signed edge's transport to the positive oriented arc;
-- reversing the endpoints and negating its amount preserves net inflow.
theorem edgeArc_route (f : Fin m → ℝ) (e : Fin m) :
    Route G TerminalVertex.position (edgeArc G f e) (edgeFlow f e) := by
  intro v
  rw [inflow_edgeFlow]
  by_cases h : 0 ≤ f e
  · rw [edgeArc, if_pos h]
    rfl
  · rw [edgeArc, if_neg h]
    simp only [Arc.demand, TerminalVertex.position]
    split_ifs <;> ring

-- Sketch: The terminal arc endpoints have identical original positions, so
-- their net demand vanishes and the zero vector routes it.
theorem sourceArc_route (s : Fin n → ℝ) (v : Fin n) :
    Route G TerminalVertex.position (sourceArc s v) (fun _ => 0) := by
  intro w
  simp [sourceArc, Arc.demand, TerminalVertex.position, Digraph.inflow]

-- Sketch: Both copies of the sink arc likewise have identical positions.
theorem sinkArc_route (t : Fin n → ℝ) (v : Fin n) :
    Route G TerminalVertex.position (sinkArc t v) (fun _ => 0) := by
  intro w
  simp [sinkArc, Arc.demand, TerminalVertex.position, Digraph.inflow]

-- Sketch: A pointwise relation between mapped lists lifts to a relation of
-- corresponding occurrences by induction on the original list.
private theorem forall₂_maps {I A B : Type*} (xs : List I) (f : I → A) (g : I → B)
    (R : A → B → Prop) (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih => exact .cons (h i) ih

-- Sketch: The total absolute load of a finite mapped witness list is its
-- corresponding finite sum.
theorem load_finRange_map {k : ℕ} (f : Fin k → (Fin m → ℝ)) (e : Fin m) :
    load ((List.finRange k).map f) e = ∑ i, |f i e| := by
  unfold load
  rw [List.map_map, finRange_map_sum]
  rfl

-- Sketch: Concatenate the singleton-edge and zero terminal routing witnesses;
-- on each original edge just its own singleton vector contributes load.
theorem rawArcs_routed (f : Fin m → ℝ) (s t : Fin n → ℝ) :
    Routed G TerminalVertex.position (fun e => |f e|) (rawArcs G f s t) := by
  let fs := (List.finRange m).map (edgeFlow f) ++ (List.finRange n).map (fun _ => (fun _ : Fin m => (0 : ℝ))) ++
    (List.finRange n).map (fun _ => (fun _ : Fin m => (0 : ℝ)))
  refine ⟨fs, ?_, ?_⟩
  · exact List.rel_append (List.rel_append
      (forall₂_maps _ _ _ _ (edgeArc_route G f)) (forall₂_maps _ _ _ _ (sourceArc_route G s)))
      (forall₂_maps _ _ _ _ (sinkArc_route G t))
  · intro e
    unfold fs
    simp only [load_append, load_finRange_map]
    simp only [edgeFlow, abs_ite, abs_zero, sum_ite_eq, Finset.mem_univ, if_true, sum_const_zero, add_zero]
    exact le_rfl

-- Sketch: Cleaning the embedded list can delete some ghost load and never adds load.
theorem initialArcs_routed (f : Fin m → ℝ) (s t : Fin n → ℝ) :
    Routed G TerminalVertex.position (fun e => |f e|) (initialArcs G f s t) :=
  Routed.clean G TerminalVertex.position (rawArcs_routed G f s t)

end BlockFlow.Gen.Shortcut

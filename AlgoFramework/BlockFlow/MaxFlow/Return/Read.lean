import BlockFlow.MaxFlow.Return.Run
import BlockFlow.MaxFlow.Pack.Spec
import BlockFlow.MaxFlow.Check.Lift
import BlockFlow.MaxFlow.Check.FlowValid

/-!
# Reading an answer in the original graph

Only the prefix indicated by the mark length is meaningful. An
original label is on the selected side exactly when it occurs there
with a nonzero mark. Isolated nonterminals need no output records.
-/

namespace BlockFlow.MaxFlow.Return

open Check

variable (P : Input)

/-- Interpret the sparse cut without referring to the compact graph. -/
def side (marks labels : List Nat) : Finset (Fin P.n) :=
  Finset.univ.filter fun v => ∃ i : Fin marks.length,
    marks.getD i.val 0 ≠ 0 ∧ labels.getD i.val 0 = v.val

/-- The raw answer fields have an interpretation even on rejection. -/
def answer (r : Output) : P.MaxFlowResult :=
  ⟨r.2.1, fun e => r.2.2.1.getD e.val 0, side P r.2.2.2.1 r.2.2.2.2⟩

-- Sketch: Each dense index names the label at the same dictionary
-- position. The mark test is precisely the test in the compact cut.
theorem side_eq (y : Candidate) (h : y.2.2.length = P.normalized.n) :
    side P y.2.2 (Pack.pack (graph P)).2 =
      P.liftSide (decode P.normalized y).cut := by
  ext v
  simp only [side, Finset.mem_filter, Finset.mem_univ, true_and, Input.liftSide,
    Finset.mem_image]
  constructor
  · rintro ⟨i, hm, hv⟩
    let j : Fin P.normalized.n := ⟨i.val, h ▸ i.isLt⟩
    refine ⟨j, (mem_side _ _ _).mpr hm, Fin.ext ?_⟩
    exact (Pack.pack_label P j).symm.trans hv
  · rintro ⟨j, hj, rfl⟩
    let i : Fin y.2.2.length := ⟨j.val, j.isLt.trans_eq h.symm⟩
    exact ⟨i, (mem_side _ _ _).mp hj, Pack.pack_label P j⟩

variable (y : Nat × List Nat)

/-- The proposed compact flow augmented by the computed residual side. -/
noncomputable def proposal : Candidate := (attach (graph P.normalized, y)).2

-- Sketch: Replace the computed graph by its canonical value before
-- observing the marked compact table and the two retained arrays.
theorem run_eq :
    run (graph P, y) = close ((check (graph P.normalized, proposal P y), proposal P y),
      graph P, (Pack.pack (graph P)).2) := by
  simp only [run, prepare, Pack.pack_graph]
  rfl

-- Sketch: A marked vertex is read at its own position. The mark length
-- equals the compact vertex count on every compact submission.
theorem proposal_length : (proposal P y).2.2.length = P.normalized.n :=
  ((net P.normalized y).explore_spec (net_valid P.normalized y)).1

-- Sketch: Every edge is visited in the final copy, and only replacement
-- positions are blanked.
theorem flow_eq (e : Fin P.m) :
    (answer P (run (graph P, y))).flow e =
      P.eraseLoops (decode P.normalized (proposal P y)).flow e := by
  rw [run_eq]
  simp only [answer, close, Pack.count_graph, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range, e.isLt, Option.map_some,
    Option.getD_some]
  simp only [restore, Pack.edge_graph, Input.eraseLoops, decode]

-- Sketch: Combine the restored edge readings and the dictionary
-- membership characterization without any acceptance hypothesis.
theorem answer_eq :
    answer P (run (graph P, y)) = P.liftPair (decode P.normalized (proposal P y)) := by
  have hf := funext (flow_eq P y)
  have hc : (answer P (run (graph P, y))).cut =
      P.liftSide (decode P.normalized (proposal P y)).cut := by
    rw [run_eq]
    exact side_eq P _ (proposal_length P y)
  exact congrArg₂ (fun f c => Input.MaxFlowResult.mk (proposal P y).1 f c) hf hc

end BlockFlow.MaxFlow.Return

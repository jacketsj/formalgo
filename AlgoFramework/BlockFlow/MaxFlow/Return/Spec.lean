import BlockFlow.MaxFlow.Return.Read

/-!
# Independent specification at the graph boundary

A proposal contains value and flows on the compact positive graph,
with the same edge numbering as the public graph. A success bit
certifies an integral maximum flow and an equal minimum cut for the
original input. Replacement loop values are never returned as flow.
-/

namespace BlockFlow.MaxFlow.Return

open Check

variable (P : Input) (y : Nat × List Nat)

/-- Return only certified answers. -/
def result (r : Output) : Option P.MaxFlowResult :=
  if r.1 = 1 then some (answer P r) else none

-- Sketch: The decision is the residual verifier on the compact graph.
theorem accepts :
    (run (graph P, y)).1 = 1 ↔
      y.2.length = P.m ∧ P.normalized.FlowSolved (readFlow P.normalized y) := by
  rw [run_eq]
  exact verify_iff P.normalized y

-- Sketch: The computed cut and flows are exactly the lift of an
-- accepted compact pair, so lift its common-value certificate.
theorem sound (h : (run (graph P, y)).1 = 1) :
    P.MaxFlowSolved (answer P (run (graph P, y))) := by
  rw [answer_eq]
  rw [run_eq] at h
  exact P.liftPair_solved ((check_iff P.normalized (proposal P y)).mp h).2

/-- Public output sizes, including the padding of the inverse table. -/
def Shape (r : Output) : Prop :=
  r.2.2.1.length = P.m ∧ r.2.2.2.1.length = P.activeVertices.card ∧
  r.2.2.2.2.length = 2 * P.m + 2

-- Sketch: The final copy fixes the flow length, the verifier fixes the
-- mark length and the inverse array has its original allocation size.
theorem shape : Shape P (run (graph P, y)) := by
  rw [run_eq]
  refine ⟨?_, proposal_length P y, ?_⟩
  · simp [close, Pack.count_graph]
  · change (Pack.table (graph P)).1.2.length = _
    rw [Pack.dictionary]
    simp only [Engine.Library.Radix.padded, List.length_append, List.length_ofFn,
      List.length_replicate]
    exact Nat.add_sub_of_le P.activeVertices_size

/-- Raw words, the compact acceptance criterion and the original
maximum-flow/minimum-cut postcondition. -/
def Valid (x : Claim) (r : Output) : Prop :=
  r = run x ∧ ∀ G : Input, x.1 = graph G →
    Shape G r ∧ (r.1 = 1 ↔ x.2.2.length = G.m ∧
      G.normalized.FlowSolved (readFlow G.normalized x.2)) ∧
    (r.1 = 1 → G.MaxFlowSolved (answer G r))

-- Sketch: Specialize to any public graph consistent with the input words.
theorem solves : plan.kernel.Solves Valid work := by
  refine (plan.solves ?_).bound plan_bound
  rintro ⟨g, z⟩
  refine ⟨rfl, ?_⟩
  intro G he
  change g = graph G at he
  subst g
  exact ⟨shape G z, accepts G z, sound G z⟩

end BlockFlow.MaxFlow.Return

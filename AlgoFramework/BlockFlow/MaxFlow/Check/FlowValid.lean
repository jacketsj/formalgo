import BlockFlow.MaxFlow.Check.Reachable
import BlockFlow.MaxFlow.Check.Verify
import BlockFlow.MaxFlow.Check.Retain

/-!
# From a candidate flow to verified cut marks

The verifier accepts exactly the correctly sized maximum flows with
the correct value. Even on rejection it returns the reachability
array for the given (possibly malformed) flow.
-/

namespace BlockFlow.MaxFlow.Check

variable (P : Input) (y : Nat × List Nat)

/-- The value and the public portion of the submitted edge table. -/
def readFlow : P.FlowResult := ⟨y.1, flow P y⟩

-- Sketch: The traversal produces bits, and mark_iff identifies
-- every nonzero entry with membership in the residual source side.
theorem canonical_marks :
    (net P y).explore =
      List.ofFn fun v => if v ∈ P.residualCut (flow P y) then 1 else 0 := by
  have h := (net P y).final_marks (net_valid P y)
  have hn : (net P y).explore.length = P.n := h.size
  apply List.ext_getElem
  · simp [hn]
  intro i hi hj
  let v : Fin P.n := ⟨i, hn ▸ hi⟩
  have hm := mark_iff P y v
  have hb : (net P y).explore.getD i 0 = 0 ∨ (net P y).explore.getD i 0 = 1 := by
    rw [h.read]
    split <;> simp
  simp only [List.getD_eq_getElem?_getD, v, List.getElem?_eq_getElem hi,
    Option.getD_some] at hb hm
  rw [List.getElem_ofFn]
  change _ = if v ∈ P.residualCut (flow P y) then 1 else 0
  split
  · next hmem => exact hb.resolve_left (hm.mpr hmem)
  · next hmem => exact not_ne_iff.mp (mt hm.mp hmem)

-- Sketch: Use the pointwise theorem for the cut field. Decoding the
-- two retained fields uses exactly the original flow table.
theorem decode_attach :
    decode P (attach (graph P, y)).2 = (readFlow P y).withCut P := by
  have he : (decode P (attach (graph P, y)).2).cut =
      P.residualCut (flow P y) := by
    ext v
    rw [mem_side]
    exact mark_iff P y v
  exact congrArg (fun c => Input.MaxFlowResult.mk y.1 (flow P y) c) he

-- Sketch: The mark length is automatic. The old verifier accepts
-- exactly solved pairs, and adjoining the residual cut to an optimum
-- always gives such a pair.
theorem verify_iff :
    (verify (graph P, y)).1 = 1 ↔ y.2.length = P.m ∧ P.FlowSolved (readFlow P y) := by
  change check (graph P, (attach (graph P, y)).2) = 1 ↔ _
  rw [check_iff, decode_attach]
  have hn : (attach (graph P, y)).2.2.2.length = P.n :=
    ((net P y).explore_spec (net_valid P y)).1
  exact ⟨fun h => ⟨h.1.1, h.2.1, h.2.2.1⟩,
    fun h => ⟨⟨h.1, hn⟩, Input.FlowResult.withCut_solved P h.2⟩⟩

/-- Independent graph semantics, including the returned side on failure. -/
def FlowValid (x : Claim) (r : Nat × List Nat) : Prop :=
  r = verify x ∧ ∀ G : Input, x.1 = graph G →
    (r.1 = 1 ↔ x.2.2.length = G.m ∧ G.FlowSolved (readFlow G x.2)) ∧
    decode G (x.2.1, x.2.2, r.2) = (readFlow G x.2).withCut G

-- Sketch: Specialize the graph semantics to any matching input.
theorem verify_correct (x : Claim) : FlowValid x (verify x) := by
  obtain ⟨g, z⟩ := x
  refine ⟨rfl, ?_⟩
  intro G he
  change g = graph G at he
  subst g
  exact ⟨verify_iff G z, decode_attach G z⟩

-- Sketch: The two passes share the same row counts.
theorem verify_solves : verifyPlan.kernel.Solves FlowValid verifyWork :=
  (verifyPlan.solves verify_correct).bound fun x => (verifyPlan_exact x).le

end BlockFlow.MaxFlow.Check

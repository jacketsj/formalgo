import BlockFlow.MaxFlow.Positive
import BlockFlow.MaxFlow.Packing
import BlockFlow.MaxFlow.MaxFlowLaw

/-!
# L7: normalizing arbitrary maximum-flow inputs

The solver needs positive capacities and a vertex count controlled
by the edge count. Keep both terminals, renumber the endpoints and
replace zero-capacity arcs by unit loops. Use the original residual
graph to certify the recovered flow by a minimum cut.
-/

namespace BlockFlow.MaxFlow.Input

variable (P : Input)

/-- A positive instance with the original edge indexing and only
the active vertex labels. -/
noncomputable def normalized : Input := (P.packed P.numbering).positive

-- Sketch: All replacement arcs have capacity one.
theorem normalized_positive (e : Fin P.m) : 0 < P.normalized.cap e :=
  (P.packed P.numbering).positive_cap e

-- Sketch: Count at most two endpoints per edge and two terminals.
theorem normalized_size : P.normalized.n ≤ 2 * P.m + 2 := P.activeVertices_size

-- Sketch: Retained capacities are unchanged. Replacements only
-- raise the maximum when the original graph had no positive edges.
theorem normalized_capMax : P.normalized.capMax ≤ max 1 P.capMax := by
  unfold capMax
  refine Finset.sup_le ?_
  intro e he
  exact max_le_max le_rfl (P.cap_le_capMax e)

/-- Recover the flow in the input indexing and extract a cut there.
This permits an implicit source side on isolated vertices. -/
noncomputable def recover (out : P.normalized.FlowResult) : P.MaxFlowResult :=
  let f := (P.packed P.numbering).eraseLoops out.flow
  FlowResult.withCut P ⟨out.value, f⟩

-- Sketch: Each transformation preserves optimality and the sink
-- inflow. Residual reachability on the original graph supplies
-- the matching cut capacity.
theorem recover_solved {out : P.normalized.FlowResult} (ho : P.normalized.FlowSolved out) :
    P.MaxFlowSolved (P.recover out) := by
  let Q := P.packed P.numbering
  let f := Q.eraseLoops out.flow
  have hm : Q.IsMaxFlow f := Q.erase_max ho.1
  have hv : Q.value f = Q.positive.value out.flow := (Q.positive_inflow out.flow Q.t).symm
  have hs : P.FlowSolved ⟨out.value, f⟩ :=
    ⟨P.packed_max P.numbering hm, (P.packed_value P.numbering f).symm.trans (hv.trans ho.2)⟩
  exact FlowResult.withCut_solved P hs

-- Sketch: The scale dominates the edge-count base, including when
-- m=0. This transfers the error bound to the original instance.
theorem normalized_scale_lower :
    (P.m : ℝ) + 1 ≤ P.normalized.decisionScale := by
  let Q := P.normalized
  have h1 : 1 ≤ (Q.n : ℝ) + Q.m + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) Q.n, Nat.cast_nonneg (α := ℝ) Q.m]
  have h2 : 1 ≤ (Q.capMax : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) Q.capMax]
  have h3 : (Q.m : ℝ) + 1 ≤ (Q.n : ℝ) + Q.m + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) Q.n]
  refine h3.trans ?_
  apply le_trans (le_self_pow₀ h1 (by decide : (3 : ℕ) ≠ 0))
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 16)).trans
    (le_mul_of_one_le_right (by positivity) h2)

end BlockFlow.MaxFlow.Input

import BlockFlow.MaxFlow.Integral
import BlockFlow.Gen.Curvature
import BlockFlow.Gen.AffineCenter

/-!
# L7: linear IPM hypotheses of the decision reduction

The F1 reduction adds the two terminal stars and bypass pair; it is
connected even when the original graph is disconnected. Every edge
has its own group/block. Its cost is a nonnegative linear form with
unit cost on auxiliary edges and zero cost elsewhere.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Gen.Curvature BlockFlow.Gen.AffineCenter

variable (P : Input)

/-- Gradient of the reduced decision objective. -/
def decisionWeight (e : Fin (P.m + (2 * P.n + 2))) : ℝ :=
  if P.m ≤ e.val then 1 else 0

/-- The reduced total cost is the linear form with decisionWeight. -/
-- Sketch: Expand the total cost and the edge-wise reduced cost.
theorem reduced_totalCost_eq (F : ℕ) (hcap : ∀ e, 0 < P.cap e) :
    (P.reduced F hcap).totalCost = fun z => ∑ e, P.decisionWeight e * z e := by
  funext z
  unfold BlockInstance.totalCost
  apply Finset.sum_congr rfl
  intro e _
  change P.redCost e z = P.decisionWeight e * z e
  unfold redCost decisionWeight
  split_ifs <;> simp

/-- The reduced objective satisfies the curvature assumption at L=1. -/
-- Sketch: Apply the linear cost curvature lemma with 0/1 weights.
theorem reduced_curvature (F : ℕ) (hcap : ∀ e, 0 < P.cap e) :
    CurvatureBound 1 (P.reduced F hcap).totalCost := by
  rw [P.reduced_totalCost_eq F hcap]
  apply linear_cost_curvatureBound
  intro e
  unfold decisionWeight
  split_ifs <;> norm_num

/-- The gradient is constant at every point. -/
-- Sketch: The total cost is the continuous linear map dotCLM w.
-- Its derivative is itself; evaluate on the coordinate basis.
theorem reduced_costGrad (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (z : Fin (P.m + (2 * P.n + 2)) → ℝ) :
    costGrad (P.reduced F hcap).totalCost z = P.decisionWeight := by
  have heq : (P.reduced F hcap).totalCost = dotCLM P.decisionWeight := by
    rw [P.reduced_totalCost_eq F hcap]
    funext z
    rw [dotCLM_apply]
  funext e
  unfold costGrad
  rw [heq]
  change (fderiv ℝ (dotCLM P.decisionWeight) z) (Pi.single (e : Fin (P.m + (2 * P.n + 2))) 1) = _
  rw [(dotCLM P.decisionWeight).hasFDerivAt.fderiv, dotCLM_apply]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- The block numbering of the reduced instance is bijective. -/
-- Sketch: Every group forms a singleton block, numbered by its edge index.
theorem reduced_block_bijective (F : ℕ) (hcap : ∀ e, 0 < P.cap e) :
    Function.Bijective (P.reduced F hcap).block := Function.bijective_id

/-- The reduced edge count is positive even if the original graph is empty. -/
-- Sketch: The bypass pair already contributes two.
theorem reduced_edges_pos (F : ℕ) (hcap : ∀ e, 0 < P.cap e) :
    1 ≤ ((P.reduced F hcap).m : ℝ) := by
  change 1 ≤ ((P.m + (2 * P.n + 2) : ℕ) : ℝ)
  exact_mod_cast (show 1 ≤ P.m + (2 * P.n + 2) by omega)

/-- Every vertex is adjacent to the source in the reduced undirected graph. -/
-- Sketch: Use the auxiliary edge from the source to that vertex.
theorem redGraph_adj_source (v : Fin P.n) : P.redGraph.Adj P.s v := by
  refine ⟨Fin.natAdd P.m (⟨v.val, by omega⟩ : Fin (2 * P.n + 2)), Or.inl ?_⟩
  constructor
  · change Fin.addCases P.G.tail P.auxTail
      (Fin.natAdd P.m (⟨v.val, by omega⟩ : Fin (2 * P.n + 2))) = P.s
    rw [Fin.addCases_right, aux_tail_A]
  · change Fin.addCases P.G.head P.auxHead
      (Fin.natAdd P.m (⟨v.val, by omega⟩ : Fin (2 * P.n + 2))) = v
    rw [Fin.addCases_right, aux_head_A]

/-- The two terminal stars make the decision graph connected. -/
-- Sketch: Every vertex connects to the source, and adjacency is symmetric.
theorem redGraph_connected : P.redGraph.Connected := by
  intro u v
  have hu : P.redGraph.Adj u P.s := by
    obtain ⟨e, he⟩ := P.redGraph_adj_source u
    exact ⟨e, he.symm⟩
  exact (Relation.ReflTransGen.single hu).trans
    (Relation.ReflTransGen.single (P.redGraph_adj_source v))

/-- The integer upper bound agrees with the reduced instance upper bound. -/
-- Sketch: Both use the input capacities on original edges and Ubig
-- on auxiliary edges.
theorem reduced_upper_int (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (e : Fin (P.m + (2 * P.n + 2))) :
    (P.reduced F hcap).upper e = (P.redHi F e : ℝ) := by
  refine Fin.addCases ?_ ?_ e <;> intro i <;> simp [reduced, redHi]

/-- The integer demand agrees with the real reduced demand. -/
-- Sketch: Expand the source, sink, and nonterminal cases.
theorem reduced_demand_int (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (v : Fin P.n) :
    (P.reduced F hcap).demand v = (P.demandInt F v : ℝ) := by
  change P.demandOf F v = (P.demandInt F v : ℝ)
  unfold demandOf demandInt
  split_ifs <;> simp_all

end BlockFlow.MaxFlow.Input

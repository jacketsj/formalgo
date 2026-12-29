import BlockFlow.Approx.Level.Params
import BlockFlow.Approx.Repair.Cancel
import BlockFlow.Approx.Repair.Degree

/-!
# Routing certificate of a completed clustering subtree

LRW §5.4, Claims on property (algo-3). A subtree with remaining depth k
routes the final partition's internal boundary degrees to sinks bounded by
kη times the sum of its parent weighting and this final boundary degree,
with congestion kK inside the parent. The depth-zero/constant-cell case is
trivial. At the root the outer boundary vanishes; the term charging the
new partition degree in the sink budget is canceled by rescaling and
pruning (`Repair.cancel_sink_budget`).
-/

namespace BlockFlow.Approx.Level

open BlockFlow BlockFlow.Approx.Repair Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Degree of the output partition Q in the induced graph on A. -/
noncomputable def partitionDegree (G : Digraph n m) (c : Fin m → ℝ)
    (A : Finset (Fin n)) (Q : Fin n → ℕ) (v : Fin n) : ℝ :=
  degIn G (indCap G c A) (CrossP G Q) v

/-- Bottom-up routing certificate for a completed subtree on A with remaining depth k. -/
def RoutesPartition (p : Params G c) (A : Finset (Fin n)) (k : ℕ) (Q : Fin n → ℕ) : Prop :=
  ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧
    t v ≤ (k : ℝ) * p.η * (dW G c p.top A v + partitionDegree G c A Q v)) ∧
    Routable G (indCap G c A) (fun v => t v - partitionDegree G c A Q v) ((k : ℝ) * p.K)

-- Sketch: All contributing induced capacities are nonnegative.
theorem partitionDegree_nonneg (hc : ∀ e, 0 ≤ c e) (A : Finset (Fin n))
    (Q : Fin n → ℕ) (v : Fin n) : 0 ≤ partitionDegree G c A Q v := by
  unfold partitionDegree degIn
  exact Finset.sum_nonneg (fun e _ => cmg_indCap_nonneg G c hc A e)

-- Sketch: An incident edge of a vertex outside A has zero induced capacity.
theorem partitionDegree_outside (A : Finset (Fin n)) (Q : Fin n → ℕ)
    {v : Fin n} (hv : v ∉ A) : partitionDegree G c A Q v = 0 := by
  unfold partitionDegree degIn
  apply Finset.sum_eq_zero
  intro e he
  have hinc := (Finset.mem_filter.mp he).2.2
  have hnot : ¬ (G.tail e ∈ A ∧ G.head e ∈ A) := by
    intro ha
    rcases hinc with ⟨ht, _⟩ | ⟨hh, _⟩
    · exact hv (ht ▸ ha.1)
    · exact hv (hh ▸ ha.2)
  simp [indCap, hnot]

-- Sketch: A constant label has no internal partition boundary edges.
theorem partitionDegree_const (A : Finset (Fin n)) (q : ℕ) (v : Fin n) :
    partitionDegree G c A (fun _ => q) v = 0 := by
  simp [partitionDegree, degIn, CrossP]

-- Sketch: A completed leaf (constant label) has no partition-boundary demand.
-- Zero flow and zero sinks meet its bound for every remaining depth k.
theorem routes_leaf (p : Params G c) (A : Finset (Fin n)) (k q : ℕ) :
    RoutesPartition p A k (fun _ => q) := by
  refine ⟨fun _ => 0, ?_, fun _ => 0, ?_, ?_⟩
  · intro v
    rw [partitionDegree_const, add_zero]
    exact ⟨le_rfl, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p.η_pos.le)
      (x4e_dW_nonneg G c p.pos p.top A v)⟩
  · intro v
    simp [partitionDegree_const, Digraph.inflow]
  · intro e
    simp only [abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p.K_pos.le)
      (cmg_indCap_nonneg G c (fun e => (p.pos e).le) A e)

-- Sketch: Every edge has both endpoints inside univ; its induced capacity is its capacity.
theorem indCap_univ (G : Digraph n m) (c : Fin m → ℝ) : indCap G c univ = c := by
  funext e
  simp [indCap]

-- Sketch: At the root there are no parent-boundary edges, so its weighting is exactly
-- the top partition degree.
theorem dW_univ (G : Digraph n m) (c : Fin m → ℝ) (P : Fin n → ℕ) (v : Fin n) :
    dW G c P univ v = degIn G c (CrossP G P) v := by
  classical
  unfold dW degIn
  simp [CrossS, Digraph.Crosses]

-- Sketch: The root's internal partition degree is the original-graph partition degree.
theorem partitionDegree_univ (G : Digraph n m) (c : Fin m → ℝ) (Q : Fin n → ℕ) (v : Fin n) :
    partitionDegree G c univ Q v = degIn G c (CrossP G Q) v := by
  unfold partitionDegree
  rw [indCap_univ]

-- Sketch: The root certificate routes new degrees to sinks bounded by Dη(s+dTop).
-- Since Dη≤1/4, `cancel_sink_budget` gives sinks ≤(Dη/(1−Dη))dTop ≤ dTop/2
-- and congestion ≤ DK/(1−Dη) ≤ 2DK. This is the hierarchy's routing condition.
theorem routes_root (p : Params G c) (Q : Fin n → ℕ)
    (hr : RoutesPartition p univ p.depth Q) :
    ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ degIn G c (CrossP G p.top) v / 2) ∧
      Routable G c (fun v => t v - degIn G c (CrossP G Q) v) (2 * p.depth * p.K) := by
  let η := (p.depth : ℝ) * p.η
  let κ := (p.depth : ℝ) * p.K
  let s := degIn G c (CrossP G Q)
  let d := degIn G c (CrossP G p.top)
  have hη0 : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) p.η_pos.le
  have hη : η ≤ 1 / 4 := p.depth_sink
  have hη1 : η < 1 := by linarith
  have hκ : 0 ≤ κ := mul_nonneg (Nat.cast_nonneg _) p.K_pos.le
  have hs : ∀ v, 0 ≤ s v := x4e_degIn_nonneg G c p.pos (CrossP G Q)
  have hd : ∀ v, 0 ≤ d v := x4e_degIn_nonneg G c p.pos (CrossP G p.top)
  obtain ⟨t, ht, hroute⟩ := hr
  have hr' : ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ η * (s v + d v)) ∧
      Routable G c (fun v => t v - s v) κ := by
    refine ⟨t, ?_, ?_⟩
    · intro v
      have hb := ht v
      rw [dW_univ, partitionDegree_univ] at hb
      change 0 ≤ t v ∧ t v ≤ η * (d v + s v) at hb
      simpa only [add_comm (d v) (s v)] using hb
    · simpa only [indCap_univ, partitionDegree_univ, s, κ] using hroute
  obtain ⟨t', ht', hflow⟩ := cancel_sink_budget G c hs hd hκ hη0 hη1 hr'
  have hden : 0 < 1 - η := by linarith
  have hfactor : η / (1 - η) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    linarith
  have hcost : κ / (1 - η) ≤ 2 * κ := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hκ (show 0 ≤ 1 - 2 * η by linarith)]
  refine ⟨t', ?_, ?_⟩
  · intro v
    refine ⟨(ht' v).1, (ht' v).2.trans ?_⟩
    exact (mul_le_mul_of_nonneg_right hfactor (hd v)).trans (le_of_eq (by unfold d; ring))
  · obtain ⟨f, hfdiv, hfedge⟩ := hflow
    refine ⟨f, hfdiv, fun e => (hfedge e).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (p.pos e).le
    exact hcost.trans (le_of_eq (by unfold κ; ring))

end BlockFlow.Approx.Level

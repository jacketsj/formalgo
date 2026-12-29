import BlockFlow.Approx.Repair.Setting
import BlockFlow.Approx.CMGUnionCert

/-!
# Routing both sides of a newly created boundary (D22)

LRW §5.4, Claim `flow-recursion-depth-d`. From a routing of the surviving
side of an induced cut into bounded sinks, obtain routing of the entire
boundary degree, counted at both endpoints of every cut edge. First send
one unit of capacity from the removed side across every cut edge, then
add twice the supplied routing. This works for the D19 accumulated
certificate on a balanced cut, and for the D22 repair flow when emitting
a mixing cluster. Paths may traverse the removed side in both cases;
the two congestion bounds therefore add.
-/

namespace BlockFlow.Approx.Repair

open BlockFlow Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- Degree in the newly created internal boundary of the split of A into U and A ∖ U. -/
noncomputable def splitDegree (A U : Finset (Fin n)) (v : Fin n) : ℝ :=
  degIn G (indCap G c A) (CrossS G U) v

-- Sketch: Every included capacity is nonnegative.
theorem splitDegree_nonneg (hc : ∀ e, 0 ≤ c e) (A U : Finset (Fin n)) (v : Fin n) :
    0 ≤ splitDegree G c A U v := by
  unfold splitDegree degIn
  exact Finset.sum_nonneg (fun e _ => cmg_indCap_nonneg G c hc A e)

-- Sketch: An edge incident to a vertex outside A has zero induced capacity.
theorem splitDegree_outside (A U : Finset (Fin n)) {v : Fin n} (hv : v ∉ A) :
    splitDegree G c A U v = 0 := by
  unfold splitDegree degIn
  apply Finset.sum_eq_zero
  intro e he
  have hinc := (Finset.mem_filter.mp he).2.2
  have hnot : ¬ (G.tail e ∈ A ∧ G.head e ∈ A) := by
    intro ha
    rcases hinc with ⟨ht, _⟩ | ⟨hh, _⟩
    · exact hv (ht ▸ ha.1)
    · exact hv (hh ▸ ha.2)
  simp [indCap, hnot]

-- Sketch: On the side outside U, each incident cut edge is counted once by both
-- definitions. On U the outer degree is zero, and outside A the split degree is zero.
theorem outer_eq_splitDegree (A U : Finset (Fin n)) (v : Fin n) :
    outer G c A U v = if v ∈ U then 0 else splitDegree G c A U v := by
  classical
  by_cases hvU : v ∈ U
  · have hn : v ∉ A \ U := by simp [hvU]
    unfold outer
    rw [if_neg hn, if_pos hvU]
  · rw [if_neg hvU]
    by_cases hvA : v ∈ A
    · have hv : v ∈ A \ U := Finset.mem_sdiff.mpr ⟨hvA, hvU⟩
      unfold outer
      rw [if_pos hv]
      unfold splitDegree degIn capTo
      simp_rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      unfold CrossS Digraph.Crosses
      by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
        simp [ht, hh, hvU]
    · have hn : v ∉ A \ U := by simp [hvA]
      unfold outer
      rw [if_neg hn, splitDegree_outside G c A U hvA]

/-- Cross each induced boundary edge from U toward its complement, at full capacity. -/
noncomputable def splitFlow (A U : Finset (Fin n)) (e : Fin m) : ℝ :=
  if G.tail e ∈ U ∧ G.head e ∉ U then indCap G c A e
  else if G.head e ∈ U ∧ G.tail e ∉ U then -(indCap G c A e) else 0

-- Sketch: A split-flow value is either the induced capacity, its negative, or zero.
theorem splitFlow_bound (hc : ∀ e, 0 ≤ c e) (A U : Finset (Fin n)) (e : Fin m) :
    |splitFlow G c A U e| ≤ indCap G c A e := by
  have hce := cmg_indCap_nonneg G c hc A e
  unfold splitFlow
  split_ifs <;> simp [abs_of_nonneg hce, hce]

-- Sketch: On U all its incident cut edges leave, while outside U all such edges enter.
-- Summing their signed full-capacity flow gives ±splitDegree. Use the outer-degree
-- identity to write both cases as 2·outer−splitDegree.
theorem splitFlow_inflow (A U : Finset (Fin n)) (v : Fin n) :
    G.inflow (splitFlow G c A U) v = 2 * outer G c A U v - splitDegree G c A U v := by
  classical
  have hin : G.inflow (splitFlow G c A U) v =
      if v ∈ U then -splitDegree G c A U v else splitDegree G c A U v := by
    unfold Digraph.inflow splitDegree degIn
    simp_rw [Finset.sum_filter]
    by_cases hvU : v ∈ U
    · rw [if_pos hvU, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      unfold splitFlow CrossS Digraph.Crosses
      by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
        simp [ht, hh, hvU]
      all_goals (split_ifs; all_goals simp)
    · rw [if_neg hvU]
      apply Finset.sum_congr rfl
      intro e _
      unfold splitFlow CrossS Digraph.Crosses
      by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
        simp [ht, hh, hvU]
      all_goals (split_ifs; all_goals simp)
  rw [hin, outer_eq_splitDegree]
  split_ifs <;> ring

-- Sketch: Add the unit split-edge flow of divergence 2·outer−splitDegree to twice
-- the supplied routing of divergence t−outer. The result has divergence 2t−splitDegree,
-- twice the sink bound, and congestion at most 1+2κ.
theorem split_routing_of_outer (hc : ∀ e, 0 ≤ c e) {A U : Finset (Fin n)}
    {d : Fin n → ℝ} {κ : ℝ}
    (hr : ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ d v) ∧
      Routable G (indCap G c A) (fun v => t v - outer G c A U v) κ) :
    ∃ snk : Fin n → ℝ, (∀ v, 0 ≤ snk v ∧ snk v ≤ 2 * d v) ∧
      Routable G (indCap G c A) (fun v => snk v - splitDegree G c A U v) (1 + 2 * κ) := by
  obtain ⟨t, ht, g, hg, hgb⟩ := hr
  refine ⟨fun v => 2 * t v, fun v => ⟨mul_nonneg (by norm_num) (ht v).1,
    mul_le_mul_of_nonneg_left (ht v).2 (by norm_num)⟩, splitFlow G c A U + (2 : ℝ) • g, ?_, ?_⟩
  · intro v
    rw [G.inflow_add, G.inflow_smul, splitFlow_inflow, hg]
    ring
  · intro e
    calc
      _ ≤ |splitFlow G c A U e| + |(2 : ℝ) * g e| := abs_add_le _ _
      _ = |splitFlow G c A U e| + 2 * |g e| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ indCap G c A e + 2 * (κ * indCap G c A e) :=
        add_le_add (splitFlow_bound G c hc A U e) (mul_le_mul_of_nonneg_left (hgb e) (by norm_num))
      _ = _ := by ring

-- Sketch: Use the D22 outer routing, whose sinks are restricted to surviving vertices,
-- and substitute κ=2 and the 24φd sink weighting into `split_routing_of_outer`.
theorem repair_split_routing (hc : ∀ e, 0 ≤ c e) {P : Fin n → ℕ} {A U : Finset (Fin n)}
    {φ : ℝ} (hr : Routing G c P A U φ) :
    ∃ snk : Fin n → ℝ, (∀ v, 0 ≤ snk v ∧
      snk v ≤ (if v ∈ A \ U then 48 * φ * dW G c P A v else 0)) ∧
      Routable G (indCap G c A) (fun v => snk v - splitDegree G c A U v) 5 := by
  obtain ⟨t, ht, hroute⟩ := split_routing_of_outer G c hc hr
  refine ⟨t, ?_, by convert hroute using 1; norm_num⟩
  intro v
  refine ⟨(ht v).1, ?_⟩
  apply (ht v).2.trans
  by_cases hv : v ∈ A \ U
  · simp only [if_pos hv]
    ring_nf
    exact le_rfl
  · simp only [if_neg hv, mul_zero, le_refl]

-- Sketch: The D19 certificate for a balanced cut routes all of the outer side by taking
-- Z=A∖R. Its rate 26φT and congestion 2T become 52φT and 4T+1 after sending both sides.
theorem cmg_split_routing (hc : ∀ e, 0 ≤ c e) {P : Fin n → ℕ} {A R : Finset (Fin n)}
    {φ : ℝ} (T : ℕ)
    (hr : CMGBoundaryCert G c A R (dW G c P A) (26 * φ * T) (2 * T)) :
    ∃ snk : Fin n → ℝ, (∀ v, 0 ≤ snk v ∧ snk v ≤ 52 * φ * T * dW G c P A v) ∧
      Routable G (indCap G c A) (fun v => snk v - splitDegree G c A R v) (4 * T + 1) := by
  obtain ⟨t, ht, hroute⟩ := split_routing_of_outer G c hc (hr (A \ R) (Finset.Subset.refl _))
  refine ⟨t, ?_, by convert hroute using 1; ring⟩
  intro v
  exact ⟨(ht v).1, (ht v).2.trans (le_of_eq (by ring))⟩

end BlockFlow.Approx.Repair

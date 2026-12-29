import BlockFlow.Approx.Level.RoutingBasic
import BlockFlow.Approx.Level.Split
import BlockFlow.Approx.Level.Join
import BlockFlow.Approx.Level.Combine

/-!
# Bottom-up routing across a clustering split

LRW §5.4, Claims 5.14–5.16. The final internal partition boundary of a
parent is the disjoint union of its two children's internal partition
boundaries and the new split boundary. The sibling flows can share the
same congestion budget since they use disjoint induced graphs. Add the
new split routing, and charge the child sink bounds to the parent
weighting plus the final partition degree. This proves the output
certificate by one inductive step, independently of how the recursion
traverses the children.
-/

namespace BlockFlow.Approx.Level

open BlockFlow BlockFlow.Approx.Repair Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

-- Sketch: On an edge wholly inside the parent, if both endpoints lie in U then
-- join equality is left equality; if both are outside U then it is right equality;
-- if the endpoints lie on opposite sides then join labels differ. Outside the
-- parent all three induced capacities are zero. Sum the edgewise equality at v.
theorem partitionDegree_join (G : Digraph n m) (c : Fin m → ℝ) {A U : Finset (Fin n)}
    (hUA : U ⊆ A) (l r : Fin n → ℕ) (v : Fin n) :
    partitionDegree G c A (join U l r) v =
      partitionDegree G c U l v + partitionDegree G c (A \ U) r v + splitDegree G c A U v := by
  classical
  unfold partitionDegree splitDegree degIn
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hA : G.tail e ∈ A ∧ G.head e ∈ A
  · by_cases ht : G.tail e ∈ U <;> by_cases hh : G.head e ∈ U <;>
      simp [indCap, CrossP, CrossS, Digraph.Crosses, join_eq, hA.1, hA.2, ht, hh]
  · have hU : ¬ (G.tail e ∈ U ∧ G.head e ∈ U) := fun h => hA ⟨hUA h.1, hUA h.2⟩
    have hV : ¬ (G.tail e ∈ A \ U ∧ G.head e ∈ A \ U) := fun h =>
      hA ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2).1⟩
    simp only [indCap, if_neg hA, if_neg hU, if_neg hV, ite_self, add_zero]

-- Sketch: The two child weightings have disjoint supports. At each vertex in one
-- child its weighting is bounded by the parent weighting plus one split degree.
-- At a vertex outside the parent both child weights vanish.
private theorem child_weight_sum_le (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 ≤ c e) (P : Fin n → ℕ) {A U : Finset (Fin n)} (hUA : U ⊆ A) (v : Fin n) :
    dW G c P U v + dW G c P (A \ U) v ≤ dW G c P A v + splitDegree G c A U v := by
  by_cases hvU : v ∈ U
  · have hV : v ∉ A \ U := by simp [hvU]
    have hz : dW G c P (A \ U) v = 0 := by simp [dW, hvU]
    rw [hz, add_zero]
    have h := child_weight_le G c hc P hUA (Or.inl rfl : U = U ∨ U = A \ U) v
    rwa [if_pos hvU] at h
  · by_cases hvA : v ∈ A
    · have hvV : v ∈ A \ U := Finset.mem_sdiff.mpr ⟨hvA, hvU⟩
      have hz : dW G c P U v = 0 := by simp [dW, hvU]
      rw [hz, zero_add]
      have h := child_weight_le G c hc P hUA (Or.inr rfl : A \ U = U ∨ A \ U = A \ U) v
      rwa [if_pos hvV] at h
    · have hzU : dW G c P U v = 0 := by simp [dW, hvU]
      have hzV : dW G c P (A \ U) v = 0 := by simp [dW, hvA]
      have hzA : dW G c P A v = 0 := by simp [dW, hvA]
      rw [hzU, hzV, hzA, splitDegree_outside G c A U hvA]

-- Sketch: The child sink budgets sum to at most kη times the parent weighting plus
-- final partition degree, by the pointwise degree identity and child weight bound.
-- The new split sinks are at most η times the parent weighting and cost one extra
-- K in congestion. Combine sibling routings with `route_siblings`, add the split
-- routing, and use `partitionDegree_join` to identify the resulting demand.
theorem routes_join (p : Params G c) {A : Finset (Fin n)} {s : Split n}
    (h : Split.Valid p A s) (k : ℕ) {l r : Fin n → ℕ}
    (hl : RoutesPartition p s.U k l) (hr : RoutesPartition p (A \ s.U) k r) :
    RoutesPartition p A (k + 1) (join s.U l r) := by
  obtain ⟨tL, htL, hL⟩ := hl
  obtain ⟨tR, htR, hR⟩ := hr
  obtain ⟨tS, htS, hS⟩ := h.routing
  let U := s.U
  let V := A \ U
  let Q := join U l r
  let d := dW G c p.top A
  let dL := dW G c p.top U
  let dR := dW G c p.top V
  let sL := partitionDegree G c U l
  let sR := partitionDegree G c V r
  let sA := partitionDegree G c A Q
  let sd := splitDegree G c A U
  let cap := indCap G c A
  let t : Fin n → ℝ := fun v => tL v + tR v + tS v
  have hc : ∀ e, 0 ≤ c e := fun e => (p.pos e).le
  have hη : 0 ≤ p.η := p.η_pos.le
  have hkη : 0 ≤ (k : ℝ) * p.η := mul_nonneg (Nat.cast_nonneg _) hη
  have hkK : 0 ≤ (k : ℝ) * p.K := mul_nonneg (Nat.cast_nonneg _) p.K_pos.le
  have hdeg : ∀ v, sA v = sL v + sR v + sd v :=
    partitionDegree_join G c h.subset l r
  have hchild : ∀ v, dL v + dR v ≤ d v + sd v :=
    child_weight_sum_le G c hc p.top h.subset
  have hbound : ∀ v, t v ≤ ((k + 1 : ℕ) : ℝ) * p.η * (d v + sA v) := by
    intro v
    have hSL : tL v ≤ (k : ℝ) * p.η * (dL v + sL v) := (htL v).2
    have hSR : tR v ≤ (k : ℝ) * p.η * (dR v + sR v) := (htR v).2
    have hSS : tS v ≤ p.η * d v := (htS v).2
    have hsum : (dL v + sL v) + (dR v + sR v) ≤ d v + sA v := by
      linarith only [hdeg v, hchild v]
    have hsumη := mul_le_mul_of_nonneg_left hsum hkη
    have hs0 : 0 ≤ sA v := partitionDegree_nonneg hc A Q v
    calc
      t v ≤ (k : ℝ) * p.η * (dL v + sL v) + (k : ℝ) * p.η * (dR v + sR v) + p.η * d v :=
        add_le_add (add_le_add hSL hSR) hSS
      _ ≤ (k : ℝ) * p.η * (d v + sA v) + p.η * d v := by
        rw [← mul_add]
        exact add_le_add_left hsumη _
      _ ≤ _ := by
        push_cast
        nlinarith [mul_nonneg hη hs0]
  have hLR : Routable G cap (fun v => (tL v - sL v) + (tR v - sR v)) ((k : ℝ) * p.K) :=
    route_siblings G c hc h.subset hkK hL hR
  have htot := route_add G cap hLR hS
  have hcong : (k : ℝ) * p.K + p.K = ((k + 1 : ℕ) : ℝ) * p.K := by push_cast; ring
  rw [hcong] at htot
  refine ⟨t, fun v => ⟨add_nonneg (add_nonneg (htL v).1 (htR v).1) (htS v).1, hbound v⟩, ?_⟩
  apply route_congr G cap _ htot
  intro v
  change ((tL v - sL v) + (tR v - sR v)) + (tS v - sd v) = t v - sA v
  rw [hdeg]
  unfold t
  ring

end BlockFlow.Approx.Level

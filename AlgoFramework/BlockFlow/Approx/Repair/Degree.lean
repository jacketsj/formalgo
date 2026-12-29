import BlockFlow.Approx.Repair.Boundary

/-!
# Degree bounds for the two children of a clustering split

LRW §5.4, Claims `recursive-d` and `flow-recursion-depth-d`.
Every child boundary edge either lies on the parent's old exterior or is
in the new induced split boundary. This pointwise inclusion bounds both
the source weighting in Diamond and the child weighting used by mixing.
The parent weight itself is bounded by the top partition degree plus
its exterior degree.
-/

namespace BlockFlow.Approx.Repair

open BlockFlow Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- The source weighting of Diamond on a recursive instance. -/
noncomputable def exterior (A : Finset (Fin n)) (v : Fin n) : ℝ :=
  if v ∈ A then capTo G c (univ \ A) v else 0

-- Sketch: The sum over exterior crossing edges has nonnegative capacities.
theorem exterior_nonneg (hc : ∀ e, 0 ≤ c e) (A : Finset (Fin n)) (v : Fin n) :
    0 ≤ exterior G c A v := by
  unfold exterior
  split_ifs
  · exact cmg_capTo_nonneg G c hc _ _
  · exact le_rfl

-- Sketch: For a vertex inside A, an edge goes to its exterior iff the edge crosses A
-- and is incident to the vertex. Neither expression counts loops.
theorem exterior_eq_degree (A : Finset (Fin n)) (v : Fin n) :
    exterior G c A v = if v ∈ A then degIn G c (CrossS G A) v else 0 := by
  classical
  by_cases hv : v ∈ A
  · unfold exterior
    rw [if_pos hv, if_pos hv]
    unfold capTo degIn
    simp_rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    unfold CrossS Digraph.Crosses
    by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;> simp [ht, hh, hv]
  · simp [exterior, hv]

-- Sketch: In the induced graph on A, either child cut crosses exactly the edges of U.
-- A child-cut edge that is not wholly inside A must instead cross the parent's exterior.
private theorem child_cross {A U C : Finset (Fin n)} (hUA : U ⊆ A)
    (hchild : C = U ∨ C = A \ U) (e : Fin m) :
    CrossS G C e → CrossS G A e ∨
      (G.tail e ∈ A ∧ G.head e ∈ A ∧ CrossS G U e) := by
  have ht : G.tail e ∈ U → G.tail e ∈ A := fun h => hUA h
  have hh : G.head e ∈ U → G.head e ∈ A := fun h => hUA h
  rcases hchild with rfl | rfl
  · unfold CrossS Digraph.Crosses
    tauto
  · unfold CrossS Digraph.Crosses
    simp only [Finset.mem_sdiff]
    tauto

-- Sketch: An incident edge belonging to an arbitrary additional edge set X or the
-- child boundary belongs to X or the parent boundary, or contributes to splitDegree.
-- Apply the pointwise indicator inequality and sum, using nonnegative capacities.
private theorem child_union_degree_le (hc : ∀ e, 0 ≤ c e)
    (X : Fin m → Prop) [DecidablePred X] {A U C : Finset (Fin n)} (hUA : U ⊆ A)
    (hchild : C = U ∨ C = A \ U) (v : Fin n) :
    degIn G c (fun e => X e ∨ CrossS G C e) v ≤
      degIn G c (fun e => X e ∨ CrossS G A e) v + splitDegree G c A U v := by
  classical
  unfold splitDegree degIn
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have he := child_cross G hUA hchild e
  by_cases hA : G.tail e ∈ A ∧ G.head e ∈ A
  · simp only [indCap, if_pos hA]
    split_ifs <;> try linarith [hc e]
    exfalso
    tauto
  · simp only [indCap, if_neg hA, ite_self, add_zero]
    split_ifs <;> try linarith [hc e]
    exfalso
    tauto

-- Sketch: Both choices of child are contained in A. On a child vertex use the incident
-- boundary inclusion, with no additional edge set X. Outside the child its exterior
-- source is zero, so the same inequality holds globally.
theorem child_exterior_le (hc : ∀ e, 0 ≤ c e) {A U C : Finset (Fin n)} (hUA : U ⊆ A)
    (hchild : C = U ∨ C = A \ U) (v : Fin n) :
    exterior G c C v ≤ exterior G c A v + splitDegree G c A U v := by
  by_cases hv : v ∈ C
  · have hcA : C ⊆ A := by
      rcases hchild with rfl | rfl
      · exact hUA
      · exact Finset.sdiff_subset
    rw [exterior_eq_degree G c C v, exterior_eq_degree G c A v, if_pos hv, if_pos (hcA hv)]
    simpa only [false_or] using child_union_degree_le G c hc (fun _ => False) hUA hchild v
  · unfold exterior at ⊢
    rw [if_neg hv]
    exact add_nonneg (exterior_nonneg G c hc A v) (splitDegree_nonneg G c hc A U v)

-- Sketch: Use the same incident-edge inclusion with X equal to the top partition cut.
-- Restrict the result to the child, since dW of a child vanishes elsewhere.
theorem child_weight_le (hc : ∀ e, 0 ≤ c e) (P : Fin n → ℕ)
    {A U C : Finset (Fin n)} (hUA : U ⊆ A) (hchild : C = U ∨ C = A \ U) (v : Fin n) :
    dW G c P C v ≤ if v ∈ C then dW G c P A v + splitDegree G c A U v else 0 := by
  unfold dW
  by_cases hv : v ∈ C
  · have hcA : C ⊆ A := by
      rcases hchild with rfl | rfl
      · exact hUA
      · exact Finset.sdiff_subset
    rw [if_pos hv, if_pos hv, if_pos (hcA hv)]
    exact child_union_degree_le G c hc (CrossP G P) hUA hchild v
  · rw [if_neg hv, if_neg hv]

-- Sketch: The weighted degree of a union of edge sets is at most the sum of their
-- degrees. For a parent vertex, exterior_eq_degree identifies the second term.
-- Outside the parent, dW and exterior are zero and the top degree is nonnegative.
theorem parent_weight_le_top_exterior (hc : ∀ e, 0 ≤ c e) (P : Fin n → ℕ)
    (A : Finset (Fin n)) (v : Fin n) :
    dW G c P A v ≤ degIn G c (CrossP G P) v + exterior G c A v := by
  classical
  rw [exterior_eq_degree G c A v]
  unfold dW
  by_cases hv : v ∈ A
  · rw [if_pos hv, if_pos hv]
    unfold degIn
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    split_ifs <;> try linarith [hc e]
    exfalso
    tauto
  · rw [if_neg hv, if_neg hv, add_zero]
    unfold degIn
    exact Finset.sum_nonneg (fun e _ => hc e)

end BlockFlow.Approx.Repair

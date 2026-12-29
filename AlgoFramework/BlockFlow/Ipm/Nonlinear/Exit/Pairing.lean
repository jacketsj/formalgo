import BlockFlow.Block.Center

/-! # Expressing the certificate gap at the actual iterate

Apply the residual identity to a box competitor. Flow, slack and group
prices cancel, leaving the barrier, residual and marginal cost change.
-/
namespace BlockFlow.Ipm.Nonlinear.Exit

open Gen.Curvature Finset Loop Driver CenterGap Certificate Start

variable {I : BlockInstance}

noncomputable def force (I : BlockInstance) (s : IpmState I) (i : I.Coord) : ℝ :=
  I.mult i / s.X i + I.residual (costGrad I.totalCost) s.st s.X s.y i

-- Sketch: Select the endpoint of each edge interval that attains
-- the minimum in the price certificate.
theorem gap_witness (f : Fin I.m → ℝ) (p : Fin I.n → ℝ) :
    ∃ v, InBounds I v ∧ I.objective f - I.lowerBound f p =
      ∑ e, reducedGrad I (costGrad I.totalCost) p f e * (f e - v e) := by
  let g := reducedGrad I (costGrad I.totalCost) p f
  let v := fun e => if 0 ≤ g e then I.lower e else I.upper e
  refine ⟨v, fun e => ?_, ?_⟩
  · unfold v
    split <;> simp [(I.lower_lt_upper e).le]
  unfold BlockInstance.lowerBound certificateValue
  rw [sub_add_cancel_left, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  change -min (-(g e * (f e - I.lower e))) (g e * (I.upper e - f e)) = g e * (f e - v e)
  have h := sub_pos.mpr (I.lower_lt_upper e)
  by_cases he : 0 ≤ g e
  · rw [show v e = I.lower e from if_pos he, min_eq_left (by
      linarith only [mul_nonneg he h.le]), neg_neg]
  · rw [show v e = I.upper e from if_neg he, min_eq_right (by
      linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge he) h.le])]
    ring

-- Sketch: Regroup weighted load differences by the source edge.
theorem load_pair (f v : Fin I.m → ℝ) (a : Fin I.J → ℝ) :
    ∑ j, a j * (I.load f j - I.load v j) =
      ∑ e, a (I.group e) * I.coeff e * (f e - v e) := by
  rw [← sum_fiberwise univ I.group (fun e => a (I.group e) * I.coeff e * (f e - v e))]
  refine sum_congr rfl fun j _ => ?_
  unfold BlockInstance.load
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [(mem_filter.mp he).2]
  ring

-- Sketch: Expand the three kinds of coordinates. Use the group identity
-- on both load sums, then eliminate slack and load prices one edge at a time.
theorem gap_identity (s : IpmState I) (ht : 0 < s.st.tau) (hc : ∀ i, s.st.c i = 0)
    (f : Fin I.m → ℝ) :
    ∃ v, InBounds I v ∧
      s.st.tau * (I.objective f - I.lowerBound f (vertexPrices I s.y s.st.tau)) =
        (∑ i, force I s i * (liftStart I f i - liftStart I v i)) +
        s.st.tau * ∑ j, (costGrad I.totalCost (I.load f) j -
          costGrad I.totalCost (I.loadOf s.X) j) * (I.load f j - I.load v j) := by
  obtain ⟨v,hv,he⟩ := gap_witness (I := I) f (vertexPrices I s.y s.st.tau)
  refine ⟨v,hv,?_⟩
  rw [he, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change _ = (∑ e, force I s (.inl e) * (_ - _)) +
    ((∑ e, force I s (.inr (.inl e)) * (_ - _)) +
      ∑ j, force I s (.inr (.inr j)) * (I.load f j - I.load v j)) + _
  rw [load_pair, load_pair, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [force, BlockInstance.mult, BlockInstance.residual, BlockInstance.gradPsi,
    BlockInstance.AT, hc, reducedGrad, vertexPrices, Digraph.grad, liftStart,
    BlockInstance.mkCoord]
  field_simp [ht.ne']
  ring

end BlockFlow.Ipm.Nonlinear.Exit

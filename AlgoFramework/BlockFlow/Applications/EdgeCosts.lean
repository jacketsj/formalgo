import BlockFlow.Applications.Energy

/-! # Edge costs as singleton blocks

Each edge gets its own row and group. Its nonnegative weight is applied
to the flow above the lower bound before taking the power.
-/
namespace BlockFlow.Applications

variable {n m : ℕ} (N : Network n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
  {ε δ : ℝ}

/-- Diagonal weights produce separable edge costs. -/
def diagonal (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) : Weights (singleton m) 1 where
  row e _ j := if j = e then w e else 0
  nonneg e _ j := by split <;> [exact hw e; exact le_rfl]
  support _ _ _ h := if_neg h

-- Sketch: The inner sum has just one nonzero coefficient.
theorem diagonal_energy (p : ℕ) (f : Fin m → ℝ) :
    (diagonal w hw).energy N p f = ∑ e, (w e * (f e - N.lower e)) ^ p := by
  simp [Weights.energy, diagonal, ite_mul]

variable {f : Fin m → ℝ} {price : Fin n → ℝ}

-- Sketch: Rewrite both sides of the power comparison using the diagonal rows.
theorem edge_powers {p : ℕ} (hp : 1 ≤ p) (he : 0 ≤ ε)
    (h : ((diagonal w hw).problem N p).Certified ε δ f price) :
    N.Feasible f ∧ ∀ g, N.Feasible g →
      ∑ e, (w e * (f e - N.lower e)) ^ p ≤
        (1 + ε) * (∑ e, (w e * (g e - N.lower e)) ^ p) + δ := by
  simpa only [diagonal_energy] using (diagonal w hw).compare N hp he h

/-- Nonnegative linear edge costs, including the fixed lower-bound cost. -/
theorem linear_cost (he : 0 ≤ ε)
    (h : ((diagonal w hw).problem N 1).Certified ε δ f price) :
    N.Feasible f ∧ ∀ g, N.Feasible g →
      ∑ e, w e * f e ≤ (1 + ε) * (∑ e, w e * g e) + δ := by
  -- Sketch: Restoring the constant cost only helps the relative guarantee.
  obtain ⟨hf,hg⟩ := edge_powers N w hw le_rfl he h
  refine ⟨hf, fun g hgf => ?_⟩
  have hb := hg g hgf
  simp only [pow_one, mul_sub, Finset.sum_sub_distrib] at hb
  have hc : 0 ≤ ∑ e, w e * N.lower e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (N.nonneg e)
  linarith only [hb, mul_nonneg he hc]

/-- Sum of squared weighted flows above the lower bounds. -/
theorem quadratic_cost (he : 0 ≤ ε)
    (h : ((diagonal w hw).problem N 2).Certified ε δ f price) :
    N.Feasible f ∧ ∀ g, N.Feasible g →
      ∑ e, (w e * (f e - N.lower e)) ^ 2 ≤
        (1 + ε) * (∑ e, (w e * (g e - N.lower e)) ^ 2) + δ :=
  edge_powers N w hw (by decide : 1 ≤ 2) he h

end BlockFlow.Applications

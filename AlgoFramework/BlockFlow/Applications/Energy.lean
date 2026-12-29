import BlockFlow.Applications.Weights
import BlockFlow.Applications.Power.Curvature
import BlockFlow.Block.Center

/-! # Certified optimization of weighted power sums

The reduction preserves flows and prices. The bound compares with
every feasible competitor, including boundary flows.
-/
namespace BlockFlow.Applications

variable {n m J K r : ℕ} {P : Partition m J K}
  (W : Weights P r) (N : Network n m) {p : ℕ} {ε δ : ℝ}

-- Sketch: Each row has curvature p, and the finite sum preserves that bound.
theorem Weights.smooth (hp : 1 ≤ p) : (W.problem N p).SmoothCosts p := by
  have h : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  exact ⟨h, fun B => Gen.Curvature.curvatureBound_finsum h
    (fun i => Power.curvature (W.row B i) p (W.nonneg B i) hp)⟩

-- Sketch: A certified flow is feasible, and every competitor bounds OPT above.
theorem Weights.compare (hp : 1 ≤ p) (he : 0 ≤ ε)
    {f : Fin m → ℝ} {price : Fin n → ℝ}
    (h : (W.problem N p).Certified ε δ f price) :
    N.Feasible f ∧ ∀ g, N.Feasible g → W.energy N p f ≤ (1 + ε) * W.energy N p g + δ := by
  obtain ⟨hf, _, hopt⟩ := h.sound (W.smooth N hp) he
  refine ⟨hf, fun g hg => ?_⟩
  have hg' : (W.problem N p).Feasible g := hg
  exact hopt.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((W.problem N p).OPT_le hg') (by linarith : 0 ≤ 1 + ε)) δ)

-- Sketch: Specialize the final-center existence theorem to this network.
theorem Weights.exists_solution (hp : 1 ≤ p) {f₀ : Fin m → ℝ} (h₀ : N.Interior f₀)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 0 < δ) :
    ∃ f price, (W.problem N p).Certified ε δ f price ∧ N.Feasible f ∧
      ∀ g, N.Feasible g → W.energy N p f ≤ (1 + ε) * W.energy N p g + δ := by
  obtain ⟨f, price, h⟩ := BlockInstance.exists_certified (W.smooth N hp)
    ((W.interior N p f₀).mpr h₀) he he' hd
  exact ⟨f, price, h, W.compare N hp he h⟩

end BlockFlow.Applications

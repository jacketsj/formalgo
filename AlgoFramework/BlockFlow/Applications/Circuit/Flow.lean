import BlockFlow.Applications.Circuit.Locality
import BlockFlow.Applications.Problem
import BlockFlow.Block.Center

/-! # Block flow with shared algebraic circuits

Safety at zero and block convexity suffice for mathematical certificates.
The cost of evaluation and quantitative curvature are separate questions.
-/
namespace BlockFlow.Applications.Circuit

open Gen.Curvature
variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
  (C : ∀ B, BlockCost P.block B)

/-- Use each circuit on its own block, preserving the original demands. -/
noncomputable def problem : BlockInstance :=
  P.problem N (fun B => (C B).circuit.cost)
    (fun B _ _ h => (C B).local_cost h)
    (fun B _ h => (C B).nonneg h) (fun B => (C B).convex) (fun B => (C B).continuous)

theorem problem_objective (f : Fin m → ℝ) :
    (problem P N C).objective f = ∑ B, (C B).circuit.cost (P.load N f) := rfl

-- Sketch: Each DAG is smooth on the nonnegative orthant. Take the
-- derivative of the finite sum at an interior point and expand in coordinates.
theorem has_gradient : Ipm.Center.HasCostGrad (problem P N C)
    (costGrad (problem P N C).totalCost) := by
  let I := problem P N C
  have hc : ContDiffOn ℝ 2 I.totalCost (Nonneg I.J) :=
    ContDiffOn.sum fun B _ => (C B).circuit.contDiffOn_cost (C B).safe
  intro z hz
  have hmem : Nonneg I.J ∈ nhds z := Filter.mem_of_superset
    (posOrthant_isOpen.mem_nhds (show z ∈ posOrthant from hz))
    (fun _ hx j => (hx j).le)
  have hd := (hc.contDiffAt hmem).differentiableAt (by norm_num)
  have he : fderiv ℝ I.totalCost z = Gen.AffineCenter.dotCLM (costGrad I.totalCost z) := by
    ext v
    rw [fderiv_eq_sum_costGrad, Gen.AffineCenter.dotCLM_apply]
  exact he ▸ hd.hasFDerivAt

-- Sketch: Use the first-order center theorem and check the resulting
-- prices against the dual value of the same circuit instance.
theorem exists_solution {f₀ : Fin m → ℝ} (h₀ : N.Interior f₀)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ f p, N.Feasible f ∧ (problem P N C).Certified ε ε f p ∧
      ∑ B, (C B).circuit.cost (P.load N f) ≤
        (1 + ε) * Ipm.Certificate.dual (problem P N C) p + ε := by
  have hg := has_gradient P N C
  have hf₀ : (problem P N C).StrictlyFeasible f₀ := h₀
  obtain ⟨f,p,h⟩ := BlockInstance.exists_certified_of_gradient hg hf₀ he.le he' he
  obtain ⟨hf,hd,_⟩ := h.sound_of_gradient hg he.le
  exact ⟨f,p,hf,h,hd⟩

end BlockFlow.Applications.Circuit

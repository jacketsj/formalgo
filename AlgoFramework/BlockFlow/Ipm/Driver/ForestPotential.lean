import BlockFlow.Ipm.Balance

/-!
# L6: gauge-independent bound on vertex potentials

On a connected graph, the difference between two potentials
is bounded by the sum of absolute edge gradients. Route a unit
demand on a spanning forest; its edge values are at most one
in magnitude, by the fundamental-cut formula. Pairing that
route with the potential gives the bound. Anchoring a price at
a reference vertex therefore needs no absolute-price hypothesis.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen.ForestRouting Finset

variable {n m : ℕ}

/-- The difference of two vertex potentials is bounded by m times
a uniform bound on its edge differences. -/
-- Sketch: A forest routing of the unit demand from u to v has
-- |x_e|≤1. Apply the inflow/gradient pairing and the edge bounds.
theorem connected_potential_span (G : Digraph n m) (hG : G.Connected)
    (p : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ e, |G.grad p e| ≤ C)
    (u v : Fin n) : |p v - p u| ≤ (m : ℝ) * C := by
  let d : Fin n → ℝ := fun z => (if z = v then 1 else 0) - (if z = u then 1 else 0)
  have hd : ZeroSumPerComponent G d := by
    intro a S hS
    have hSall : S = univ := by
      apply eq_univ_of_forall
      intro z
      apply (hS z).mpr
      have h := hG a z
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj ih =>
        obtain ⟨e, he⟩ := hadj
        exact ih.tail ⟨e, mem_univ e, he⟩
    rw [hSall]
    simp [d, sum_sub_distrib]
  obtain ⟨F, hF⟩ := exists_maxSpanningForest G (fun _ : Fin m => (1 : ℝ))
  obtain ⟨x, hx, _⟩ := exists_unique_routes G hF.1 hF.2.1 hd
  have hunit (e : Fin m) : |x e| ≤ 1 := by
    by_cases he : e ∈ F
    · rw [BlockFlow.Ipm.Balance.route_eq_subtree G hF.1 he hx, abs_neg]
      unfold d
      rw [sum_sub_distrib]
      by_cases hv : v ∈ fundamentalCut G F e <;>
        by_cases hu : u ∈ fundamentalCut G F e <;> simp [hv, hu]
    · rw [hx.1 e he, abs_zero]
      norm_num
  have hpair := G.sum_mul_inflow p x
  rw [hx.2] at hpair
  have heq : ∑ z, p z * d z = p v - p u := by
    unfold d
    simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
    simp
  rw [heq] at hpair
  calc
    |p v - p u| = |∑ e, G.grad p e * x e| := congrArg abs hpair
    _ ≤ ∑ e, |G.grad p e * x e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Fin m, C := by
      apply sum_le_sum
      intro e _
      rw [abs_mul]
      simpa using mul_le_mul (hgrad e) (hunit e) (abs_nonneg _) hC
    _ = _ := by simp

end BlockFlow.Ipm.Driver

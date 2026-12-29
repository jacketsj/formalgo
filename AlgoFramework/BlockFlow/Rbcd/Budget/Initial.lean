import BlockFlow.Rbcd.ProgressBounds

/-!
# L4: initial budget from a comparison point

Paper §§4–5.2. At an exact saddle solution the two residual families
vanish. Compare with the unregularized center move, then bound both
the initial Lyapunov error and the solution norm by one scale. The
comparison point is proof data and is never computed by the solver.
-/

namespace BlockFlow.Rbcd.Budget

open BlockFlow Finset SaddleSystem

variable {S : SaddleSystem}

/-- Bounds used by the numerical budget and the sampler. The two norm
bounds refer to different objects, the true solution and the starting
data of the trial. -/
structure Initial (S : SaddleSystem) (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ)
    (U : ℝ) : Prop where
  one_le : 1 ≤ U
  dim : (S.N : ℝ) + S.p ≤ U
  norm : (∑ c, |rs c|) + ∑ j, |vs j| ≤ U
  lyap : S.lyap rs vs 0 0 ≤ U
  price : ∑ j, |S.g j| ≤ U
  primal : ∑ c, |S.F 0 c| ≤ U

-- Sketch: The tangent of Φ at zero vanishes.
theorem lyap_initial (S : SaddleSystem) (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ) :
    S.lyap rs vs 0 0 = Phi rs + Phi vs := by
  have hzero {k : ℕ} (x : Fin k → ℝ) : D x 0 = Phi x := by
    simp [D, dot, HVec, H_zero, Phi, Phi1]
  rw [SaddleSystem.lyap, hzero, hzero, add_comm]

-- Sketch: Sum the scalar inequality |t| ≤ 1 + Φ₁(t) over both index types.
theorem solution_norm_le (S : SaddleSystem) (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ) :
    (∑ c, |rs c|) + ∑ j, |vs j| ≤ (S.N : ℝ) + S.p + S.lyap rs vs 0 0 := by
  have aux {k : ℕ} (x : Fin k → ℝ) : ∑ i, |x i| ≤ (k : ℝ) + Phi x := by
    simpa [sum_add_distrib, Phi] using
      (sum_le_sum (s := univ) (fun i _ => abs_le_one_add_Phi1 (x i)))
  rw [lyap_initial]
  linarith only [aux rs, aux vs]

/-- Check U using only known bounds on the size of the comparison move. -/
-- Sketch: Apply progress_bounds at tolerance zero, then solution_norm_le.
theorem initial_of_comparison {rs r₀ : Fin S.N → ℝ} {vs v₀ : Fin S.p → ℝ}
    (hsol : S.IsSolution rs vs) (hr₀ : S.Dom r₀)
    (h0p : ∀ j, S.g j + S.MT r₀ j = 0) (h0d : ∀ c, S.F r₀ c - S.Mv v₀ c = 0)
    {Br Bv U : ℝ} (hBr : ∑ c, |r₀ c| ≤ Br) (hBv : ∑ j, |v₀ j| ≤ Bv)
    (hU : 1 ≤ U) (hsize : (S.N : ℝ) + S.p + 2 * psi0 Br Bv ≤ U)
    (hg : ∑ j, |S.g j| ≤ U) (hf : ∑ c, |S.F 0 c| ≤ U) :
    Initial S rs vs U := by
  have hpen := (progress_bounds S hsol.1 hr₀ h0p h0d hBr hBv (le_refl (0 : ℝ))
    (by simpa using S.mu_pos.le) (fun j => by rw [hsol.2.1 j, abs_zero])
    (fun c => by rw [hsol.2.2 c, abs_zero])).2
  have hE : S.lyap rs vs 0 0 ≤ 2 * psi0 Br Bv := by
    rw [lyap_initial]
    simpa using hpen
  have hn := solution_norm_le S rs vs
  have he0 : 0 ≤ S.lyap rs vs 0 0 := add_nonneg (D_nonneg _ _) (D_nonneg _ _)
  have hd0 : 0 ≤ (S.N : ℝ) + S.p := by positivity
  exact ⟨hU, by linarith, by linarith, by linarith, hg, hf⟩

end BlockFlow.Rbcd.Budget

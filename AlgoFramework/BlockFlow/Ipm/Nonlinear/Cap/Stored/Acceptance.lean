import BlockFlow.Ipm.Nonlinear.Refine.Budget
import BlockFlow.Rbcd.Scalar.GridPasses

/-! # Accepting a decoded nonlinear iterate with small potential -/
namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.Independent Engine.Stochastic BlockFlow.Rbcd SaddleSystem
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset

variable {S : SaddleSystem} {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ}
  {U s k Y radius LF η ζ ε : ℝ} {Lc D K : ℕ} [NeZero D]

-- Sketch: estimate the distance from the potential. Domain validity is
-- provided by the stored transition. Apply the regional Lipschitz bound
-- and residual_of_lyap, then discharge the accuracy constants.
omit [NeZero D] in
private theorem passes_factor (A : ℝ) (hp : 1 + S.mu ≤ A) (hc : LF+s+S.mu ≤ A) {resp approx : Response S}
    (hsol : S.IsSolution rs vs) (hu : Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (reg : Region S rs resp approx (cutoff U) Y ε LF radius)
    (b : TrialBudget S U s k Y radius LF η ζ ε Lc D K)
    (hr : S.Dom r) (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (hlyap : S.lyap rs vs r v ≤ ζ) :
    BlockFlow.Algo.Passes S (A * (η / (2 + LF + s))) (r,v) := by
  have hUY : U ≤ Y := by
    have hc := reg.cover
    unfold cutoff at hc
    linarith [hu.one_le]
  have hY : 0 ≤ Y := by linarith [hu.one_le]
  have coord {n m : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ}
      (hn : (∑ c, |x c|) + ∑ j, |y j| ≤ Y) (c : Fin n) : |x c| ≤ Y := by
    have hx := single_le_sum (f := fun c => |x c|) (fun _ _ => abs_nonneg _) (mem_univ c)
    have hy : 0 ≤ ∑ j, |y j| := by positivity
    linarith
  have hn := hlive.le.trans reg.cover
  have hsln := hu.norm.trans hUY
  have hbr (c : Fin S.N) : |r c| ≤ Y ∧ |rs c| ≤ Y := ⟨coord hn c,coord hsln c⟩
  have hbv (j : Fin S.p) : |v j| ≤ Y ∧ |vs j| ≤ Y :=
    ⟨coord (by rw [add_comm]; exact hn) j,coord (by rw [add_comm]; exact hsln) j⟩
  have hnear (c : Fin S.N) : |r c-rs c| ≤ Real.sqrt (2*(1+Y)*ζ) := by
    have hsum : (∑ j, D1 (vs j) (v j)) + ∑ c, D1 (rs c) (r c) ≤ ζ := by
      simpa only [lyap,D_eq_sum_D1_gen] using hlyap
    have ht : D1 (rs c) (r c) ≤ ζ := by
      have hc := single_le_sum (f := fun c => D1 (rs c) (r c))
        (fun _ _ => D1_nonneg _ _) (mem_univ c)
      have hv : 0 ≤ ∑ j, D1 (vs j) (v j) := sum_nonneg fun _ _ => D1_nonneg _ _
      linarith
    have hden : 0 < 2*(1+max |rs c| |r c|) := by positivity
    have hm := max_le (hbr c).2 (hbr c).1
    have hsq : (rs c-r c)^2 ≤ 2*(1+Y)*ζ := calc
      _ ≤ D1 (rs c) (r c) * (2*(1+max |rs c| |r c|)) :=
        (div_le_iff₀ hden).mp (D1_lower _ _)
      _ ≤ ζ*(2*(1+Y)) := mul_le_mul ht (by linarith) hden.le b.gap.le
      _ = _ := by ring
    rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hd := distance_le hY reg.radius_pos b.target reg.lip_nonneg hs0 b.gap_le
  have hregional (c : Fin S.N) : |r c-rs c| ≤ radius :=
    (hnear c).trans (hd.trans (min_le_left _ _))
  have hres := S.residual_of_lyap hsol hY b.gap.le hbr hbv hs
    (reg.lip r hr hregional) hlyap
  have hm := hd.trans (min_le_right _ _)
  have hA : 0 ≤ A := by linarith [S.mu_pos]
  refine ⟨fun j => (hres.2.2.1 j).trans ?_,fun c => (hres.2.2.2 c).trans ?_,hr⟩
  · exact mul_le_mul hp hm (Real.sqrt_nonneg _) hA
  · exact mul_le_mul hc hm (Real.sqrt_nonneg _) hA

/-- Slack reserved for the final finite residual comparison. -/
noncomputable def slack (η LF s : ℝ) : ℝ := η / (2 + LF + s)

omit [NeZero D] in
theorem passes_tight {resp approx : Response S}
    (hsol : S.IsSolution rs vs) (hu : Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs1 : 1 ≤ s)
    (reg : Region S rs resp approx (cutoff U) Y ε LF radius)
    (b : TrialBudget S U s k Y radius LF η ζ ε Lc D K)
    (hr : S.Dom r) (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (hlyap : S.lyap rs vs r v ≤ ζ) :
    BlockFlow.Algo.Passes S (η - slack η LF s) (r,v) := by
  have hL := reg.lip_nonneg
  have hμ := S.mu_le_one
  have h := passes_factor (1+LF+s) (by linarith) (by linarith) hsol hu hs
    (zero_le_one.trans hs1) reg b hr hlive hlyap
  rw [show (1+LF+s)*(η/(2+LF+s)) = η - slack η LF s by
    unfold slack
    field_simp
    ring] at h
  exact h

theorem passes {resp approx : Response S}
    (hsol : S.IsSolution rs vs) (hu : Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (reg : Region S rs resp approx (cutoff U) Y ε LF radius)
    (b : TrialBudget S U s k Y radius LF η ζ ε Lc D K)
    (hr : S.Dom r) (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (hlyap : S.lyap rs vs r v ≤ ζ) :
    BlockFlow.Algo.Passes S η (r,v) := by
  have hL := reg.lip_nonneg
  have hμ := S.mu_le_one
  have h := passes_factor (2+LF+s) (by linarith) (by linarith) hsol hu hs hs0 reg b hr hlive hlyap
  rw [show (2+LF+s)*(η/(2+LF+s)) = η by field_simp] at h
  exact h

end BlockFlow.Ipm.Nonlinear.Cap.Stored

import BlockFlow.Rbcd.Scalar.Data
import BlockFlow.Rbcd.Budget.Initial

/-!
# A uniform regularity neighborhood of the saddle solution

Paper §5.2, "Stopping". The solution equation bounds `F(rs)` using the
one-norm of the solution, the row-sum bound, and `μ ≤ 1`. The rational
barrier form turns that value bound into a denominator margin. The
resulting radius and Lipschitz constant depend only on public data caps.
-/

namespace BlockFlow.Rbcd.ScalarData

open BlockFlow Finset SaddleSystem

variable {S : SaddleSystem} (a : ScalarData S)

/-- The denominator margin of an exact solution. -/
noncomputable def margin (U s Bmin Bmax : ℝ) : ℝ :=
  Bmin / (U + Bmax + (s + 1) * U)

/-- Stay within half the exact solution's denominator margin. -/
noncomputable def radius (U s Bmin Bmax : ℝ) : ℝ := margin U s Bmin Bmax / (2 * a.h)

/-- The uniform coordinatewise Lipschitz coefficient in that neighborhood. -/
noncomputable def lipschitz (U s Bmin Bmax : ℝ) : ℝ :=
  Bmax * a.h / (margin U s Bmin Bmax / 2) ^ 2

variable {U s Bmin Bmax : ℝ}

theorem margin_pos (hU : 1 ≤ U) (hs : 0 ≤ s) (hb : a.Bounds Bmin Bmax) :
    0 < margin U s Bmin Bmax := by
  unfold margin
  exact div_pos hb.min_pos (by nlinarith [hb.max_nonneg, mul_nonneg hs (by linarith : 0 ≤ U)])

theorem radius_pos (hU : 1 ≤ U) (hs : 0 ≤ s) (hb : a.Bounds Bmin Bmax) :
    0 < a.radius U s Bmin Bmax :=
  div_pos (a.margin_pos hU hs hb) (mul_pos (by norm_num) a.h_pos)

theorem lipschitz_nonneg (hb : a.Bounds Bmin Bmax) :
    0 ≤ a.lipschitz U s Bmin Bmax := by
  unfold lipschitz
  exact div_nonneg (mul_nonneg hb.max_nonneg a.h_pos.le) (sq_nonneg _)

/-- Exact primal residuals vanish, hence the linear price term and the
regularizer bound the value of the rational barrier at the solution. -/
theorem solution_F_abs {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ}
    (hsol : S.IsSolution rs vs) (hu : Budget.Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (c : Fin S.N) :
    |S.F rs c| ≤ (s + 1) * U := by
  have hr : |rs c| ≤ U := by
    have hc := single_le_sum (f := fun d => |rs d|) (fun d _ => abs_nonneg (rs d))
      (mem_univ c)
    linarith [hu.norm, sum_nonneg (s := univ) (f := fun j => |vs j|)
      (fun j _ => abs_nonneg (vs j))]
  have hv (j : Fin S.p) : |vs j| ≤ U := by
    have hj := single_le_sum (f := fun k => |vs k|) (fun k _ => abs_nonneg (vs k))
      (mem_univ j)
    linarith [hu.norm, sum_nonneg (s := univ) (f := fun d => |rs d|)
      (fun d _ => abs_nonneg (rs d))]
  have hMv : |S.Mv vs c| ≤ s * U := calc
    _ ≤ ∑ j, |S.M c j * vs j| := abs_sum_le_sum_abs _ _
    _ = ∑ j, |S.M c j| * |vs j| := by simp only [abs_mul]
    _ ≤ ∑ j, |S.M c j| * U := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |S.M c j|) * U := by rw [sum_mul]
    _ ≤ s * U := mul_le_mul_of_nonneg_right (hs c) (by linarith [hu.one_le])
  have hH : |S.mu * H (rs c)| ≤ U := by
    rw [abs_mul, abs_of_pos S.mu_pos]
    calc S.mu * |H (rs c)| ≤ 1 * |H (rs c)| :=
          mul_le_mul_of_nonneg_right S.mu_le_one (abs_nonneg _)
      _ ≤ U := by simpa using (abs_H_le_abs (rs c)).trans hr
  have heq := hsol.2.2 c
  unfold primalResidual at heq
  rw [show S.F rs c = S.Mv vs c - S.mu * H (rs c) by linarith]
  calc _ ≤ |S.Mv vs c| + |S.mu * H (rs c)| := abs_sub _ _
    _ ≤ s * U + U := add_le_add hMv hH
    _ = _ := by ring

/-- Solve the barrier expression for the reciprocal denominator. -/
theorem solution_margin {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ}
    (hsol : S.IsSolution rs vs) (hu : Budget.Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s) (hb : a.Bounds Bmin Bmax)
    (c : Fin S.N) : margin U s Bmin Bmax ≤ 1 + a.h * rs c := by
  have hf := solution_F_abs hsol hu hs c
  have hzero : |S.F 0 c| ≤ U :=
    (single_le_sum (f := fun d => |S.F 0 d|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans hu.primal
  have hd := (a.dom_iff rs).mp hsol.1 c
  have hvalue := a.F_eq rs hsol.1 c
  have hquot : a.B c / (1 + a.h * rs c) ≤ U + Bmax + (s + 1) * U := by
    linarith [le_abs_self (S.F 0 c), neg_le_abs (S.F rs c), hb.upper c]
  have hprod := (div_le_iff₀ hd).mp hquot
  have hden : 0 < U + Bmax + (s + 1) * U := by
    nlinarith [hu.one_le, hb.max_nonneg, mul_nonneg hs0 (by linarith [hu.one_le] : 0 ≤ U)]
  unfold margin
  rw [div_le_iff₀ hden]
  exact (hb.lower c).trans (by simpa [mul_comm] using hprod)

/-- Within the precomputed radius, both denominator vectors have margin at
least half the solution margin. The Lipschitz assertion permits any further
bound `δ'` on the coordinate differences, as needed by the residual test. -/
theorem neighborhood {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ}
    (hsol : S.IsSolution rs vs) (hu : Budget.Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s) (hb : a.Bounds Bmin Bmax)
    {r : Fin S.N → ℝ} (hr : ∀ c, |r c - rs c| ≤ a.radius U s Bmin Bmax) :
    S.Dom r ∧ ∀ δ', (∀ c, |r c - rs c| ≤ δ') →
      ∀ c, |S.F r c - S.F rs c| ≤ a.lipschitz U s Bmin Bmax * δ' := by
  let θ := margin U s Bmin Bmax
  have hθ : 0 < θ := a.margin_pos hu.one_le hs0 hb
  have hhalf : 0 < θ / 2 := by positivity
  have hmul : a.h * a.radius U s Bmin Bmax = θ / 2 := by
    unfold radius
    change a.h * (θ / (2 * a.h)) = θ / 2
    field_simp [a.h_pos.ne']
  have hsr (c : Fin S.N) : θ ≤ 1 + a.h * rs c := a.solution_margin hsol hu hs hs0 hb c
  have hmr (c : Fin S.N) : θ / 2 ≤ 1 + a.h * r c := by
    have hlow := (abs_le.mp (hr c)).1
    have hm := mul_le_mul_of_nonneg_left hlow a.h_pos.le
    rw [mul_neg, hmul] at hm
    nlinarith [hsr c]
  have hdom : S.Dom r := (a.dom_iff r).mpr fun c => hhalf.trans_le (hmr c)
  refine ⟨hdom, ?_⟩
  intro δ' hδ c
  have hh := a.F_lip_coord hdom hsol.1 hhalf c (hb.upper c) (hmr c)
    (by linarith [hsr c])
  exact hh.trans (mul_le_mul_of_nonneg_left (hδ c) (a.lipschitz_nonneg hb))

end BlockFlow.Rbcd.ScalarData

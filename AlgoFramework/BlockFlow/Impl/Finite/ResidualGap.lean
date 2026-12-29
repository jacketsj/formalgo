import BlockFlow.Impl.Finite.ResidualAcceptance
import BlockFlow.Rbcd.Scalar.GridPasses

/-!
# Residual slack in the original trial gap

The residual multiplier used in the original distance target is
2 + LF + s. For s ≥ 1, both actual residual multipliers are at most
one less than this value. Thus the same Lyapunov gap tolerance pays
for a positive outward numerical checking allowance. No change to
the stopping count or draw distribution is needed.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData BlockFlow.Rbcd.Budget
open BlockFlow.Rbcd.SaddleSystem BlockFlow.Algo Finset

variable {S : SaddleSystem}

noncomputable def residualSlack (a : ScalarData S) (U s Bmin Bmax η : ℝ) : ℝ :=
  η/(2+a.lipschitz U s Bmin Bmax+s)

private theorem coordinate_distance {x y Y ζ : ℝ} (hY : 0 ≤ Y) (hζ : 0 ≤ ζ)
    (hx : |x| ≤ Y) (hy : |y| ≤ Y) (he : D1 x y ≤ ζ) :
    |x-y| ≤ Real.sqrt (2*(1+Y)*ζ) := by
  have hm : max |x| |y| ≤ Y := max_le hx hy
  have hm0 : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  have hd : 0 < 2*(1+max |x| |y|) := by positivity
  have hs : (x-y)^2 ≤ 2*(1+Y)*ζ := calc
    _ ≤ D1 x y*(2*(1+max |x| |y|)) := (div_le_iff₀ hd).mp (D1_lower x y)
    _ ≤ ζ*(2*(1+Y)) := mul_le_mul he (by linarith) hd.le hζ
    _ = _ := by ring
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hs

/-- The good non-stopped trial event implies both the strengthened
residual test and a half-margin bound for every barrier denominator. -/
theorem grid_passes_with_slack (a : ScalarData S) {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ}
    (hsol : S.IsSolution rs vs) {U s η ζ Bmin Bmax : ℝ} (hu : Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs1 : 1 ≤ s)
    (hη : 0 < η) (hb : a.Bounds Bmin Bmax) (hζ : 0 ≤ ζ)
    (hgap : ζ ≤ accuracy (a.priceBound (cutoff U)) (a.radius U s Bmin Bmax)
      η (a.lipschitz U s Bmin Bmax) s)
    (hreg : (∑ c, |r c|)+∑ j, |v j| < cutoff U) (hlyap : S.lyap rs vs r v ≤ ζ) :
    Passes S (η-residualSlack a U s Bmin Bmax η) (r,v) ∧
      ∀ c, ScalarData.margin U s Bmin Bmax/2 ≤ 1+a.h*r c := by
  let Y := a.priceBound (cutoff U)
  let LF := a.lipschitz U s Bmin Bmax
  let τ := residualSlack a U s Bmin Bmax η
  let rad := a.radius U s Bmin Bmax
  let δ := Real.sqrt (2*(1+Y)*ζ)
  have hs0 : 0 ≤ s := by linarith
  have hcover : cutoff U ≤ Y := (a.responseBound_cover _).trans (a.responseBound_le_priceBound _)
  have hUY : U ≤ Y := by unfold cutoff at hcover; linarith [hu.one_le]
  have hY : 0 ≤ Y := by linarith [hu.one_le]
  have hLF : 0 ≤ LF := a.lipschitz_nonneg hb
  have hrad : 0 < rad := a.radius_pos hu.one_le hs0 hb
  have coord {n m : Nat} {x : Fin n → ℝ} {y : Fin m → ℝ}
      (hn : (∑ i, |x i|)+∑ j, |y j| ≤ Y) (i : Fin n) : |x i| ≤ Y := by
    have h := single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have hsum : 0 ≤ ∑ j, |y j| := by positivity
    linarith
  have hbr (c : Fin S.N) : |r c| ≤ Y ∧ |rs c| ≤ Y :=
    ⟨coord (hreg.le.trans hcover) c,coord (hu.norm.trans hUY) c⟩
  have hbv (j : Fin S.p) : |v j| ≤ Y ∧ |vs j| ≤ Y :=
    ⟨coord (by rw [add_comm]; exact hreg.le.trans hcover) j,
      coord (by rw [add_comm]; exact hu.norm.trans hUY) j⟩
  have hterm (c : Fin S.N) : D1 (rs c) (r c) ≤ ζ := by
    unfold SaddleSystem.lyap at hlyap
    rw [D_eq_sum_D1_gen,D_eq_sum_D1_gen] at hlyap
    have h := single_le_sum (f := fun c => D1 (rs c) (r c)) (fun _ _ => D1_nonneg _ _) (mem_univ c)
    have hzero : 0 ≤ ∑ j, D1 (vs j) (v j) := sum_nonneg fun _ _ => D1_nonneg _ _
    linarith
  have hdist := distance_le hY hrad hη hLF hs0 hgap
  have hnear (c : Fin S.N) : |r c-rs c| ≤ rad := by
    rw [abs_sub_comm]
    exact (coordinate_distance hY hζ (hbr c).2 (hbr c).1 (hterm c)).trans
      (hdist.trans (min_le_left _ _))
  have hτdef : τ=η/(2+LF+s) := rfl
  have hτ : 0 < τ := by rw [hτdef]; positivity
  have hδ : δ ≤ τ := hdist.trans (min_le_right _ _)
  have hτmul : (2+LF+s)*τ=η := by rw [hτdef]; field_simp
  have hlocal := a.neighborhood hsol hu hs hs0 hb hnear
  have hres := S.residual_of_lyap hsol hY hζ hbr hbv hs hlocal.2 hlyap
  have hbnd (k : ℝ) (hk : k ≤ 1+LF+s) : k*δ ≤ η-τ := calc
    _ ≤ (1+LF+s)*δ := mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)
    _ ≤ (1+LF+s)*τ := mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = η-τ := by nlinarith [hτmul]
  refine ⟨⟨fun j => (hres.2.2.1 j).trans (hbnd (1+S.mu) (by linarith [S.mu_le_one])),
    fun c => (hres.2.2.2 c).trans (hbnd (LF+s+S.mu) (by linarith [S.mu_le_one])),hlocal.1⟩,?_⟩
  intro c
  have hsolc := a.solution_margin hsol hu hs hs0 hb c
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp (hnear c)).1 a.h_pos.le
  have he : a.h*rad=ScalarData.margin U s Bmin Bmax/2 := by
    unfold rad ScalarData.radius
    field_simp [a.h_pos.ne']
  rw [mul_neg,he] at hm
  nlinarith [mul_sub a.h (r c) (rs c)]

end BlockFlow.Impl.Finite

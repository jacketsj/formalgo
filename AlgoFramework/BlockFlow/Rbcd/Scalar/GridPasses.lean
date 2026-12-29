import BlockFlow.Rbcd.Scalar.Regularity
import BlockFlow.Rbcd.Scalar.Response
import BlockFlow.Rbcd.Budget.Accuracy
import BlockFlow.Rbcd.General.Helpers
import BlockFlow.Rbcd.Residual
import BlockFlow.Algo.Solve

/-! Any decoded state in the stopping region and below the original
Lyapunov gap passes the actual saddle residual test. The scalar barrier
margin supplies domain validity directly from its distance to the
solution. -/

namespace BlockFlow.Rbcd.ScalarData
open BlockFlow BlockFlow.Algo BlockFlow.Rbcd.Budget BlockFlow.Rbcd.SaddleSystem Finset
variable {S : SaddleSystem}

private theorem scalar_distance {x y Y ζ : ℝ} (hY : 0 ≤ Y) (hζ : 0 ≤ ζ)
    (hx : |x| ≤ Y) (hy : |y| ≤ Y) (hgap : D1 x y ≤ ζ) :
    |x-y| ≤ Real.sqrt (2*(1+Y)*ζ) := by
  have hm : max |x| |y| ≤ Y := max_le hx hy
  have hm0 : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  have hd : 0 < 2*(1+max |x| |y|) := by positivity
  have hs : (x-y)^2 ≤ 2*(1+Y)*ζ := calc
    _ ≤ D1 x y * (2*(1+max |x| |y|)) := (div_le_iff₀ hd).mp (D1_lower x y)
    _ ≤ ζ * (2*(1+Y)) := mul_le_mul hgap (by linarith) hd.le hζ
    _ = _ := by ring
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hs

/-- The original scalar-plan gap implies the original `Passes`
predicate, independent of how the iterate was computed. -/
theorem grid_passes_of_lyap (a : ScalarData S) {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ}
    (hsol : S.IsSolution rs vs) {U s η ζ Bmin Bmax : ℝ} (hu : Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s) (hη : 0 < η) (hb : a.Bounds Bmin Bmax)
    (hζ : 0 ≤ ζ) (hgap : ζ ≤ accuracy (a.priceBound (cutoff U)) (a.radius U s Bmin Bmax)
      η (a.lipschitz U s Bmin Bmax) s)
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U) (hlyap : S.lyap rs vs r v ≤ ζ) :
    Passes S η (r,v) := by
  let Y := a.priceBound (cutoff U)
  let rad := a.radius U s Bmin Bmax
  let LF := a.lipschitz U s Bmin Bmax
  have hcover : cutoff U ≤ Y := (a.responseBound_cover _).trans (a.responseBound_le_priceBound _)
  have hUY : U≤Y := by unfold cutoff at hcover; linarith [hu.one_le]
  have hY : 0≤Y := by linarith [hu.one_le]
  have coord {n m : Nat} {x : Fin n → ℝ} {y : Fin m → ℝ}
      (hn : (∑ i, |x i|) + ∑ j, |y j| ≤ Y) (i : Fin n) : |x i| ≤ Y := by
    have h := single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have hsum : 0≤∑ j, |y j| := by positivity
    linarith
  have hbr (c : Fin S.N) : |r c| ≤ Y ∧ |rs c| ≤ Y := ⟨coord (hreg.le.trans hcover) c,coord (hu.norm.trans hUY) c⟩
  have hbv (j : Fin S.p) : |v j| ≤ Y ∧ |vs j| ≤ Y := ⟨coord (by rw [add_comm]; exact hreg.le.trans hcover) j,
    coord (by rw [add_comm]; exact hu.norm.trans hUY) j⟩
  have hterm (c : Fin S.N) : D1 (rs c) (r c) ≤ ζ := by
    unfold SaddleSystem.lyap at hlyap
    rw [D_eq_sum_D1_gen,D_eq_sum_D1_gen] at hlyap
    have h := single_le_sum (f := fun c => D1 (rs c) (r c)) (fun _ _ => D1_nonneg _ _) (mem_univ c)
    have hzero : 0≤∑ j, D1 (vs j) (v j) := sum_nonneg fun _ _ => D1_nonneg _ _
    linarith
  have hdist : Real.sqrt (2*(1+Y)*ζ) ≤ rad :=
    (distance_le hY (a.radius_pos hu.one_le hs0 hb) hη (a.lipschitz_nonneg hb) hs0 hgap).trans
      (min_le_left _ _)
  have hnear (c : Fin S.N) : |r c-rs c| ≤ rad := by
    rw [abs_sub_comm]
    exact (scalar_distance hY hζ (hbr c).2 (hbr c).1 (hterm c)).trans hdist
  have hlocal := a.neighborhood hsol hu hs hs0 hb hnear
  have hres := S.residual_of_lyap hsol hY hζ hbr hbv hs hlocal.2 hlyap
  have ht := residual_le hY (a.radius_pos hu.one_le hs0 hb) hη (a.lipschitz_nonneg hb) hs0 S.mu_le_one hgap
  exact ⟨fun j => (hres.2.2.1 j).trans ht.1,fun c => (hres.2.2.2 c).trans ht.2,hlocal.1⟩

end BlockFlow.Rbcd.ScalarData

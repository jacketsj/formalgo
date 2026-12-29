import BlockFlow.Ipm.Nonlinear.Refine.Budget
import BlockFlow.Rbcd.Scalar.GridSampler.Count
import BlockFlow.Rbcd.Scalar.GridSampler.Error
import BlockFlow.Rbcd.Scalar.GridTrial

/-! # Selection error on a live arbitrary-block iterate -/
namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.Independent Engine.Stochastic BlockFlow.Rbcd SaddleSystem
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset

variable {S : SaddleSystem} {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ}
  {U s k Y radius LF η ζ ε : ℝ} {Lc D K : ℕ} [NeZero D]

-- Sketch: apply mag.count_error with optWeight_error and the total rate bound.
theorem rounded_count (hu : Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hk : ∀ i, (S.blockDim i : ℝ) ≤ k) (hk0 : 0 ≤ k)
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ Lc)
    (mag : SamplingMagnitudes S) {B e M : ℝ}
    (hB : rate U (s*k) ≤ B) (hcap : B - rate U (s*k) ≤ e)
    (hmag : mag.Accurate e) (hM : cutoff U ≤ M) (hq : (S.q : ℝ) ≤ M)
    (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff U) :
    S.totalRate r v ≤ rate U (s*k) ∧
    ∀ l, |((univ.filter fun x : Fin D × Fin D =>
      mag.system.sel2 B D r v x = some l).card : ℝ) -
      (Fintype.card (Fin D × Fin D) : ℝ) * S.optWeight r v l / rate U (s*k)| ≤
      (D+1 : ℝ)*(Lc+2) + (D : ℝ)^2*(1024*M^4*e+e) := by
  have hr' : ∑ c, |r c| ≤ cutoff U :=
    (le_add_of_nonneg_right (by positivity)).trans hlive.le
  have hv' : ∑ j, |v j| ≤ cutoff U :=
    (le_add_of_nonneg_left (by positivity)).trans hlive.le
  have htot : S.totalRate r v ≤ rate U (s*k) := by
    refine (S.totalRate_le hs hs0 hk r v).trans ?_
    have ht := hu.rate_bound (mul_nonneg hs0 hk0)
    simp only [mul_one] at ht
    exact le_trans (by gcongr) ht
  refine ⟨htot,fun l => ?_⟩
  have he : 0 ≤ e := (sub_nonneg.mpr hB).trans hcap
  have hUM : U ≤ M := by unfold cutoff at hM; linarith [hu.one_le]
  have hN : (S.N : ℝ) ≤ M := by linarith [hu.dim,Nat.cast_nonneg (α:=ℝ) S.p]
  have hp : (S.p : ℝ) ≤ M := by linarith [hu.dim,Nat.cast_nonneg (α:=ℝ) S.N]
  have hr (c : Fin S.N) : |r c| ≤ M :=
    (single_le_sum (f := fun c => |r c|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans
      (hr'.trans hM)
  have hv (j : Fin S.p) : |v j| ≤ M :=
    (single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (hv'.trans hM)
  have hc := mag.count_error (rate_ge_one hu.one_le (mul_nonneg hs0 hk0)) hB hcap r v htot
    (D:=D) hL (mag.optWeight_error he (hu.one_le.trans hUM) hmag hN hp hq hr hv) l
  simpa [Fintype.card_prod, pow_two] using hc

-- Sketch: use the shared grid_options_bound and charge the two
-- summands to the two separate selection allowances.
theorem sampling_noise (hu : Initial S rs vs U)
    (b : TrialBudget S U s k Y radius LF η ζ ε Lc D K)
    (hr : S.Dom r) (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (resp : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    {E : ℝ} (he : 0 ≤ E)
    (hsmall : E * ((S.p + S.q : ℝ) * (2*(2048*U)^2)) ≤ allowance ζ K) :
    (((D+1 : ℝ)*(Lc+2) + (D : ℝ)^2*E) / Fintype.card (Fin D × Fin D)) *
      (∑ l, (S.lyap rs vs (S.optStep resp r v l).1 (S.optStep resp r v l).2 +
        S.lyap rs vs r v)) ≤ 2 * allowance ζ K := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast NeZero.pos D
  have hopt := S.grid_options_bound hu hr hlive resp hresp
  let C := (S.p + S.q : ℝ) * (2*(2048*U)^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsample : ((D+1 : ℝ)*(Lc+2) / (D:ℝ)^2) * C ≤ allowance ζ K := by
    refine le_trans ?_ b.sample
    calc
      _ ≤ (2*D*(Lc+2) / (D:ℝ)^2) * C := by
        gcongr
        linarith
      _ = numerator U S.p S.q Lc / D := by
        unfold C numerator
        field_simp
        ring
  have hden : (Fintype.card (Fin D × Fin D) : ℝ) = (D:ℝ)^2 := by
    simp [Fintype.card_prod,pow_two]
  rw [hden]
  calc
    _ ≤ (((D+1 : ℝ)*(Lc+2) + (D:ℝ)^2*E) / (D:ℝ)^2) * C :=
      mul_le_mul_of_nonneg_left hopt (by positivity)
    _ = ((D+1 : ℝ)*(Lc+2) / (D:ℝ)^2) * C + E*C := by field_simp
    _ ≤ 2 * allowance ζ K := by linarith

end BlockFlow.Ipm.Nonlinear.Cap.Stored

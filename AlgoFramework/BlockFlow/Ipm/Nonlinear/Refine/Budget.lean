import BlockFlow.Ipm.Nonlinear.Refine.TrialBound
import BlockFlow.Ipm.Nonlinear.Refine.Region
import BlockFlow.Rbcd.Budget.Accuracy
import BlockFlow.Rbcd.Budget.Noise
import BlockFlow.Rbcd.Budget.Rate

/-!
# Retry budget for arbitrary block dimensions

Paper §5.2. Block width affects the total-rate cap and hence the
step count. Residual conversion and the perturbation budget still
use the actual row-mass bound.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open Engine.Independent BlockFlow.Rbcd BlockFlow.Algo Finset
open BlockFlow.Rbcd.Budget

/-- Choices made before a trial. The allowed draw size and local tolerance
both depend on the actual step count, including any padding. -/
structure TrialBudget (S : SaddleSystem) (U s k Y radius LF η ζ ε : ℝ)
    (Lc D K : ℕ) : Prop where
  target : 0 < η
  gap : 0 < ζ
  gap_le : ζ ≤ accuracy Y radius η LF s
  error : 0 ≤ ε
  error_le : ε ≤ localError ζ K (SaddleSystem.lam Y s)
  bits : 2 ^ drawBits U ζ S.p S.q Lc K ≤ D
  length : steps U (s*k) S.mu ζ ≤ K

variable {S : SaddleSystem}
  {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ}
  {resp approx : Response S}
  {U s k Y radius LF η ζ ε : ℝ} {Lc D K : ℕ}

-- Sketch: Enlarging the draw alphabet only decreases the uniform error bound.
theorem TrialBudget.sample (b : TrialBudget S U s k Y radius LF η ζ ε Lc D K) :
    numerator U S.p S.q Lc / D ≤ allowance ζ K := by
  have hd : (2 : ℝ) ^ drawBits U ζ S.p S.q Lc K ≤ D := by exact_mod_cast b.bits
  exact le_trans (div_le_div_of_nonneg_left (by unfold numerator; positivity)
    (by positivity) hd) (draws_suffice b.gap _ _ _ _)

-- Sketch: Each starting coordinate is bounded by the common norm bound U.
private theorem coords {n m : ℕ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hn : (∑ i, |x i|) + ∑ j, |y j| ≤ U) (hU : 0 ≤ U) (hY : cutoff U ≤ Y) :
    ∀ i, |x i| ≤ Y := by
  intro i
  have hx : |x i| ≤ ∑ k, |x k| :=
    single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (mem_univ _)
  have hy : 0 ≤ ∑ j, |y j| := sum_nonneg fun _ _ => abs_nonneg _
  unfold cutoff at hY
  linarith

variable [NeZero D]

/-- Probability of a failed check on the implemented two-level sampler. -/
-- Sketch: The local radius follows from the selected gap. Bound each of
-- the two contributions to drift, then use the stopped contraction bound.
theorem attempt_quarter (hsol : S.IsSolution rs vs)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    (h : Initial S rs vs U) (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hk : ∀ i, (S.blockDim i : ℝ) ≤ k) (hk0 : 0 ≤ k)
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ Lc)
    (r : Region S rs resp approx (cutoff U) Y ε LF radius)
    (b : TrialBudget S U s k Y radius LF η ζ ε Lc D K) :
    (Law.uniform (Fin K → Fin D × Fin D)).event
      (fun g => attempt S approx η (rate U (s*k)) (cutoff U) D K g = none) ≤
        (1 / 4 : ℚ) := by
  have hU := h.one_le
  have hu : 0 ≤ U := by linarith
  have hY : 0 ≤ Y := le_trans (by unfold cutoff; positivity) r.cover
  have ht := threshold_le h.norm h.dim
  have hδ := (distance_le hY r.radius_pos b.target r.lip_nonneg hs0 b.gap_le).trans
    (min_le_left _ _)
  have hη := residual_le hY r.radius_pos b.target r.lip_nonneg hs0 S.mu_le_one b.gap_le
  have hrate := h.rate_bound (mul_nonneg hs0 hk0)
  simp only [mul_one] at hrate
  have hp := attempt_fail_le S approx hsol resp hresp (D := D) (K := K) hs hs0 hk hk0 hrate
    (lt_of_lt_of_le (by linarith) ht) b.gap hY b.error r.cover hL
    (coords h.norm hu r.cover) (coords (by rw [add_comm]; exact h.norm :
      (∑ j, |vs j|) + ∑ c, |rs c| ≤ U) hu r.cover) r.domain r.off r.bounds r.close
    (fun x hx hx' => r.lip x hx fun c => (hx' c).trans hδ) hη
  have hn := sampling_le hu h.norm (by positivity) h.dim (by positivity)
    (NeZero.pos D) S.p S.q Lc
  have hΛ : 0 ≤ SaddleSystem.lam Y s := by unfold SaddleSystem.lam; positivity
  have hρ := drift_le b.gap hΛ (hn.trans b.sample) b.error_le
  have hζ : ζ ≤ U := b.gap_le.trans ((min_le_left _ _).trans hU)
  have hfail := failure_le hU (mul_nonneg hs0 hk0) S.mu_pos S.mu_le_one b.gap hζ h.lyap ht b.length hρ
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hp.trans hfail

-- Sketch: Apply the independent retry law to the per-attempt estimate.
theorem solve_almost (hsol : S.IsSolution rs vs)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    (h : Initial S rs vs U) (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hk : ∀ i, (S.blockDim i : ℝ) ≤ k) (hk0 : 0 ≤ k)
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ Lc)
    (r : Region S rs resp approx (cutoff U) Y ε LF radius)
    (b : TrialBudget S U s k Y radius LF η ζ ε Lc D K) (t : ℕ) :
    Engine.Almost (tape D K t)
      (fun gs => ∃ z, result S approx η (rate U (s*k)) (cutoff U) D K gs = some z ∧
        Passes S η z) (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) :=
  almost_of_failure S approx η _ _ D K t (attempt_quarter hsol hresp h hs hs0 hk hk0 hL r b)

end BlockFlow.Ipm.Nonlinear.Refine

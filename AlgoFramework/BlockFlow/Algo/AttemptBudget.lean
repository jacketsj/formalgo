import BlockFlow.Algo.AttemptBound
import BlockFlow.Algo.AttemptRegion
import BlockFlow.Rbcd.Budget.Accuracy
import BlockFlow.Rbcd.Budget.Noise
import BlockFlow.Rbcd.Budget.Rate

/-!
# L5: a uniform bound for the actual solver tape

Paper §5.2, stopping and repeated solves. Combine the Lyapunov estimate,
sampling error and response analysis. Bounds may be rounded outwards so
that one tape type can serve all calls in an adaptive driver. The exact
solution and response witness occur only in proofs.
-/

namespace BlockFlow.Algo

open Engine.Independent BlockFlow.Rbcd BlockFlow.Impl Finset
open BlockFlow.Rbcd.Budget

/-- Choices made before a trial. The allowed draw size and local tolerance
both depend on the actual step count, including any padding. -/
structure TrialBudget (S : SaddleSystem) (U s Y radius LF η ζ ε : ℝ)
    (Lc D K : ℕ) : Prop where
  target : 0 < η
  gap : 0 < ζ
  gap_le : ζ ≤ accuracy Y radius η LF s
  error : 0 ≤ ε
  error_le : ε ≤ localError ζ K (SaddleSystem.lam Y s)
  bits : 2 ^ drawBits U ζ S.p S.q Lc K ≤ D
  length : steps U s S.mu ζ ≤ K

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}
  {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ}
  {resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ}
  {U s Y radius LF η ζ ε : ℝ} {Lc D K nUp nDown nBis : ℕ}

-- Sketch: Enlarging the draw alphabet only decreases the uniform error bound.
theorem TrialBudget.sample (b : TrialBudget S U s Y radius LF η ζ ε Lc D K) :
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
theorem attempt_quarter (hd : d.Rep S) (hsol : S.IsSolution rs vs)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    (h : Initial S rs vs U) (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ Lc)
    (r : AttemptRegion S d rs resp (cutoff U) Y ε LF radius nUp nDown nBis)
    (b : TrialBudget S U s Y radius LF η ζ ε Lc D K) :
    (Law.uniform (Fin K → Fin D × Fin D)).event
      (fun g => attemptVal S d η (rate U s) (cutoff U) D nUp nDown nBis K g = none) ≤
        (1 / 4 : ℚ) := by
  have hU := h.one_le
  have hu : 0 ≤ U := by linarith
  have hY : 0 ≤ Y := le_trans (by unfold cutoff; positivity) r.cover
  have ht := threshold_le h.norm h.dim
  have hδ := (distance_le hY r.radius_pos b.target r.lip_nonneg hs0 b.gap_le).trans
    (min_le_left _ _)
  have hη := residual_le hY r.radius_pos b.target r.lip_nonneg hs0 S.mu_le_one b.gap_le
  have hp := attempt_fail_le S d hd hsol resp hresp (D := D) (K := K) hs hs0 (h.rate_bound hs0)
    (lt_of_lt_of_le (by linarith) ht) b.gap hY b.error r.cover hL
    (coords h.norm hu r.cover) (coords (by rw [add_comm]; exact h.norm :
      (∑ j, |vs j|) + ∑ c, |rs c| ≤ U) hu r.cover) r.domain r.bounds r.close
    (fun x hx hx' => r.lip x hx fun c => (hx' c).trans hδ) hη
  have hn := sampling_le hu h.norm (by positivity) h.dim (by positivity)
    (NeZero.pos D) S.p S.q Lc
  have hΛ : 0 ≤ SaddleSystem.lam Y s := by unfold SaddleSystem.lam; positivity
  have hρ := drift_le b.gap hΛ (hn.trans b.sample) b.error_le
  have hζ : ζ ≤ U := b.gap_le.trans ((min_le_left _ _).trans hU)
  have hfail := failure_le hU hs0 S.mu_pos S.mu_le_one b.gap hζ h.lyap ht b.length hρ
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hp.trans hfail

/-- A retry tape of length t gives failure probability at most 4⁻ᵗ. -/
-- Sketch: Each entry of this tape is an independent complete trial.
theorem solve_budget (hd : d.Rep S) (hsol : S.IsSolution rs vs)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    (h : Initial S rs vs U) (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ Lc)
    (r : AttemptRegion S d rs resp (cutoff U) Y ε LF radius nUp nDown nBis)
    (b : TrialBudget S U s Y radius LF η ζ ε Lc D K) (t : ℕ) :
    (Law.uniform (Fin K → Fin D × Fin D)).probability t
      (fun gs => solveVal S d η (rate U s) (cutoff U) D nUp nDown nBis K gs = none) ≤
        (1 / 4 : ℚ) ^ t :=
  solveVal_none S d η _ _ D _ _ _ K t (attempt_quarter hd hsol hresp h hs hs0 hL r b)

end BlockFlow.Algo

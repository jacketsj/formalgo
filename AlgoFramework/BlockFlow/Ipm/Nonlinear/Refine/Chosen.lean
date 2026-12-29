import BlockFlow.Ipm.Nonlinear.Refine.Approx
import BlockFlow.Ipm.Nonlinear.Refine.Plan

/-!
# Uniform response caps and chosen block tolerance

Paper §5.2. The initial near-linear budget pays for the exact one-step
norm. Inexact responses need only stay in this primal box and satisfy
the selected block residual tolerance. The shared price cap then follows.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow.Rbcd BlockFlow.Rbcd.Budget Finset

/-- Upper bound for the primal coordinates of exact block responses. -/
def responseBound (U : ℝ) : ℝ := 7 * (U + cutoff U)

/-- Common magnitude bound for the response and corrected prices. -/
def priceBound (U : ℝ) : ℝ := 2 * (1 + responseBound U)

-- Sketch: Substitute the cutoff and use U ≥ 0.
theorem responseBound_nonneg {U : ℝ} (hU : 0 ≤ U) : 0 ≤ responseBound U := by
  unfold responseBound cutoff
  positivity

-- Sketch: A price cap dominates both the stopping region and the responses.
theorem cutoff_le_priceBound {U : ℝ} (hU : 0 ≤ U) : cutoff U ≤ priceBound U := by
  unfold priceBound responseBound cutoff
  linarith

-- Sketch: The Lyapunov gap is at most one, while the two denominators
-- of the local response allowance are at least one.
theorem plan_error_le_one (S : SaddleSystem) {U s k Y radius LF η : ℝ} (Lc : ℕ)
    (hY : 0 ≤ Y) (hs : 0 ≤ s) :
    (plan S U s k Y radius LF η Lc).error ≤ 1 := by
  unfold plan localError allowance
  dsimp only
  have hζ : accuracy Y radius η LF s ≤ 1 := min_le_left _ _
  have hK : (1 : ℝ) ≤ 64 * ((steps U (s*k) S.mu (accuracy Y radius η LF s) : ℝ) + 1) := by
    linarith [Nat.cast_nonneg (α := ℝ) (steps U (s*k) S.mu (accuracy Y radius η LF s))]
  have hΛ : 1 ≤ 1 + SaddleSystem.lam Y s := by
    unfold SaddleSystem.lam
    linarith [show 0 ≤ 4 * Y * (1 + (1 + Y) * s) by positivity]
  apply (div_le_one (by linarith : 0 < 1 + SaddleSystem.lam Y s)).mpr
  apply le_trans _ hΛ
  apply (div_le_one (by linarith : 0 < 64 * ((steps U (s*k) S.mu
    (accuracy Y radius η LF s) : ℝ) + 1))).mpr
  exact hζ.trans hK

/-- A coordinatewise residual tolerance sufficient for a block with
width at most k, in the prescribed primal box. -/
noncomputable def rootError (U : ℝ) (k : ℕ) (p : Plan) : ℝ :=
  p.error / ((1 + responseBound U) * max 1 (k : ℝ))

-- Sketch: The error allowance is positive and both denominator factors
-- are positive.
theorem rootError_pos {S : SaddleSystem} {U s Y radius LF η : ℝ} {k Lc : ℕ}
    (hU : 0 ≤ U) (hY : 0 ≤ Y) (hradius : 0 < radius)
    (hη : 0 < η) (hLF : 0 ≤ LF) (hs : 0 ≤ s) :
    0 < rootError U k (plan S U s k Y radius LF η Lc) := by
  have hζ := accuracy_pos hY hradius hη hLF hs
  have hΛ : 0 ≤ SaddleSystem.lam Y s := by unfold SaddleSystem.lam; positivity
  have hM := responseBound_nonneg hU
  unfold rootError plan
  dsimp only
  exact div_pos (localError_pos hζ hΛ _) (mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

-- Sketch: Use Initial.dim in the one-step bound and the common
-- stopping cap. No approximation conditions are needed.
theorem exact_region_chosen {S : SaddleSystem} {rs vs} {U s radius LF η : ℝ} {k Lc : ℕ}
    (h : Initial S rs vs U)
    {resp : Response S}
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    (hradius : 0 < radius) (hη : 0 < η) (hLF : 0 ≤ LF) (hs : 0 ≤ s)
    (hlip : ∀ r, S.Dom r → (∀ c, |r c - rs c| ≤ radius) →
      ∀ δ', (∀ c, |r c - rs c| ≤ δ') → ∀ c, |S.F r c - S.F rs c| ≤ LF * δ') :
    Region S rs resp resp (cutoff U) (priceBound U)
      (plan S U s k (priceBound U) radius LF η Lc).error LF radius := by
  have hU : 0 ≤ U := by linarith [h.one_le]
  have hBY := cutoff_le_priceBound hU
  have hY : 0 ≤ priceBound U := le_trans (by unfold cutoff; positivity) hBY
  have hM := responseBound_nonneg hU
  have hbound : 7 * (S.N + S.p + cutoff U) ≤ priceBound U := by
    unfold priceBound responseBound at *
    linarith [h.dim]
  exact Region.of_exact hresp hBY hbound
    (plan_budget S Lc hY hradius hη hLF hs).error hLF hradius hlip

-- Sketch: The root tolerance compensates for the block width and the
-- conversion from equation residual to response distance.
theorem approx_region_chosen {S : SaddleSystem} {rs vs} {U s radius LF η : ℝ} {k Lc : ℕ}
    (h : Initial S rs vs U) (hk : ∀ i, S.blockDim i ≤ k) (hk1 : 1 ≤ k)
    {resp approx : Response S}
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    (hradius : 0 < radius) (hη : 0 < η) (hLF : 0 ≤ LF) (hs : 0 ≤ s)
    (ha :
      let p := plan S U s k (priceBound U) radius LF η Lc
      ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < cutoff U → ∀ i,
        S.IsApproxBlockResponse r v i (rootError U k p) (approx r v i) ∧
          ∀ c, |approx r v i c| ≤ responseBound U)
    (hlip : ∀ r, S.Dom r → (∀ c, |r c - rs c| ≤ radius) →
      ∀ δ', (∀ c, |r c - rs c| ≤ δ') → ∀ c, |S.F r c - S.F rs c| ≤ LF * δ') :
    Region S rs resp approx (cutoff U) (priceBound U)
      (plan S U s k (priceBound U) radius LF η Lc).error LF radius := by
  let p := plan S U s k (priceBound U) radius LF η Lc
  have hU : 0 ≤ U := by linarith [h.one_le]
  have hBY := cutoff_le_priceBound hU
  have hY : 0 ≤ priceBound U := le_trans (by unfold cutoff; positivity) hBY
  have hM := responseBound_nonneg hU
  have hbound : 7 * (S.N + S.p + cutoff U) ≤ responseBound U := by
    unfold responseBound
    linarith [h.dim]
  have hb := plan_budget S (U := U) (k := (k : ℝ)) Lc hY hradius hη hLF hs
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have htol : (1 + responseBound U) * (k : ℝ) * rootError U k p ≤ p.error := by
    unfold rootError
    rw [max_eq_right hk1']
    have hd : 0 < (1 + responseBound U) * (k : ℝ) := by positivity
    rw [mul_div_cancel₀ _ hd.ne']
  exact Region.of_approx hresp hBY hM le_rfl hbound
    (fun i => by exact_mod_cast hk i)
    (rootError_pos hU hY hradius hη hLF hs).le hb.error
    (plan_error_le_one S Lc hY hs) htol hLF hradius ha hlip

end BlockFlow.Ipm.Nonlinear.Refine

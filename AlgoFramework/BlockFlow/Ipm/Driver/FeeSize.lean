import BlockFlow.Ipm.Driver.TrialCaps
import BlockFlow.Algo.Trial

/-!
# L4/L5: per-request fee under the scalar plan

Paper §5.2. Each solver request scans at most the row support,
updates a logarithmic-depth sum tree, or performs a bounded scalar
search. Column selection uses a logarithmic search in the stored
prefix table. The existing maxFee expression therefore fits
C(k)(rowMass+1)(hCost+1)ceil(log₂ R).
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo

/-- A natural logarithm of a polynomially bounded count is logarithmic
in the input scale. -/
-- Sketch: Cast the polynomial bound to an integer power of two, then
-- use monotonicity of Nat.log and Nat.log_pow.
theorem natLog2_le_scale {R : ℝ} {x k : ℕ} (hx : (x : ℝ) ≤ dyadicScale R ^ k) :
    Nat.log 2 x ≤ k * scaleBits R := by
  rw [dyadicScale_pow] at hx
  have hn : x ≤ 2 ^ (k * scaleBits R) := by exact_mod_cast hx
  have h := Nat.log_mono_right (b := 2) hn
  rwa [Nat.log_pow (by decide : 1 < 2)] at h

/-- An explicit logarithmic bound on the actual maximum request fee. -/
-- Sketch: Both the sum tree and column prefix search have dimension
-- at most 2U≤B^(k+21). The three local search counts sum to at
-- most (48k+1964) bits. Collect these terms in maxFee.
theorem maxFee_le_scale {S : SaddleSystem} {plan : SolvePlan} {R U : ℝ}
    {k rowMass hCost : ℕ} (hR : 2 ≤ R) (hU : 1 ≤ U)
    (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hdrawdim : (S.p : ℝ) + S.q ≤ U)
    (hc : TrialCaps plan R k) :
    (maxFee S.p S.q hCost 8 rowMass S.N plan.nUp plan.nDown plan.nBis : ℝ) ≤
      (800 * (k : ℝ) + 33000) * ((rowMass : ℝ) + 1) * ((hCost : ℝ) + 1) * scaleBits R := by
  let B := dyadicScale R
  let b : ℝ := scaleBits R
  let c : ℝ := hCost
  let s : ℝ := rowMass
  let F := (s + 1) * (c + 1) * b
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 ≤ B := by linarith
  have hb1 : 1 ≤ b := by dsimp [b]; exact_mod_cast (show 1 ≤ scaleBits R from scaleBits_pos hR)
  have hb0 : 0 ≤ b := by linarith
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hU2 : 2 * U ≤ B ^ (k + 21) := by
    rw [show k + 21 = 1 + (k + 20) by omega]
    exact mul_le_power hB0 (by simpa using hB) hUB (by linarith)
  have hsizeTree : (nLeaves S.p S.q : ℝ) ≤ B ^ (k + 21) := by
    unfold nLeaves
    push_cast
    apply le_trans _ hU2
    linarith [Nat.cast_nonneg (α := ℝ) S.N]
  have hsizeCol : (S.N + 1 : ℕ) ≤ (B ^ (k + 21) : ℝ) := by
    push_cast
    apply le_trans _ hU2
    linarith [Nat.cast_nonneg (α := ℝ) S.p]
  have ht := natLog2_le_scale (R := R) hsizeTree
  have hl := natLog2_le_scale (R := R) hsizeCol
  have htR : (Nat.log 2 (nLeaves S.p S.q) : ℝ) ≤ ((k : ℝ) + 21) * b := by
    dsimp [b]
    exact_mod_cast ht
  have hlR : (Nat.log 2 (S.N + 1) : ℝ) ≤ ((k : ℝ) + 21) * b := by dsimp [b]; exact_mod_cast hl
  have hFee : (sFee S.p S.q : ℝ) ≤ 4 * ((k : ℝ) + 23) * b := by
    unfold sFee
    push_cast
    nlinarith only [htR, hb1]
  have hColLog : (Nat.log 2 (S.N + 1) : ℝ) + 2 ≤ ((k : ℝ) + 23) * b := by
    nlinarith only [hlR, hb1]
  have hUp : (plan.nUp : ℝ) ≤ ((k : ℝ) + 35) * b := by dsimp [b]; exact_mod_cast hc.up
  have hDown : (plan.nDown : ℝ) ≤ (4 * (k : ℝ) + 99) * b := by dsimp [b]; exact_mod_cast hc.down
  have hBis : (plan.nBis : ℝ) ≤ (43 * (k : ℝ) + 1830) * b := by dsimp [b]; exact_mod_cast hc.bis
  have hSearch : (plan.nUp : ℝ) + plan.nDown + plan.nBis ≤ (48 * (k : ℝ) + 1964) * b := by
    nlinarith only [hUp, hDown, hBis]
  have hHL : c + 1 ≤ (c + 1) * b := by
    simpa using mul_le_mul_of_nonneg_left hb1 (show 0 ≤ c + 1 by linarith)
  have hbHL : b ≤ (c + 1) * b := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ c + 1 by linarith) hb0
  have hHL1 : 1 ≤ (c + 1) * b := by linarith
  have hFeeHL : (sFee S.p S.q : ℝ) ≤ 4 * ((k : ℝ) + 23) * ((c + 1) * b) :=
    hFee.trans (mul_le_mul_of_nonneg_left hbHL (by positivity))
  have hfirstCoef : 4 * c + 4 * (sFee S.p S.q : ℝ) + 40 ≤
      (16 * (k : ℝ) + 412) * (c + 1) * b := by
    nlinarith only [hFeeHL, hHL, hHL1]
  have hfirst : (s + 1) * (4 * c + 4 * (sFee S.p S.q : ℝ) + 40) ≤
      (16 * (k : ℝ) + 412) * F := calc
    _ ≤ (s + 1) * ((16 * (k : ℝ) + 412) * (c + 1) * b) :=
      mul_le_mul_of_nonneg_left hfirstCoef (by linarith)
    _ = _ := by unfold F; ring
  have hHLF : (c + 1) * b ≤ F := by
    unfold F
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ s + 1 by linarith)
      (by positivity : 0 ≤ (c + 1) * b)
  have hbF : b ≤ F := hbHL.trans hHLF
  have hF1 : 1 ≤ F := hHL1.trans hHLF
  have hsearchFee : ((plan.nUp : ℝ) + plan.nDown + plan.nBis) * (c + 16) ≤
      (768 * (k : ℝ) + 31424) * F := calc
    _ ≤ ((48 * (k : ℝ) + 1964) * b) * (16 * (c + 1)) :=
      mul_le_mul hSearch (by linarith) (by linarith) (by positivity)
    _ = (768 * (k : ℝ) + 31424) * ((c + 1) * b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hHLF (by positivity)
  have hsample : 2 * (sFee S.p S.q : ℝ) +
      4 * ((Nat.log 2 (S.N + 1) : ℝ) + 2) ≤ (12 * (k : ℝ) + 276) * F := calc
    _ ≤ (12 * (k : ℝ) + 276) * b := by nlinarith only [hFee, hColLog]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbF (by positivity)
  have hExtra : (22 : ℝ) ≤ 22 * F := by linarith
  unfold maxFee
  push_cast
  change (s + 1) * (4 * c + 4 * (sFee S.p S.q : ℝ) + 40) + 2 +
      ((plan.nUp : ℝ) + plan.nDown + plan.nBis) * (c + 8 + 8) +
      2 * (sFee S.p S.q : ℝ) + 4 * ((Nat.log 2 (S.N + 1) : ℝ) + 2) + 20 ≤ _
  have hsum := add_le_add (add_le_add hfirst hsearchFee) (add_le_add hsample hExtra)
  have heq : (c + 8 + 8) = c + 16 := by ring
  rw [heq]
  calc
    _ ≤ ((16 * (k : ℝ) + 412) + (768 * (k : ℝ) + 31424) +
          (12 * (k : ℝ) + 276) + 22) * F := by nlinarith only [hsum]
    _ ≤ (800 * (k : ℝ) + 33000) * F := mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    _ = _ := by unfold F; ring

end BlockFlow.Ipm.Driver

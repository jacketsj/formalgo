import BlockFlow.Word.ProbeSize.Abstract
import BlockFlow.Ipm.Nonlinear.Cache.Live.Stored
import BlockFlow.Ipm.Nonlinear.Size.Precision
import BlockFlow.Applications.Circuit.Local.GuardedAt

/-!
# WP1e: the probe accuracy is inverse polynomial

Plan §6b, "WP3 probe precision". Every factor of `probeAccuracyAt` is
polynomial or inverse polynomial in the dyadic input scale `B`, so the
circuit precision of the block step is logarithmic. The envelope
`ParameterEnvelope c j` follows from `q ≤ Bʲ` and `overlap ≤ Bʲ`
(`Size.parameter_envelope`). The bound holds at every state `(r, v)`,
live or not: the block rate enters only through `1/rate ≤ 1`, and an
empty fiber makes both coefficients vanish.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache.Live

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
open BlockFlow.Rbcd BlockFlow.Rbcd.BlockSolver BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Size BlockFlow.Gen BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear.Cache.Live.ProbeSize BlockFlow.Rbcd.Budget

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ) {j : ℕ} (e : ParameterEnvelope c j)
include e

/-- The probe accuracy at any response tolerance `B⁻ᵃ ≤ ω ≤ 1`. -/
theorem probeAccuracyAt_lower {a l : ℕ} (hk : k ≤ I.m) (i : Fin c.saddle.q)
    (index : Fiber c.saddle i ≃ Fin l) {ω : ℝ} (hω : 1 / dyadicScale d.R ^ a ≤ ω)
    (hω1 : ω ≤ 1) (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) :
    1 / dyadicScale d.R ^ (2 * a + 54 * j + 1685) ≤ probeAccuracyAt c k i index ω r v := by
  let x := dyadicScale d.R
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hU0 : 1 ≤ initialBound c := initialBound_one c
  have hRpos := radius_pos c
  have hRle : R c ≤ x ^ (j + 31) := response_power c e
  have hρ : 1 / x ^ (5 * j + 134) ≤ margin c k := by
    have h := (block_regularity c e hk).1
    have h2 := div_ge_inv_power (B := x) (a := 5 * j + 133) (b := 1) hx0 (by norm_num)
      (x := blockRadius c k) (y := 2) h (by simpa using hx)
    unfold margin
    exact h2
  have hL0 : 0 ≤ blockLip c k := by
    unfold blockLip Local.lip Local.modulus Local.growth baseCost
    have hα := c.hyp.α_pos
    have hL := zero_lt_one.trans_le d.curvature.1
    have hε := d.eps_pos
    have hb := blockProgress_nonneg c k
    positivity
  have hL1 : blockLip c k ≤ x ^ (15 * j + 398) := (block_regularity c e hk).2
  -- dimension bounds
  obtain ⟨rs, vs, _, hu⟩ := call_initial c
  have hN : (c.saddle.N : ℝ) ≤ x ^ (j + 20) :=
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hu.dim).trans e.U_upper
  have hl : (l : ℝ) ≤ x ^ (j + 20) := by
    have h1 : l ≤ c.saddle.N := by
      have := Fintype.card_subtype_le (α := Fin c.saddle.N) (fun a => c.saddle.blk a = i)
      rw [Fintype.card_fin] at this
      have h2 : Fintype.card (Fiber c.saddle i) = l := by
        rw [Fintype.card_congr index, Fintype.card_fin]
      simpa [Fiber, h2] using this
    exact (Nat.cast_le.mpr h1).trans hN
  have hK0 : 0 < BlockSolver.slope c.saddle i (blockLip c k) := BlockSolver.slope_pos c.saddle i hL0
  have hK : BlockSolver.slope c.saddle i (blockLip c k) ≤ x ^ (16 * j + 421) := by
    unfold BlockSolver.slope
    have hc : (Fintype.card (Axis c.saddle i) : ℝ) ≤ x ^ (j + 22) := by
      have h1 : Fintype.card (Axis c.saddle i) ≤ 2 + c.saddle.N := by
        unfold Axis
        rw [Fintype.card_sum, Fintype.card_bool]
        have := Fintype.card_subtype_le (α := Fin c.saddle.N) (fun a => c.saddle.blk a = i)
        rw [Fintype.card_fin] at this
        exact Nat.add_le_add_left (by simpa [Fiber] using this) 2
      have h2 : (Fintype.card (Axis c.saddle i) : ℝ) ≤ 2 + c.saddle.N := by exact_mod_cast h1
      have h3 : (3 : ℝ) ≤ x ^ 2 := constant_le_power hx (by norm_num)
      calc _ ≤ 2 + (c.saddle.N : ℝ) := h2
        _ ≤ 3 * x ^ (j + 20) := by linarith [one_le_pow' hx (j + 20)]
        _ ≤ x ^ 2 * x ^ (j + 20) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; omega
    have h1L : 1 + blockLip c k ≤ x ^ (15 * j + 399) :=
      add_le_power_succ hx (one_le_pow' hx _) hL1
    have := mul_le_power hx0.le hc h1L (by linarith)
    exact this.trans (pow_le_pow_right₀ hx1 (by omega))
  -- the retained radius
  have hμ : 1 / x ^ (j + 32) ≤ 1 / (1 + R c) := by
    apply one_div_le_one_div_of_le (by linarith)
    have := add_le_power_succ hx (one_le_pow' hx (j + 31)) hRle
    exact this
  have hω3 : 1 / x ^ (a + 2) ≤ ω / 3 := by
    have := div_ge_inv_power (B := x) (a := a) (b := 2) hx0 (by norm_num) hω
      (constant_le_power hx (by norm_num) : (3 : ℝ) ≤ x ^ 2)
    exact this
  have hT : 1 / x ^ (a + 38 * j + 1011) ≤
      retained c.saddle i (R c) (ω / 3) (margin c k) (blockLip c k) := by
    have := retained_lower (x := x) (p := 5 * j + 134) (k := 16 * j + 421) (q := a + 2)
      (m := j + 32) hx hρ hK0 hK hω3 hμ
    have key : 1 / x ^ ((j + 32) + (5 * j + 134) + (a + 2) + 2 * (16 * j + 421) + 1) ≤
        retained c.saddle i (R c) (ω / 3) (margin c k) (blockLip c k) := by
      unfold retained
      exact this
    exact (inv_power_le_of_le hx (by omega)).trans key
  -- the coefficients
  have hω0 : 0 < ω := lt_of_lt_of_le (by positivity) hω
  obtain ⟨hη, hA0', hC0', -, -⟩ := probeAccuracyAt_bounds c k i index ω hω0 r v
  have hA0 : 0 ≤ absCoeff c k i index r v :=
    (mul_nonneg_iff_of_pos_right hη).mp hA0'
  have hC0 : 0 ≤ relCoeff c k i index := (mul_nonneg_iff_of_pos_right hη).mp hC0'
  have hε := d.eps_pos
  have hα := c.hyp.α_pos
  have hh0 := c.hyp.h_pos
  have hG0 : 0 ≤ baseCost c := by unfold baseCost; positivity
  have hg : 2 * j + 35 = 2 * j + 35 := rfl
  have hG : baseCost c ≤ x ^ (2 * j + 35) :=
    (baseCost_power c).trans (pow_le_pow_right₀ hx1 (by omega))
  have hL0' : 0 < d.L := zero_lt_one.trans_le d.curvature.1
  have hU0' : 0 ≤ initialBound c := by linarith
  have hP0 : 0 ≤ P c := by unfold P; positivity
  have hLx : d.L ≤ x := curvature_power (d := d)
  have hP : P c ≤ x ^ (2 * j + 35) := by
    have h6 : (6 : ℝ) ≤ x ^ 3 := constant_le_power hx (by norm_num)
    have hL5 : 5 * d.L + 1 ≤ x ^ 4 := by
      calc 5 * d.L + 1 ≤ 6 * x := by linarith
        _ ≤ x ^ 3 * x := mul_le_mul_of_nonneg_right h6 hx0.le
        _ = _ := by ring
    have t1 : (5 * d.L + 1) * baseCost c ≤ x ^ (4 + 10) :=
      mul_le_power hx0.le hL5 (baseCost_power c) hG0
    have t2 : (I.m : ℝ) + 1 ≤ x ^ 2 :=
      add_le_power_succ (a := 1) hx (by simpa using d.data.edges_le.trans (le_dyadicScale d.R))
        (by simpa using hx1)
    have hh4 : c.params.h ≤ x ^ 4 := e.parameters.h_upper.trans (constant_le_power hx (by norm_num))
    have t3 : c.params.alpha * c.params.h * initialBound c ≤ x ^ ((j + 6 + 4) + (j + 20)) :=
      mul_le_power hx0.le (mul_le_power hx0.le e.parameters.alpha_upper hh4 hh0.le)
        e.U_upper (by linarith)
    have lift : ∀ {y : ℝ} {n : ℕ}, y ≤ x ^ n → n ≤ 2 * j + 33 → y ≤ x ^ (2 * j + 33) :=
      fun hy hn => hy.trans (pow_le_pow_right₀ hx1 hn)
    have s12 := add_le_power_succ hx (lift t1 (by omega)) (lift t2 (by omega))
    have s3 := add_le_power_succ (a := 2 * j + 34) hx s12
      (t3.trans (pow_le_pow_right₀ hx1 (by omega)))
    unfold P
    exact s3.trans (pow_le_pow_right₀ hx1 (by omega))
  have hT0 : (I.m : ℝ) + 1 ≤ x ^ (2 * j + 35) :=
    (add_le_power_succ (a := 1) hx (by simpa using d.data.edges_le.trans (le_dyadicScale d.R))
      (by simpa using hx1)).trans (pow_le_pow_right₀ hx1 (by omega))
  have hD : R c + (2 * overlap + 3) * R c ≤ x ^ (2 * j + 35) := by
    have ho : (2 * (overlap : ℝ) + 3) ≤ x ^ (j + 3) := by
      have := add_le_power_succ hx e.rowMass
        (show (2 : ℝ) ≤ x ^ (j + 2) from
          hx.trans (by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ j + 2 by omega)))
      linarith
    have t1 : (2 * (overlap : ℝ) + 3) * R c ≤ x ^ ((j + 3) + (j + 31)) :=
      mul_le_power hx0.le ho hRle hRpos.le
    have t0 : R c ≤ x ^ ((j + 3) + (j + 31)) :=
      hRle.trans (pow_le_pow_right₀ hx1 (by omega))
    exact (add_le_power_succ hx t0 t1).trans (pow_le_pow_right₀ hx1 (by omega))
  have hsh : (src c i index).h = c.params.h := rfl
  have hsα : (src c i index).alpha = c.params.alpha := rfl
  have hh : 1 / x ^ 85 ≤ (src c i index).h := hsh ▸ e.parameters.h_lower
  have hh4 : (src c i index).h ≤ x ^ 4 := hsh ▸
    e.parameters.h_upper.trans (constant_le_power hx (by norm_num))
  have hαs : 1 ≤ (src c i index).alpha := hsα ▸ e.parameters.alpha_lower
  have hRn : 0 ≤ R c := hRpos.le
  have hD0 : 0 ≤ R c + (2 * overlap + 3) * R c := by positivity
  have hAbs : absCoeff c k i index r v ≤ x ^ (15 * j + 637) := by
    unfold absCoeff
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · have : (l : ℝ) = 0 := by exact_mod_cast hl0
      rw [this, zero_mul]
      positivity
    · have hrate := rate_ge_one c.saddle i r v (index.symm ⟨0, hlpos⟩)
      have hf := absFee_le (src c i index) hx hh hh4 hαs hrate hρ hRn hRle hl
        hG0 hG hG0 hG hP0 hP (by positivity) hT0 hD0 hD
      calc (l : ℝ) * _ ≤ (l : ℝ) * x ^ (263 + 2 * (5 * j + 134) + (2 * j + 35) + (j + 20) + (j + 31)) :=
            mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg l)
        _ ≤ x ^ (j + 20) * x ^ (263 + 2 * (5 * j + 134) + (2 * j + 35) + (j + 20) + (j + 31)) :=
            mul_le_mul_of_nonneg_right hl (by positivity)
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hx1 (by omega)
  have hRel : relCoeff c k i index ≤ x ^ (15 * j + 637) := by
    unfold relCoeff
    have hf := relFee_le (src c i index) hx hh hh4 hρ hRn hRle hl
    calc (l : ℝ) * _ ≤ (l : ℝ) * x ^ (89 + (5 * j + 134) + (j + 20) + (j + 31)) :=
          mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg l)
      _ ≤ x ^ (j + 20) * x ^ (89 + (5 * j + 134) + (j + 20) + (j + 31)) :=
          mul_le_mul_of_nonneg_right hl (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hx1 (by omega)
  have := probe_core (x := x) (ω := ω) (a := a) (t := a + 38 * j + 1011) (r := j + 31)
    (s := 15 * j + 637) hx hω hω1 hT hRpos hRle hA0 hAbs hC0 hRel
  unfold probeAccuracyAt
  exact (inv_power_le_of_le hx (by omega)).trans this

/-- The block tolerance never exceeds one. -/
theorem tolerance_le_one : tolerance c k ≤ 1 := by
  have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hY : 0 ≤ priceBound (initialBound c) := by
    unfold priceBound responseBound cutoff; positivity
  have hs : 0 ≤ (2 * overlap + 1 : ℝ) := by positivity
  have hlam : 0 ≤ SaddleSystem.lam (priceBound (initialBound c)) (2 * overlap + 1) := by
    unfold SaddleSystem.lam; positivity
  have hζ : 0 < (callPlan c k).gap := by
    exact accuracy_pos hY (callRadius_pos c) c.valid.eta_pos (callLip_nonneg c) hs
  have hζ1 : (callPlan c k).gap ≤ 1 := min_le_left _ _
  have herr : (callPlan c k).error ≤ 1 := by
    change allowance (callPlan c k).gap (callPlan c k).K /
      (1 + SaddleSystem.lam (priceBound (initialBound c)) (2 * overlap + 1)) ≤ 1
    have h1 : allowance (callPlan c k).gap (callPlan c k).K ≤ 1 := by
      unfold allowance
      refine (div_le_self hζ.le ?_).trans hζ1
      have := Nat.cast_nonneg (α := ℝ) (callPlan c k).K
      linarith
    exact (div_le_self (by unfold allowance; positivity) (by linarith)).trans h1
  have hM := responseBound_nonneg hU
  have hk' : (1 : ℝ) ≤ max 1 (k : ℝ) := le_max_left _ _
  unfold tolerance rootError
  rw [div_le_one (by positivity)]
  nlinarith

/-- The tightened local solver tolerance is inverse polynomial. -/
theorem storedTolerance_lower (hw : BlockWidth I k) (hk : k ≤ I.m) :
    1 / dyadicScale d.R ^ (56 * j + 1492) ≤ storedTolerance c k := by
  let x := dyadicScale d.R
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hρ := (block_regularity c e hk).1
  have hL0 : 0 ≤ blockLip c k := by
    unfold blockLip Local.lip Local.modulus Local.growth baseCost
    have hα := c.hyp.α_pos
    have hL := zero_lt_one.trans_le d.curvature.1
    have hε := d.eps_pos
    have hb := blockProgress_nonneg c k
    positivity
  have hL1 : 1 + blockLip c k ≤ x ^ (15 * j + 399) :=
    add_le_power_succ hx (one_le_pow' hx _) (block_regularity c e hk).2
  have hω : 1 / x ^ (40 * j + 1059) ≤ tolerance c k := rootError_lower c e hk
  have hωL : 1 / x ^ ((40 * j + 1059) + (15 * j + 399)) ≤ tolerance c k / (1 + blockLip c k) :=
    div_ge_inv_power hx0 (by linarith) hω hL1
  have hdc : 1 / x ^ (55 * j + 1458) ≤ BlockSolver.GridResponse.distanceCap (blockRadius c k)
      (blockLip c k) (tolerance c k) := by
    unfold BlockSolver.GridResponse.distanceCap
    refine le_min ((inv_power_le_of_le hx (by omega)).trans hρ)
      ((inv_power_le_of_le hx (by omega)).trans hωL)
  have hR1 : 1 + R c ≤ x ^ (j + 32) :=
    add_le_power_succ hx (one_le_pow' hx (j + 31)) (response_power c e)
  have hk1 : (k : ℝ) ≤ x ^ 1 := by
    simpa using (show (k : ℝ) ≤ I.m by exact_mod_cast hk).trans
      (d.data.edges_le.trans (le_dyadicScale d.R))
  have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast hw.1
  have hRn := (radius_pos c).le
  have hden : 2 * (1 + R c) * k ≤ x ^ (1 + (j + 32) + 1) := by
    have h2 : (2 : ℝ) ≤ x ^ 1 := by simpa using hx
    have := mul_le_power hx0.le (mul_le_power hx0.le h2 hR1 (by linarith)) hk1 (by linarith)
    exact this.trans (pow_le_pow_right₀ hx1 (by omega))
  unfold storedTolerance BlockSolver.GridResponse.solveTolerance
  have hk0 : (0 : ℝ) < k := by linarith
  have := div_ge_inv_power hx0 (by positivity) hdc hden
  exact (inv_power_le_of_le hx (by omega)).trans this

/-- The tightened local solver tolerance never exceeds one. -/
theorem storedTolerance_le_one (hw : BlockWidth I k) : storedTolerance c k ≤ 1 := by
  have hL0 : 0 ≤ blockLip c k := by
    unfold blockLip Local.lip Local.modulus Local.growth baseCost
    have hα := c.hyp.α_pos
    have hL := zero_lt_one.trans_le d.curvature.1
    have hε := d.eps_pos
    have hb := blockProgress_nonneg c k
    positivity
  have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast hw.1
  have hRn := (radius_pos c).le
  have hω := tolerance_le_one c k e
  have hdc : BlockSolver.GridResponse.distanceCap (blockRadius c k) (blockLip c k) (tolerance c k) ≤
      tolerance c k := by
    unfold BlockSolver.GridResponse.distanceCap
    refine (min_le_right _ _).trans (div_le_self (tolerance_pos c k).le (by linarith))
  have hd0 : 0 ≤ BlockSolver.GridResponse.distanceCap (blockRadius c k) (blockLip c k)
      (tolerance c k) := by
    unfold BlockSolver.GridResponse.distanceCap
    have hρ : 0 < blockRadius c k := by
      unfold blockRadius Local.radius
      positivity [c.hyp.h_pos, d.curvature.1, blockProgress_nonneg c k]
    have := tolerance_pos c k
    positivity
  unfold storedTolerance BlockSolver.GridResponse.solveTolerance
  refine (div_le_self hd0 (by nlinarith)).trans (hdc.trans hω)

/-- The probe accuracy at the tolerance used by the stored solver. -/
theorem probeAccuracyAt_stored_lower {l : ℕ} (hw : BlockWidth I k) (hk : k ≤ I.m)
    (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) :
    1 / dyadicScale d.R ^ (166 * j + 4669) ≤
      probeAccuracyAt c k i index (storedTolerance c k) r v := by
  have := probeAccuracyAt_lower c k e hk i index (storedTolerance_lower c k e hw hk)
    (storedTolerance_le_one c k e hw) r v
  have hx : 2 ≤ dyadicScale d.R := d.data.two_le.trans (le_dyadicScale d.R)
  exact (inv_power_le_of_le hx (by omega)).trans this

/-- The bit count chosen for a probe at the stored tolerance is logarithmic
when the circuit size bound `Q` is polynomial. -/
theorem precisionBits_stored_le {l b Q : ℕ} (hw : BlockWidth I k) (hk : k ≤ I.m)
    (hQ : (Q : ℝ) ≤ dyadicScale d.R ^ b)
    (i : Fin c.saddle.q) (index : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) :
    Applications.Circuit.Local.precisionBits Q
        (probeAccuracyAt c k i index (storedTolerance c k) r v) ≤
      (166 * j + 4 * b + 4678) * scaleBits d.R := by
  let x := dyadicScale d.R
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < x := by linarith
  have hη := probeAccuracyAt_stored_lower c k e hw hk i index r v
  set η := probeAccuracyAt c k i index (storedTolerance c k) r v
  have hmin : 1 / x ^ (166 * j + 4669) ≤ min 1 η :=
    le_min (by rw [div_le_one (pow_pos hx0 _)]; exact one_le_pow' hx _) hη
  have hinv := inv_le_power hx0 hmin
  have h512 : (512 : ℝ) ≤ x ^ 9 := constant_le_power hx (by norm_num)
  have hQ4 : (Q : ℝ) ^ 4 ≤ x ^ (b * 4) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 4
  have hnum : 512 * (Q : ℝ) ^ 4 ≤ x ^ (9 + b * 4) :=
    mul_le_power hx0.le h512 hQ4 (by positivity)
  have hdiv : 512 * (Q : ℝ) ^ 4 / min 1 η ≤ x ^ ((9 + b * 4) + (166 * j + 4669)) := by
    rw [div_eq_mul_one_div]
    have hm0 : 0 < min 1 η := lt_of_lt_of_le (by positivity) hmin
    exact mul_le_power hx0.le hnum hinv (by positivity)
  have hbits := scaleBits_le_mul_of_le_power hdiv
  unfold Applications.Circuit.Local.precisionBits
  refine max_le ?_ (hbits.trans (le_of_eq (by ring)))
  have := scaleBits_pos d.data.two_le
  nlinarith

end BlockFlow.Ipm.Nonlinear.Cache.Live

namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Spec BlockFlow.Gen.Curvature BlockFlow.Gen
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.CostTable
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Nonlinear.Size
open Rbcd Rbcd.BlockSolver Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine
open Precision Precision.FloatWords

variable {J K : ℕ} {key : Fin J → Fin K} {L : Layout J K}
variable {n m : ℕ} (P : Partition m J K) (N : Network n m) (C : ∀ B, BlockCost P.block B)
  (p : Prepared P.block C)
variable {d : Problem (problem P N C)} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

/-- The circuit precision at the stored tolerance is `O(log B)` bits, for every state. -/
theorem liveBitsAt_stored_le (k : ℕ) {j b Q : ℕ} (e : ParameterEnvelope c j)
    (hw : BlockWidth (problem P N C) k) (hk : k ≤ (problem P N C).m)
    (hQ : (Q : ℝ) ≤ dyadicScale d.R ^ b) (B₀ : Fin K)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) :
    liveBitsAt P N C p c k B₀ Q (storedTolerance c k) r v ≤
      (166 * j + 4 * b + 4678) * scaleBits d.R :=
  precisionBits_stored_le c k e hw hk hQ _ _ r v

/-- The same bound in the form `C · (log₂ R + 1)`. -/
theorem liveBitsAt_stored_log (k : ℕ) {j b Q : ℕ} (e : ParameterEnvelope c j)
    (hw : BlockWidth (problem P N C) k) (hk : k ≤ (problem P N C).m)
    (hQ : (Q : ℝ) ≤ dyadicScale d.R ^ b) (B₀ : Fin K)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ) :
    (liveBitsAt P N C p c k B₀ Q (storedTolerance c k) r v : ℝ) ≤
      (166 * j + 4 * b + 4678) * (Real.logb 2 d.R + 1) := by
  have h := liveBitsAt_stored_le P N C p c k e hw hk hQ B₀ r v
  have h' : (liveBitsAt P N C p c k B₀ Q (storedTolerance c k) r v : ℝ) ≤
      ((166 * j + 4 * b + 4678 : ℕ) : ℝ) * (scaleBits d.R : ℝ) := by exact_mod_cast h
  refine h'.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (scaleBits_log d.data.two_le) (by positivity)

end BlockFlow.Applications.Circuit.Local

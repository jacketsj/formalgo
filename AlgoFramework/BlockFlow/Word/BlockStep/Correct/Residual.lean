import BlockFlow.Word.BlockStep.Correct.Probe

/-! The error of the returned residual at one grid center. -/

namespace BlockFlow.Word.BlockStep

open Engine Engine.FixedGrid Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver Finset
open BlockFlow.Rbcd.BlockSolver.Arithmetic BlockFlow.Rbcd.Budget
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-- `slack_budget` with the witnesses written out, at zero additive rate error. -/
theorem budget_bound {V : Type} [NormedAddCommGroup V] (A F G0 G1 : V)
    (a0 b0 d ca cb R : ℝ) (hb0 : 0 ≤ b0) (hd : 0 ≤ d) (hcb : 0 ≤ cb)
    (h0 : ‖G0 - F‖ ≤ a0 + b0 * ‖F‖) (h1 : ‖G1 - G0‖ ≤ d * (‖G0‖ + 2 * R))
    (h2 : ‖A - G1‖ ≤ ca + cb * ‖G1‖) :
    ‖A - F‖ ≤ (a0 + d * (a0 + 2 * R) + ca + cb * (a0 + d * (a0 + 2 * R))) +
      (b0 + d * (1 + b0) + cb * (1 + b0 + d * (1 + b0))) * ‖F‖ := by
  set a1 := d * (a0 + 2 * R) with ha1
  set b1 := d * (1 + b0) with hb1
  have hG0 : ‖G0‖ ≤ a0 + (1 + b0) * ‖F‖ := by
    have := norm_le_norm_add_norm_sub' G0 F
    linarith
  have hG10 : ‖G1 - G0‖ ≤ a1 + b1 * ‖F‖ := by
    refine h1.trans ?_
    rw [ha1, hb1]
    have := mul_le_mul_of_nonneg_left hG0 hd
    nlinarith
  have hG1 : ‖G1‖ ≤ a0 + a1 + (1 + b0 + b1) * ‖F‖ := by
    have := norm_le_norm_add_norm_sub' G1 G0
    linarith
  have htri : ‖A - F‖ ≤ ‖A - G1‖ + ‖G1 - G0‖ + ‖G0 - F‖ := by
    have h3 := norm_sub_le_norm_sub_add_norm_sub A G1 F
    have h4 := norm_sub_le_norm_sub_add_norm_sub G1 G0 F
    linarith
  have := mul_le_mul_of_nonneg_left hG1 hcb
  linarith

set_option maxHeartbeats 1000000 in
-- One elaboration carries the slack algebra and the three residuals.
/-- At every grid center inside the search domain the word program returns a
positive multiple of an approximate residual `A`, with uniform error
constants, or accepts when `A` is small. -/
theorem residual_probe {S : Type} [Layout S] [Formalgo.Code S ℕ] {E : Evaluator S}
    {F : Family} {s : S} {κ : ℝ} {W₀ : ℕ} {T Hx : ℕ → ℕ → ℕ}
    (hE : Implements E F s κ W₀ T Hx) (hk : BlockWidth I k) (i : Fin c.saddle.q)
    {x : Packet} (order : Fiber c.saddle i ≃ Fin x.size)
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ} (hr : c.saddle.Dom r)
    (hlive : (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c))
    (hx : Gathered c k i order r v x) (hs : Slack c k i order r v x)
    (hcalls : (src c i order).loads = true → 0 < x.size →
      ∃ (B : Fin F.K) (hw : F.width B = x.size),
        Calls (S := S) (F := F) c k κ W₀ i B (order.trans (finCongr hw.symm)) r v x) :
    let ω := storedTolerance c k
    let T' := retained c.saddle i (Cache.Live.R c) (ω/3) (margin c k) (blockLip c k)
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b * (ω/3) ≤ (ω/3)/2 ∧
      4 * Cache.Live.R c * (a + b * (ω/3)) ≤ T' * (ω/3) ∧
      ∀ y : Fin (x.size + 2) → ℚ,
        (∀ a, ∃ t : ℤ, y a = (t:ℚ) / x.G) → ‖pt c order y‖ ≤ Cache.Live.R c →
        BlockSolver.Inexact.Inside (margin c k) (pt c order y) →
        ∃ (A : BlockSolver.Space c.saddle i) (g : Fin (x.size + 2) → ℚ) (n : ℕ),
          ‖A - residual c.saddle i r v (pt c order y)‖ ≤
              a + b * ‖residual c.saddle i r v (pt c order y)‖ ∧
            evalRat (residualProbe E s x y) =
              some (if ‖A‖ ≤ ω/2 then none else some g) ∧
            pt c order g = ((2:ℝ) ^ n)⁻¹ • A := by
  intro ω T'
  have hω : 0 < ω := storedTolerance_pos c k hk
  have hR : 0 < Cache.Live.R c := radius_pos c
  set η := probeAccuracyAt c k i order ω r v with hηd
  obtain ⟨hη, ha0, hb0, hsmall, hret⟩ := probeAccuracyAt_bounds c k i order ω hω r v
  rw [← hηd] at hη ha0 hb0 hsmall hret
  set a0 := absCoeff c k i order r v * η with ha0d
  set b0 := relCoeff c k i order * η with hb0d
  have hηE : a0 + b0 * (ω/3) + η ≤ ω/6 ∧
      4 * Cache.Live.R c * (a0 + b0 * (ω/3) + η) ≤ T' * (ω/3) := by
    have hrel : 0 ≤ relCoeff c k i order :=
      nonneg_of_mul_nonneg_left (by rwa [hb0d] at hb0) hη
    have habs : 0 ≤ absCoeff c k i order r v :=
      nonneg_of_mul_nonneg_left (by rwa [ha0d] at ha0) hη
    have hden : 0 < 1 + absCoeff c k i order r v + relCoeff c k i order * (ω/3) := by
      positivity
    have he : a0 + b0 * (ω/3) + η = min (ω/6) (T' * ω / (12 * Cache.Live.R c)) := by
      have h1 : η * (1 + absCoeff c k i order r v + relCoeff c k i order * (ω/3)) =
          min (ω/6) (T' * ω / (12 * Cache.Live.R c)) := by
        rw [hηd]
        unfold probeAccuracyAt
        exact div_mul_cancel₀ _ hden.ne'
      rw [← h1, ha0d, hb0d]
      ring
    rw [he]
    refine ⟨min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp
    ring
  obtain ⟨δ, ε, κmin, O, hδ, hε, hmin, hrhs, hrate, hκle, hO, hO2, hω4, hslack⟩ := hs.bounds
  dsimp only at hslack
  have hP := hs.one_le_grid
  have h1M := hs.one_le_cap
  have hPr : (0:ℝ) < x.P := by exact_mod_cast hP
  have hMr : (0:ℝ) < x.M := by exact_mod_cast h1M
  have hqr : (0:ℝ) < x.rate := by exact_mod_cast hx.rate_pos
  set κc : Fin x.size → ℝ := fun j => costCoeff c i order x.rate j with hκc
  have hκ0 : ∀ j, 0 ≤ κc j := fun j => hmin.le.trans (hκle j)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = x.size := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  set dd : ℝ := (l + 2) * δ with hdd
  set ss : ℝ := ∑ j, κc j + (l + 2) with hss
  set ca : ℝ := ss / x.P * (1 + O / κmin) + l * ε with hca
  set cb : ℝ := ss / (x.P * κmin) + 2 * O / (κmin * x.M) with hcb
  have hss0 : 0 ≤ ss := add_nonneg (sum_nonneg fun j _ => hκ0 j) (by positivity)
  have hdd0 : 0 ≤ dd := by positivity
  by_cases hO0 : 0 ≤ O
  swap
  · refine ⟨0, 0, le_rfl, le_rfl, by simp; positivity, ?_, fun y _ hy hin => ?_⟩
    · have hT0 : 0 ≤ T' := by
        have h0 : 0 ≤ T' * (ω/3) := le_trans (by positivity) hret
        exact nonneg_of_mul_nonneg_left h0 (by positivity)
      simpa using mul_nonneg hT0 (by positivity : 0 ≤ ω/3)
    · exact (hO0 ((sum_nonneg fun _ _ => abs_nonneg _).trans (hO _ hy hin))).elim
  have hcb0 : 0 ≤ cb := add_nonneg (by positivity) (by positivity)
  have hca0 : 0 ≤ ca := add_nonneg (by positivity) (mul_nonneg hl0 hε)
  set a1 : ℝ := dd * (a0 + 2 * Cache.Live.R c) with ha1
  set b1 : ℝ := dd * (1 + b0) with hb1
  set aa : ℝ := a0 + a1 + ca + cb * (a0 + a1) with haa
  set bb : ℝ := b0 + b1 + cb * (1 + b0 + b1) with hbb
  have ha10 : 0 ≤ a1 := mul_nonneg hdd0 (by positivity)
  have hb10 : 0 ≤ b1 := mul_nonneg hdd0 (by positivity)
  have haa0 : 0 ≤ aa := add_nonneg (add_nonneg (add_nonneg ha0 ha10) hca0)
    (mul_nonneg hcb0 (add_nonneg ha0 ha10))
  have hbb0 : 0 ≤ bb := add_nonneg (add_nonneg hb0 hb10)
    (mul_nonneg hcb0 (by positivity))
  rw [← hl] at hslack
  set τ : ℝ := dd * (2 * Cache.Live.R c + ω/2) with hτ
  have hτ0 : 0 ≤ τ := mul_nonneg hdd0 (by positivity)
  have hslack' : τ + ca + cb * (ω/2 + τ) ≤ η := by
    have h1 : l * ε ≤ (l + 2) * ε := mul_le_mul_of_nonneg_right (by linarith) hε
    have h2 : cb * (ω/2 + τ) ≤ cb * (ω/2 + (τ + (l + 2) * ε)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hcb0
    have h3 : τ + (l + 2) * ε + ss / x.P * (1 + O / κmin) +
        cb * (ω/2 + (τ + (l + 2) * ε)) ≤ η := hslack
    rw [hca]
    linarith
  have hab : aa + bb * (ω/3) ≤ a0 + b0 * (ω/3) + η := by
    have hmid : a1 + b1 * (ω/3) ≤ τ := by
      rw [ha1, hb1, hτ]
      have : a0 + 2 * Cache.Live.R c + (1 + b0) * (ω/3) ≤ 2 * Cache.Live.R c + ω/2 := by
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this hdd0]
    have hin : a0 + a1 + (1 + b0 + b1) * (ω/3) ≤ ω/2 + τ := by linarith
    have := mul_le_mul_of_nonneg_left hin hcb0
    rw [haa, hbb]
    linarith
  have hηω : η ≤ ω/6 := by
    have h := hηE.1
    have : 0 ≤ b0 * (ω/3) := mul_nonneg hb0 (by positivity)
    linarith
  have hca_le : ca ≤ η := by
    have : 0 ≤ cb * (ω/2 + τ) := mul_nonneg hcb0 (by positivity)
    linarith
  have hcb_le : cb ≤ 1/3 := by
    have h1 : cb * (ω/2) ≤ cb * (ω/2 + τ) := mul_le_mul_of_nonneg_left (by linarith) hcb0
    have h2 : cb * (ω/2) ≤ (1/3) * (ω/2) := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  refine ⟨aa, bb, haa0, hbb0, ?_, ?_, fun y hgrid hy hin => ?_⟩
  · exact (hab.trans hηE.1).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hab (by positivity)).trans hηE.2
  set X := pt c order y with hX
  have hHR : ∀ a : Fin (x.size + 2), |(y a : ℝ)| ≤ Cache.Live.R c := by
    intro a
    have h := (abs_coord X ((axisOf c order).symm a)).trans hy
    rw [hX] at h
    change |(y (axisOf c order ((axisOf c order).symm a)) : ℝ)| ≤ _ at h
    rwa [Equiv.apply_symm_apply] at h
  have hh : ∀ a : Fin (x.size + 2), ∃ z : ℚ,
      evalRat (hM (y a) x.fuelH) = some z ∧ (z : ℝ) = H (y a : ℝ) := fun a =>
    evalRat_h _ _ (le_trans (by have := hHR a; linarith) hx.hFuel)
  choose hv hhv hhvr using hh
  have hrun := evalRat_residualProbe E s x y hv hhv
  obtain ⟨gv, hround, hmax, hnl, hG0⟩ := reply_data c k hE hk i order hr hlive hx hP hcalls y
    (fun j => hgrid _) hy hin
  dsimp only at hrun hround hmax hG0
  set qr : Fin x.size → ℚ := fun j => y ⟨j.val + 2, by omega⟩ with hqrd
  set z := movedQ x qr with hz
  set reply := scaledReply E s x z with hreply
  set n := reply.1 with hn
  set σ := blockScale x.M n with hσ
  set ex := resQ σ x.rate hv (blockQ (scaleData σ x.oracleData) reply.2 qr)
    (fun j => σ * x.rhs j) with hex
  set g : Fin (x.size + 2) → ℚ := fun a => gridQ x.P (ex a) with hg
  set A : BlockSolver.Space c.saddle i := (2:ℝ) ^ n • pt c order g with hA
  have h2n : (0:ℝ) < (2:ℝ) ^ n := by positivity
  have hsm : pt c order g = ((2:ℝ) ^ n)⁻¹ • A := by
    rw [hA, smul_smul, inv_mul_cancel₀ h2n.ne', one_smul]
  set F0 := residual c.saddle i r v X with hF0
  set G0 := groupedResidual order (src c i order) (fun _ => gv) r v X with hG0d
  set G1 := probeResidual c i order (x.rate : ℝ) (rhsAt c i order r v x.rate)
    (fun _ => gv) X with hG1d
  set o := probeResidual c i order (x.rate : ℝ) (rhsAt c i order r v x.rate)
    (fun _ _ => 0) X with hod
  have hR0 : ‖X‖ ≤ Cache.Live.R c := hy
  -- the rate change
  have h1 : ‖G1 - G0‖ ≤ dd * (‖G0‖ + 2 * Cache.Live.R c) := by
    have hrb := (live_bounds c k hr hlive i hk).2.2.1
    have hmem : ∀ m : Fiber c.saddle i,
        |(G1 - G0) (.inr m)| ≤ δ * (‖G0‖ + 2 * Cache.Live.R c) := by
      intro m
      set f := Oracle.blockValue (src c i order) (fun _ => gv)
        (fun j => X (.inr (order.symm j))) (order m) with hf
      set N := numer c r v m.val with hN
      set RR := c.saddle.blockRate r v i with hRR
      have hRR1 : 1 ≤ RR := rate_ge_one c.saddle i r v m
      have hRR0 : RR ≠ 0 := (zero_lt_one.trans_le hRR1).ne'
      have hrhs1 : rhs c.saddle i r v m.val = H (r m.val) + N / RR := rfl
      have hrhs2 : rhsAt c i order r v x.rate (order m) = H (r m.val) + N / x.rate := by
        simp only [rhsAt, Equiv.symm_apply_apply, hN]
      have e0 : G0 (.inr m) = H (X (.inr m)) + (f / RR - rhs c.saddle i r v m.val) := by
        rw [hf]
        change H (X (.inr m)) + (Oracle.blockValue (src c i order) (fun _ => gv)
          (fun j => X (.inr (order.symm j))) (order m) / c.saddle.blockRate r v i -
            rhs c.saddle i r v m.val) = _
        rfl
      have e1 : G1 (.inr m) =
          H (X (.inr m)) + (f / x.rate - rhsAt c i order r v x.rate (order m)) := rfl
      set u := (f - N) / RR with hu
      have hu0 : u = G0 (.inr m) - H (X (.inr m)) + H (r m.val) := by
        rw [e0, hrhs1, hu]
        ring
      have hdiff : (G1 - G0) (.inr m) = u * ((RR - x.rate) / x.rate) := by
        change G1 (.inr m) - G0 (.inr m) = _
        rw [e1, e0, hrhs1, hrhs2, hu]
        have := hqr.ne'
        field_simp
        ring
      have hub : |u| ≤ ‖G0‖ + 2 * Cache.Live.R c := by
        rw [hu0]
        have h2 := abs_coord G0 (.inr m)
        have h3 : |H (X (.inr m))| ≤ Cache.Live.R c :=
          (abs_H_le_abs _).trans ((abs_coord X _).trans hR0)
        have h4 : |H (r m.val)| ≤ Cache.Live.R c := (abs_H_le_abs _).trans (hrb _)
        refine (abs_add_le _ _).trans ?_
        have := abs_sub (G0 (.inr m)) (H (X (.inr m)))
        linarith
      have hratio : |(RR - x.rate) / x.rate| ≤ δ := by
        rw [abs_div, abs_of_pos hqr, div_le_iff₀ hqr]
        exact hrate m
      rw [hdiff, abs_mul, mul_comm δ]
      exact mul_le_mul hub hratio (abs_nonneg _) (by positivity)
    have hpad : ∀ b : Bool, |(G1 - G0) (.inl b)| ≤ 0 := by
      intro b
      have : (G1 - G0) (.inl b) = 0 := by
        change (H (X (.inl b)) + 0) - (H (X (.inl b)) + 0) = 0
        ring
      rw [this, abs_zero]
    refine (BlockSolver.norm_sum _).trans ((weighted_le c order _ hpad hmem).trans ?_)
    have : 0 ≤ δ * (‖G0‖ + 2 * Cache.Live.R c) := by positivity
    rw [hdd]
    nlinarith
  -- the word residual
  set κv : BlockSolver.Axis c.saddle i → ℝ := Sum.elim (fun _ => 0) (fun m => κc (order m))
    with hκv
  set gv' : BlockSolver.Axis c.saddle i → ℝ := Sum.elim (fun _ => 0) (fun m => gv (order m))
    with hgv'
  set gs' : BlockSolver.Axis c.saddle i → ℝ :=
    Sum.elim (fun _ => 0) (fun m => (reply.2 (order m) : ℝ)) with hgs'
  set Δ : BlockSolver.Axis c.saddle i → ℝ := Sum.elim (fun _ => 0)
    (fun m => (x.rhs (order m) : ℝ) - rhsAt c i order r v x.rate (order m)) with hΔ
  set δv : BlockSolver.Axis c.saddle i → ℝ :=
    fun α => (g (axisOf c order α) : ℝ) - (ex (axisOf c order α) : ℝ) with hδv
  have hload : decide (x.loads ≠ 0) = (src c i order).loads := hx.loads
  have hgs0 : (src c i order).loads = false → ∀ j, reply.2 j = 0 := by
    intro h j
    have : ¬ (x.loads ≠ 0 ∧ 0 < x.size) := fun h' => by
      rw [h] at hload
      exact (of_decide_eq_false hload) h'.1
    rw [hreply]
    unfold scaledReply
    rw [if_neg this]
  have hχ : (σ : ℝ) * 2 ^ n = if 2 ^ n ≤ x.M then 1 else 0 := by
    rw [hσ]
    unfold blockScale
    split_ifs
    · push_cast
      exact inv_mul_cancel₀ (by positivity)
    · push_cast
      ring
  have hG1κ : ∀ α, G1 α = o α + κv α * gv' α := by
    rintro (b | m)
    · change H (X (.inl b)) + 0 = (H (X (.inl b)) + 0) + 0 * 0
      ring
    · have hv1 : Oracle.blockValue (src c i order) (fun _ => gv)
          (fun j => X (.inr (order.symm j))) (order m) =
          Oracle.blockValue (src c i order) (fun _ _ => 0)
            (fun j => X (.inr (order.symm j))) (order m) +
          (src c i order).base (order m) * (src c i order).tau /
            ((src c i order).alpha * (src c i order).h) * gv (order m) := by
        unfold Oracle.blockValue
        dsimp only
        cases hl' : (src c i order).loads
        · simp [hnl hl']
        · simp only [if_true]
          ring
      change H (X (.inr m)) + (Oracle.blockValue (src c i order) (fun _ => gv)
          (fun j => X (.inr (order.symm j))) (order m) / x.rate -
            rhsAt c i order r v x.rate (order m)) =
        (H (X (.inr m)) + (Oracle.blockValue (src c i order) (fun _ _ => 0)
          (fun j => X (.inr (order.symm j))) (order m) / x.rate -
            rhsAt c i order r v x.rate (order m))) +
          costCoeff c i order x.rate (order m) * gv (order m)
      rw [hv1]
      unfold costCoeff
      ring
  have hex2 : ∀ α, 2 ^ n * (ex (axisOf c order α) : ℝ) =
      κv α * (2 ^ n * gs' α) + (if 2 ^ n ≤ x.M then o α - Δ α else 0) := by
    intro α
    have hsel : (if 2 ^ n ≤ x.M then o α - Δ α else 0) =
        ((σ : ℝ) * 2 ^ n) * (o α - Δ α) := by
      rw [hχ]
      split_ifs <;> ring
    rw [hsel]
    have hXα : (y (axisOf c order α) : ℝ) = X α := rfl
    rcases α with b | m
    · have hlt := axisOf_pad c order b
      have e : ex (axisOf c order (.inl b)) = σ * hv (axisOf c order (.inl b)) := by
        rw [hex]
        unfold resQ
        rw [dif_neg (by omega)]
      have eo : o (.inl b) = H (X (.inl b)) := by
        change H (X (.inl b)) + 0 = _
        rw [add_zero]
      rw [e, eo]
      push_cast
      rw [hhvr, hXα]
      change _ = 0 * (2 ^ n * 0) + _ * (_ - 0)
      ring
    · have ha := axisOf_member c order m
      set j := order m with hj
      have e : ex (axisOf c order (.inr m)) = σ * hv (axisOf c order (.inr m)) +
          (blockQ (scaleData σ x.oracleData) reply.2 qr j / x.rate - σ * x.rhs j) := by
        rw [hex, ha]
        unfold resQ
        rw [dif_pos (show 2 ≤ j.val + 2 by omega)]
        rfl
      have hXm : (qr j : ℝ) = X (.inr m) := by
        rw [← hXα, ha]
      have hXsym : (fun j => X (.inr (order.symm j))) = fun j => (qr j : ℝ) :=
        funext fun j => pt_member c order y j
      have eo : o (.inr m) = H (X (.inr m)) + (Oracle.blockValue (src c i order)
          (fun _ _ => 0) (fun j => (qr j : ℝ)) j / x.rate -
            rhsAt c i order r v x.rate j) := by
        rw [← hXsym]
        rfl
      have eΔ : Δ (.inr m) = (x.rhs j : ℝ) - rhsAt c i order r v x.rate j := rfl
      have eκ : κv (.inr m) = (src c i order).base j * (src c i order).tau /
          ((src c i order).alpha * (src c i order).h * x.rate) := rfl
      have egs : gs' (.inr m) = (reply.2 j : ℝ) := rfl
      have hbase : (x.base j : ℝ) = (src c i order).base j := by simpa using hx.base j
      have hlin : (x.linear j : ℝ) = (src c i order).linear j := by simpa using hx.linear j
      have hpri : (x.price j : ℝ) = (src c i order).price j := by simpa using hx.price j
      have hmul : (x.mult j : ℝ) = (src c i order).mult j := by simpa using hx.mult j
      have hz' : ((x.base j * (if 0 < 1 + x.h * qr j then 1 + x.h * qr j else 1) : ℚ) : ℝ) =
          (src c i order).base j * (if 0 < 1 + (src c i order).h * (qr j : ℝ)
            then 1 + (src c i order).h * (qr j : ℝ) else 1) := by
        have hiff : (0 < 1 + x.h * qr j) ↔ (0 < 1 + (src c i order).h * (qr j : ℝ)) := by
          rw [← hx.h]; exact_mod_cast Iff.rfl
        by_cases h : 0 < 1 + x.h * qr j
        · rw [if_pos h, if_pos (hiff.1 h)]
          push_cast
          rw [hbase, hx.h]
        · rw [if_neg h, if_neg (mt hiff.2 h)]
          push_cast
          rw [hbase]
      have hbq : ((blockQ (scaleData σ x.oracleData) reply.2 qr j : ℚ) : ℝ) =
          (src c i order).base j / ((src c i order).alpha * (src c i order).h) *
            ((src c i order).tau * (reply.2 j : ℝ) + (σ:ℝ) * (src c i order).linear j -
              (σ:ℝ) * (src c i order).mult j /
                ((src c i order).base j * (if 0 < 1 + (src c i order).h * (qr j : ℝ)
                  then 1 + (src c i order).h * (qr j : ℝ) else 1)) -
              (σ:ℝ) * (src c i order).price j) := by
        have hsel : (if (scaleData σ x.oracleData).loads then reply.2 j else 0) =
            reply.2 j := by
          change (if decide (x.loads ≠ 0) = true then reply.2 j else 0) = reply.2 j
          rw [hload]
          cases hl' : (src c i order).loads
          · simp [hgs0 hl']
          · simp
        unfold blockQ
        dsimp only
        rw [hsel]
        change ((x.base j / (x.alpha * x.h) * (x.tau * reply.2 j + σ * x.linear j -
          σ * x.mult j / (x.base j * (if 0 < 1 + x.h * qr j then 1 + x.h * qr j else 1)) -
          σ * x.price j) : ℚ) : ℝ) = _
        rw [Rat.cast_mul, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_sub,
          Rat.cast_add, Rat.cast_div, hz']
        push_cast
        rw [hbase, hlin, hpri, hmul, hx.alpha, hx.h, hx.tau]
      have ev : (Oracle.blockValue (src c i order) (fun _ _ => 0) (fun j => (qr j : ℝ)) j) =
          (src c i order).base j / ((src c i order).alpha * (src c i order).h) *
            ((src c i order).linear j - (src c i order).mult j /
              ((src c i order).base j * (if 0 < 1 + (src c i order).h * (qr j : ℝ)
                then 1 + (src c i order).h * (qr j : ℝ) else 1)) -
              (src c i order).price j) := by
        unfold Oracle.blockValue Oracle.movedValues
        simp only [ite_self, mul_zero, zero_add]
      rw [e, eo, eΔ, eκ, egs, ev]
      push_cast
      rw [hhvr, hXα, hbq]
      ring
  have hδle : ∀ α, |δv α| ≤ 1 / (x.P:ℝ) := fun α => gridQ_close hP _
  have hgv'r : ∀ α, |2 ^ n * gs' α - gv' α| ≤ 2 ^ n / (x.P:ℝ) := by
    rintro (b | m)
    · change |2 ^ n * (0:ℝ) - 0| ≤ _
      rw [mul_zero, sub_zero, abs_zero]
      positivity
    · exact hround (order m)
  have hmax' : 0 < n → ∃ α, κmin ≤ κv α ∧ (2:ℝ) ^ n ≤ |gv' α| := by
    intro hn0
    obtain ⟨j, hj⟩ := hmax hn0
    refine ⟨.inr (order.symm j), ?_, ?_⟩
    · change κmin ≤ κc (order (order.symm j))
      rw [order.apply_symm_apply]
      exact hκle j
    · change _ ≤ |gv (order (order.symm j))|
      rwa [order.apply_symm_apply]
  have hκv0 : ∀ α, 0 ≤ κv α := by
    rintro (b | m)
    · exact le_rfl
    · exact hκ0 _
  have hoO : ∑ α, |o α| ≤ O := hO X hy hin
  have hsumκ : ∑ α, κv α + Fintype.card (BlockSolver.Axis c.saddle i) = ss := by
    rw [Fintype.card_congr (axisOf c order), Fintype.card_fin, hκv, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, sum_const_zero, zero_add, Sum.elim_inr]
    rw [Equiv.sum_comp order κc, hss]
    push_cast
    rw [hl]
  have hsc := scaled_reply_error_rounded κv (fun α => o α) gv' gs' δv n x.M x.P κmin O ‖G1‖
    hP h1M hκv0 hmin hoO hgv'r hmax' hO2 (norm_nonneg _)
    (fun α => by rw [← hG1κ]; exact abs_coord G1 α) hδle
  rw [hsumκ] at hsc
  have hAα : ∀ α, A α = 2 ^ n * (g (axisOf c order α) : ℝ) := fun α => rfl
  have h2 : ‖A - G1‖ ≤ ca + cb * ‖G1‖ := by
    have hterm : ∀ α, |(A - G1) α| ≤
        |κv α * (2 ^ n * gs' α) + (if 2 ^ n ≤ x.M then o α else 0) + 2 ^ n * δv α -
          (o α + κv α * gv' α)| + |Δ α| := by
      intro α
      have e : (A - G1) α =
          (κv α * (2 ^ n * gs' α) + (if 2 ^ n ≤ x.M then o α else 0) + 2 ^ n * δv α -
            (o α + κv α * gv' α)) - (if 2 ^ n ≤ x.M then Δ α else 0) := by
        change A α - G1 α = _
        have hg' : 2 ^ n * (g (axisOf c order α) : ℝ) =
            2 ^ n * (ex (axisOf c order α) : ℝ) + 2 ^ n * δv α := by
          rw [hδv]
          ring
        rw [hAα, hG1κ, hg', hex2]
        split_ifs <;> ring
      rw [e]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]
        exact abs_nonneg _
    have hΔs : ∑ α, |Δ α| ≤ l * ε := by
      rw [hl]
      refine weighted_le c order _ (fun b => ?_) (fun m => ?_)
      · change |(0:ℝ)| ≤ 0
        rw [abs_zero]
      · exact hrhs (order m) rfl
    refine (BlockSolver.norm_sum _).trans ((sum_le_sum fun α _ => hterm α).trans ?_)
    rw [sum_add_distrib]
    refine (add_le_add hsc hΔs).trans_eq ?_
    rw [hca, hcb]
    ring
  have hAF : ‖A - F0‖ ≤ aa + bb * ‖F0‖ :=
    budget_bound A F0 G0 G1 a0 b0 dd ca cb (Cache.Live.R c) hb0 hdd0 hcb0 hG0 h1 h2
  have hnormA : ‖A‖ ^ 2 = (2 ^ n) ^ 2 * ((∑ a, g a * g a : ℚ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    rw [mul_sum, ← Equiv.sum_comp (axisOf c order)]
    refine sum_congr rfl fun α _ => ?_
    rw [hAα, Real.norm_eq_abs, sq_abs]
    ring
  have hdec : decideQ x.P σ x.omega ex = if ‖A‖ ≤ ω/2 then none else some g := by
    unfold decideQ
    change (if σ ≠ 0 ∧ ∑ a, g a * g a ≤ (σ * (x.omega / 2)) ^ 2 then none else some g) = _
    have hom : (x.omega : ℝ) = ω := hx.omega
    by_cases hcase : 2 ^ n ≤ x.M
    · have hs1 : σ = ((2:ℚ) ^ n)⁻¹ := by
        rw [hσ]
        unfold blockScale
        rw [if_pos hcase]
      have hs0 : σ ≠ 0 := by
        rw [hs1]
        exact inv_ne_zero (by positivity)
      have hiff : (∑ a, g a * g a ≤ (σ * (x.omega / 2)) ^ 2) ↔ ‖A‖ ≤ ω/2 := by
        rw [← Rat.cast_le (K := ℝ),
          ← sq_le_sq₀ (norm_nonneg A) (by positivity : (0:ℝ) ≤ ω/2), hnormA, hs1]
        have e : (((((2:ℚ) ^ n)⁻¹ * (x.omega / 2)) ^ 2 : ℚ) : ℝ) =
            (ω/2) ^ 2 / (2 ^ n) ^ 2 := by
          push_cast
          rw [hom]
          field_simp
        rw [e, le_div_iff₀ (by positivity), mul_comm]
      by_cases hA2 : ‖A‖ ≤ ω/2
      · rw [if_pos ⟨hs0, hiff.2 hA2⟩, if_pos hA2]
      · rw [if_neg (fun h => hA2 (hiff.1 h.2)), if_neg hA2]
    · have hs1 : σ = 0 := by
        rw [hσ]
        unfold blockScale
        rw [if_neg hcase]
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · rw [h] at hcase
          exact (hcase (by simpa using h1M)).elim
        · exact h
      obtain ⟨α, hκα, hgα⟩ := hmax' hn0
      have hMn : (x.M : ℝ) ≤ 2 ^ n := by exact_mod_cast (not_le.1 hcase).le
      have hoα : |o α| ≤ O :=
        (single_le_sum (f := fun α => |o α|) (fun _ _ => abs_nonneg _) (mem_univ α)).trans hoO
      have hG1big : 2 * ω ≤ ‖G1‖ := by
        have h3 := abs_coord G1 α
        rw [hG1κ] at h3
        have h4 : κmin * x.M ≤ |κv α * gv' α| := by
          rw [abs_mul, abs_of_nonneg (hκv0 α)]
          exact mul_le_mul hκα (hMn.trans hgα) hMr.le (hκv0 α)
        have h5 : |κv α * gv' α| ≤ |o α + κv α * gv' α| + |o α| := by
          have := abs_sub (o α + κv α * gv' α) (o α)
          rwa [add_sub_cancel_left] at this
        have h6 : 2 * O ≤ κmin * x.M := hO2
        have h7 : 4 * ω ≤ κmin * x.M := hω4
        linarith
      have hAbig : ω/2 < ‖A‖ := by
        have h3 : ‖G1‖ ≤ ‖A‖ + ‖A - G1‖ := by
          have := norm_le_norm_add_norm_sub A G1
          linarith
        have h4 : cb * ‖G1‖ ≤ (1/3) * ‖G1‖ :=
          mul_le_mul_of_nonneg_right hcb_le (norm_nonneg _)
        linarith
      rw [if_neg (fun h => h.1 hs1), if_neg (not_le.2 hAbig)]
  exact ⟨A, g, n, hAF, hrun.trans (congrArg some hdec), hsm⟩

end BlockFlow.Word.BlockStep

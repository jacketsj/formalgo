import BlockFlow.Word.Program.RefineRegion.StageBounds
import BlockFlow.Word.Program.RefineRegion.ResBound
import BlockFlow.Word.Refine
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StageLoop

/-!
# WP6 helper: risk arithmetic, initial-rank uniqueness, `Live` primal/price bounds, and `Fits` metric bounds

All pure lemmas needed by `Replay.lean` that are independent of `Setup.lean` / `FineValid.lean`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.ReplayHelpers

open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open BlockFlow.BlockInstance BlockFlow.Gen BlockFlow.Ipm BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Word BlockFlow.Word.StageRegion BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.StageBounds
open scoped ENNReal

/-! ## 1. Initial rank uniqueness -/

theorem rank_eq_fuel_imp_initial {I : BlockInstance} (d : Problem I) (τ : ℝ) (ell : ℕ)
    (hell : ell = scaleBits d.R)
    (p : Phase) (r : ℕ) (hr_le : r ≤ (scheduleAt d τ).refinements)
    (hrank : (scheduleAt d τ).rank p r =
      (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1) :
    p = .penalty 0 ∧ r = 169 * ell := by
  subst hell
  have hr' : r ≤ 169 * scaleBits d.R := hr_le
  unfold Schedule.rank Schedule.stagesLeft at hrank
  cases p with
  | penalty k =>
    change (8 * scaleBits d.R - k + 12 * scaleBits d.R + 2 - 1) * (169 * scaleBits d.R + 1) +
      r + 1 = (8 * scaleBits d.R + 12 * scaleBits d.R + 1) * (169 * scaleBits d.R + 1) +
      169 * scaleBits d.R + 1 at hrank
    have hell1 : 1 ≤ scaleBits d.R := scaleBits_pos d.data.two_le
    have hk0 : k = 0 := by
      by_contra hne
      have hlt : 8 * scaleBits d.R - k + 12 * scaleBits d.R + 2 - 1 + 1 ≤
          8 * scaleBits d.R + 12 * scaleBits d.R + 1 := by omega
      have hmul := Nat.mul_le_mul_right (169 * scaleBits d.R + 1) hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    subst hk0
    have heq : 8 * scaleBits d.R - 0 + 12 * scaleBits d.R + 2 - 1 =
        8 * scaleBits d.R + 12 * scaleBits d.R + 1 := by omega
    rw [heq] at hrank
    exact ⟨rfl, by omega⟩
  | objective k =>
    change (12 * scaleBits d.R - k + 1 - 1) * (169 * scaleBits d.R + 1) + r + 1 =
      (8 * scaleBits d.R + 12 * scaleBits d.R + 1) * (169 * scaleBits d.R + 1) +
      169 * scaleBits d.R + 1 at hrank
    exfalso
    have hlt : 12 * scaleBits d.R - k + 1 - 1 + 1 ≤
        8 * scaleBits d.R + 12 * scaleBits d.R + 1 := by omega
    have hmul := Nat.mul_le_mul_right (169 * scaleBits d.R + 1) hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-! ## 2. Total failure risk bound: `w.fuel * (cutRisk + 4^(-reps)) ≤ 1 / Rpub ^ a` -/

theorem fuel_le_two_pow {ell : ℕ} (h1 : 1 ≤ ell) :
    (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1 ≤ 2 ^ (14 * ell) := by
  have he : ell ≤ 2 ^ ell := Nat.lt_two_pow_self.le
  have he2 : ell ^ 2 ≤ 2 ^ (2 * ell) := by
    calc ell ^ 2 ≤ (2 ^ ell) ^ 2 := Nat.pow_le_pow_left he 2
      _ = 2 ^ (2 * ell) := by rw [← pow_mul, mul_comm]
  have h12 : 4096 ≤ 2 ^ (12 * ell) := by
    calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ (12 * ell) := Nat.pow_le_pow_right two_pos (by omega)
  have hpoly : (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1 ≤ 4096 * ell ^ 2 := by
    have h1' : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
    have h2' : ell ≤ ell ^ 2 := by nlinarith
    nlinarith
  calc (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1
      ≤ 4096 * ell ^ 2 := hpoly
    _ ≤ 2 ^ (12 * ell) * 2 ^ (2 * ell) := Nat.mul_le_mul h12 he2
    _ = 2 ^ (14 * ell) := by rw [← pow_add]; congr 1; omega

theorem risk_total_le (a A_setup C_w Rpub : ℕ) (κ : ℝ) (W₀ : ℕ) (w : WideSeeds)
    (hR2 : 2 ≤ Rpub) (hw : SeedsValid a A_setup C_w Rpub κ W₀ w) :
    (w.fuel : ℝ≥0∞) * (cutRisk (Rpub : ℝ) a + ENNReal.ofReal ((1 / 4 : ℝ) ^ w.reps)) ≤
      ENNReal.ofReal (1 / (Rpub : ℝ) ^ a) := by
  have hR2r : (2 : ℝ) ≤ (Rpub : ℝ) := by exact_mod_cast hR2
  have hR0 : (0 : ℝ) < (Rpub : ℝ) := by linarith
  have hell1 : 1 ≤ w.ell := by rw [hw.ell_eq]; exact scaleBits_pos hR2r
  have hR_le : (Rpub : ℝ) ≤ (2 : ℝ) ^ w.ell := by
    rw [hw.ell_eq]
    exact le_dyadicScale (Rpub : ℝ)
  have hfuel_le : w.fuel ≤ 2 ^ (14 * w.ell) := by
    rw [hw.fuel_eq]; exact fuel_le_two_pow hell1
  have hfuel_r : (w.fuel : ℝ) ≤ (2 : ℝ) ^ (14 * w.ell) := by exact_mod_cast hfuel_le
  -- Bound 1: `w.fuel * (1 / (cutSize Rpub + 1) ^ (a + 1)) ≤ 1 / (2 * Rpub ^ a)`
  have h1 : (w.fuel : ℝ) * (1 / ((cutSize (Rpub : ℝ) : ℝ) + 1) ^ (a + 1)) ≤
      1 / (2 * (Rpub : ℝ) ^ a) := by
    have hcs : (cutSize (Rpub : ℝ) : ℝ) = (2 : ℝ) ^ (35 * w.ell) := by
      unfold cutSize; rw [← hw.ell_eq]; push_cast; rfl
    have hbase : (2 : ℝ) ^ (35 * w.ell) ≤ (cutSize (Rpub : ℝ) : ℝ) + 1 := by rw [hcs]; linarith
    have hden : 2 * (w.fuel : ℝ) * (Rpub : ℝ) ^ a ≤ ((cutSize (Rpub : ℝ) : ℝ) + 1) ^ (a + 1) := by
      have h2f : 2 * (w.fuel : ℝ) ≤ (2 : ℝ) ^ (35 * w.ell) := by
        calc 2 * (w.fuel : ℝ) ≤ 2 * (2 : ℝ) ^ (14 * w.ell) := by linarith
          _ = (2 : ℝ) ^ (14 * w.ell + 1) := by rw [pow_succ']
          _ ≤ (2 : ℝ) ^ (35 * w.ell) := pow_le_pow_right₀ one_le_two (by omega)
      have hRa : (Rpub : ℝ) ^ a ≤ ((2 : ℝ) ^ (35 * w.ell)) ^ a :=
        pow_le_pow_left₀ hR0.le (hR_le.trans (pow_le_pow_right₀ one_le_two (by omega))) a
      calc 2 * (w.fuel : ℝ) * (Rpub : ℝ) ^ a
          ≤ (2 : ℝ) ^ (35 * w.ell) * ((2 : ℝ) ^ (35 * w.ell)) ^ a :=
            mul_le_mul h2f hRa (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (35 * w.ell)) ^ (a + 1) := by rw [pow_succ']
        _ ≤ ((cutSize (Rpub : ℝ) : ℝ) + 1) ^ (a + 1) := pow_le_pow_left₀ (by positivity) hbase _
    have hpos1 : (0 : ℝ) < ((cutSize (Rpub : ℝ) : ℝ) + 1) ^ (a + 1) := by positivity
    have hpos2 : (0 : ℝ) < 2 * (Rpub : ℝ) ^ a := by positivity
    rw [mul_one_div, div_le_div_iff₀ hpos1 hpos2]
    linarith
  -- Bound 2: `w.fuel * (1 / 4) ^ w.reps ≤ 1 / (2 * Rpub ^ a)`
  have h2 : (w.fuel : ℝ) * (1 / 4 : ℝ) ^ w.reps ≤ 1 / (2 * (Rpub : ℝ) ^ a) := by
    have hreps := hw.reps_ge
    have h4 : (4 : ℝ) ^ w.reps = (2 : ℝ) ^ (2 * w.reps) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hden : 2 * (w.fuel : ℝ) * (Rpub : ℝ) ^ a ≤ (4 : ℝ) ^ w.reps := by
      rw [h4]
      have hRa : (Rpub : ℝ) ^ a ≤ (2 : ℝ) ^ (a * w.ell) := by
        calc (Rpub : ℝ) ^ a ≤ ((2 : ℝ) ^ w.ell) ^ a := pow_le_pow_left₀ hR0.le hR_le a
          _ = (2 : ℝ) ^ (a * w.ell) := by rw [← pow_mul, mul_comm]
      calc 2 * (w.fuel : ℝ) * (Rpub : ℝ) ^ a
          ≤ 2 * (2 : ℝ) ^ (14 * w.ell) * (2 : ℝ) ^ (a * w.ell) := by
            have := mul_le_mul_of_nonneg_left hfuel_r (show (0 : ℝ) ≤ 2 by norm_num)
            exact mul_le_mul this hRa (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (a * w.ell + 14 * w.ell + 1) := by
            rw [show 2 * (2 : ℝ) ^ (14 * w.ell) = (2 : ℝ) ^ (14 * w.ell + 1) by rw [pow_succ'],
              ← pow_add]
            congr 1; omega
        _ ≤ (2 : ℝ) ^ (2 * w.reps) := pow_le_pow_right₀ one_le_two (by omega)
    have hpos1 : (0 : ℝ) < (4 : ℝ) ^ w.reps := by positivity
    have hpos2 : (0 : ℝ) < 2 * (Rpub : ℝ) ^ a := by positivity
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ hpos1 hpos2]
    linarith
  -- Combine in `ℝ≥0∞`
  unfold cutRisk
  rw [← ENNReal.ofReal_natCast w.fuel, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_add]
  have hsum : 1 / (2 * (Rpub : ℝ) ^ a) + 1 / (2 * (Rpub : ℝ) ^ a) = 1 / (Rpub : ℝ) ^ a := by
    field_simp; ring
  linarith

/-! ## 3. `Live` primal and price bounds, plus `priceAllowance` bound -/

theorem live_primal_and_price_le {I : BlockInstance} {d : Problem I} {τ : ℝ} {C S : ℕ}
    (hτ : StartTau I d.f0 d.L d.R τ) (hS : 0 < S) {c : BlockCursor I}
    (hc : Live d τ C S c) :
    (∀ i : Fin (I.m + (I.m + I.J)),
      primalRead c.point i ≤ 2 ^ (10 * scaleBits d.R) * S) ∧
    (∀ i : Fin (I.n + (I.m + I.J)),
      (priceRead c.point i).1 ≤ priceAllowance (scheduleAt d τ) C c.phase c.left ∧
      (priceRead c.point i).2 ≤ priceAllowance (scheduleAt d τ) C c.phase c.left) := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hB10 : ((2 ^ (10 * scaleBits d.R) : ℕ) : ℝ) = dyadicScale d.R ^ 10 := by
    unfold dyadicScale; rw [← pow_mul, mul_comm (scaleBits d.R)]; push_cast; rfl
  have hact := active_point_bounds_tau hτ d.feasible d.curvature d.edges d.data hc.active
  constructor
  · intro i
    have hread : ∀ coord : I.Coord, c.point.primalNum coord ≤ 2 ^ (10 * scaleBits d.R) * S := by
      intro coord
      have hup : c.point.primal S coord ≤ dyadicScale d.R ^ 10 := (hact coord).2
      change (c.point.primalNum coord : ℝ) / S ≤ dyadicScale d.R ^ 10 at hup
      rw [div_le_iff₀ hS0, ← hB10] at hup
      exact_mod_cast hup
    cases i using Fin.addCases with
    | left e =>
      simpa only [primalRead, Fin.addCases_left, PointData.primalNum] using hread (.inl e)
    | right r =>
      cases r using Fin.addCases with
      | left e =>
        simpa only [primalRead, Fin.addCases_right, Fin.addCases_left, PointData.primalNum] using
          hread (.inr (.inl e))
      | right j =>
        simpa only [primalRead, Fin.addCases_right, Fin.addCases_right, PointData.primalNum] using
          hread (.inr (.inr j))
  · intro i
    have hmag : ∀ row : I.Row,
        (c.point.priceNum row).1 ≤ priceAllowance (scheduleAt d τ) C c.phase c.left ∧
        (c.point.priceNum row).2 ≤ priceAllowance (scheduleAt d τ) C c.phase c.left := by
      intro row
      have hm := hc.price row
      unfold magnitude at hm
      omega
    cases i using Fin.addCases with
    | left v =>
      simpa only [priceRead, Fin.addCases_left, PointData.priceNum] using hmag (.inl v)
    | right r =>
      cases r using Fin.addCases with
      | left e =>
        simpa only [priceRead, Fin.addCases_right, Fin.addCases_left, PointData.priceNum] using
          hmag (.inr (.inl e))
      | right j =>
        simpa only [priceRead, Fin.addCases_right, Fin.addCases_right, PointData.priceNum] using
          hmag (.inr (.inr j))

theorem priceAllowance_le {I : BlockInstance} (d : Problem I) (τ : ℝ) (C : ℕ)
    (phase : Phase) (r : ℕ) (hvalid : (scheduleAt d τ).Valid phase)
    (hr : r ≤ (scheduleAt d τ).refinements) :
    priceAllowance (scheduleAt d τ) C phase r ≤
      2 ^ (26 * scaleBits d.R) * C := by
  set ell := scaleBits d.R
  have hell1 : 1 ≤ ell := scaleBits_pos d.data.two_le
  unfold priceAllowance
  have hdoub : doubles phase ≤ 12 * ell := by
    cases phase with
    | penalty k => simp [doubles]
    | objective k =>
      have hk : k ≤ 12 * ell := hvalid
      simpa [doubles] using hk
  have hspent : spent (scheduleAt d τ) phase r ≤
      (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1 := by
    unfold spent
    have hrank0 : (scheduleAt d τ).rank (.penalty 0) (scheduleAt d τ).refinements =
        (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1 :=
      first_rank d τ rfl
    omega
  have hsp2 : spent (scheduleAt d τ) phase r ≤ 2 ^ (14 * ell) :=
    hspent.trans (fuel_le_two_pow hell1)
  calc 2 ^ doubles phase * (spent (scheduleAt d τ) phase r * C)
      = 2 ^ doubles phase * spent (scheduleAt d τ) phase r * C := by ring
    _ ≤ (2 ^ (12 * ell) * 2 ^ (14 * ell)) * C :=
        Nat.mul_le_mul_right C (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hdoub) hsp2)
    _ = 2 ^ (26 * ell) * C := by rw [← pow_add]; congr 2; omega

/-! ## 4. `Exit.Sized` from `inputMetric static`, `StageWordsBounded`, `Live` -/

theorem list_mem_le_inputMetric_nat {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) :
    a ≤ inputMetric xs := by
  rw [inputMetric_le_of_measure]
  have aux : ∀ (ys : List ℕ) (z : ℕ × ℕ), ∀ b ∈ ys,
      b ≤ (ys.foldl (fun z x => RawMetricPlan.merge z (1, x)) z).2 := by
    intro ys
    induction ys with
    | nil => intro _ _ hb; cases hb
    | cons y ys ih =>
      intro z b hb
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hb with rfl | hb'
      · have hmono : ∀ (zs : List ℕ) (w : ℕ × ℕ),
            w.2 ≤ (zs.foldl (fun z x => RawMetricPlan.merge z (1, x)) w).2 := by
          intro zs
          induction zs with
          | nil => intro w; exact le_rfl
          | cons u us ihu =>
            intro w
            simp only [List.foldl_cons]
            exact le_trans (by simp [RawMetricPlan.merge]) (ihu _)
        exact le_trans (by simp [RawMetricPlan.merge]) (hmono ys _)
      · exact ih _ b hb'
  have h := aux xs (1, xs.length) a ha
  exact h.trans (le_max_right _ _)

theorem list_mem_pair_le_inputMetric {xs : List Parts} {p : Parts} (hp : p ∈ xs) :
    p.1 ≤ inputMetric xs ∧ p.2 ≤ inputMetric xs := by
  rw [inputMetric_le_of_measure]
  have aux : ∀ (ys : List Parts) (z : ℕ × ℕ), ∀ q ∈ ys,
      max q.1 q.2 ≤ (ys.foldl (fun z (x : Parts) => RawMetricPlan.merge z (2, max x.1 x.2)) z).2 := by
    intro ys
    induction ys with
    | nil => intro _ _ hq; cases hq
    | cons y ys ih =>
      intro z q hq
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hq with rfl | hq'
      · have hmono : ∀ (zs : List Parts) (w : ℕ × ℕ),
            w.2 ≤ (zs.foldl (fun z (x : Parts) => RawMetricPlan.merge z (2, max x.1 x.2)) w).2 := by
          intro zs
          induction zs with
          | nil => intro w; exact le_rfl
          | cons u us ihu =>
            intro w
            simp only [List.foldl_cons]
            exact le_trans (by simp [RawMetricPlan.merge]) (ihu _)
        exact le_trans (by simp [RawMetricPlan.merge]) (hmono ys _)
      · exact ih _ q hq'
  have h : max p.1 p.2 ≤ max (RawMetricPlan.measure xs).1 (RawMetricPlan.measure xs).2 :=
    (aux xs (1, xs.length) p hp).trans (le_max_right _ _)
  omega

theorem exit_sized_of_state {I : BlockInstance} {d : Problem I} {τ : ℝ} {C S : ℕ}
    (static : Exit.Static) (params : Exit.Params)
    (c : BlockCursor I) (M : ℕ)
    (hstat : inputMetric static ≤ M)
    (hmu : params.1 ≤ M)
    (hpr : priceAllowance (scheduleAt d τ) C c.phase c.left ≤ M)
    (hst : StageWordsBounded c.stage M)
    (hc : Live d τ C S c) :
    Exit.Sized (2 * M) (Exit.mkCall static params S c.point c.stage) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have h1 : a ≤ inputMetric static.2.2.2.1 := list_mem_le_inputMetric_nat ha
    have h2 : inputMetric static.2.2.2.1 ≤ inputMetric static :=
      (inputMetric_fst_le _ _).trans
        ((inputMetric_snd_le _ _).trans
          ((inputMetric_snd_le _ _).trans (inputMetric_snd_le _ _)))
    omega
  · intro p hp
    have h1 : p.1 ≤ inputMetric static.2.2.2.2.1 ∧ p.2 ≤ inputMetric static.2.2.2.2.1 :=
      list_mem_pair_le_inputMetric hp
    have h2 : inputMetric static.2.2.2.2.1 ≤ inputMetric static :=
      (inputMetric_fst_le _ _).trans
        ((inputMetric_snd_le _ _).trans
          ((inputMetric_snd_le _ _).trans
            ((inputMetric_snd_le _ _).trans (inputMetric_snd_le _ _))))
    unfold magnitude; omega
  · intro p hp
    change p ∈ c.point.yBal.toList at hp
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hp
    have hv' : v < I.n := by simpa using hv
    have hm := hc.price (.inl ⟨v, hv'⟩)
    change magnitude c.point.yBal[v] ≤ priceAllowance (scheduleAt d τ) C c.phase c.left at hm
    unfold magnitude at hm
    have hget : c.point.yBal.toList[v]'hv = c.point.yBal[v] := by simp
    rw [hget]
    omega
  · change params.1 ≤ 2 * M; omega
  · change c.stage.tau.den ≤ 2 * M; have := hst.2.1; omega

end BlockFlow.Word.Program.RefineRegion.ReplayHelpers

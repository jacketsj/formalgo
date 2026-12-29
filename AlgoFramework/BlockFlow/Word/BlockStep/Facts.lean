import BlockFlow.Word.BlockStep.Defs

/-! Proved facts that no open work item owns: the error budget, satisfiability of the
packet contracts, rationality, and the bounded answers. -/

namespace BlockFlow.Word.BlockStep

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

/-- A positive multiple of a valid normal is valid: the word probe cuts with
`2^-E` times the approximate residual. -/
theorem probeSpec_smul {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u x a : V} {r t : ℝ} {good : V → Prop} (ht : 0 < t)
    (h : ProbeSpec u r good x (some a)) : ProbeSpec u r good x (some (t • a)) := by
  refine ⟨smul_ne_zero ht.ne' h.1, fun z hz => ?_⟩
  have := h.2 hz
  change inner ℝ (t • a) (z - x) ≤ 0
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le this

/-- **Common-exponent rounding.** `g` is the returned gradient, `gs` its entries
at scale `2^-e` on the grid, `κ` the cost coefficient of each axis and `o` the
non-cost residual. The word program's residual `κ 2^e gs + o` (with `o` dropped
when `2^e > M`) is within an absolute plus relative error of `o + κ g`. No bound
on `g` is needed. -/
theorem scaled_reply_error {ι : Type} [Fintype ι] (κ o g gs : ι → ℝ) (e M P : ℕ)
    (κmin O N : ℝ) (hP : 1 ≤ P) (hM : 1 ≤ M) (hκ : ∀ a, 0 ≤ κ a) (hmin : 0 < κmin)
    (hO : ∑ a, |o a| ≤ O) (hround : ∀ a, |2^e * gs a - g a| ≤ 2^e / (P:ℝ))
    (hmax : 0 < e → ∃ a, κmin ≤ κ a ∧ (2:ℝ)^e ≤ |g a|)
    (hbig : 2 * O ≤ κmin * M) (hN0 : 0 ≤ N) (hN : ∀ a, |o a + κ a * g a| ≤ N) :
    ∑ a, |(κ a * (2^e * gs a) + (if 2^e ≤ M then o a else 0)) - (o a + κ a * g a)| ≤
      (∑ a, κ a) / P * (1 + O / κmin) +
        ((∑ a, κ a) / (P * κmin) + 2 * O / (κmin * M)) * N := by
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hO0 : 0 ≤ O := (Finset.sum_nonneg fun a _ => abs_nonneg (o a)).trans hO
  have hpow : (2:ℝ)^e ≤ 1 + (N + O) / κmin := by
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      have : 0 ≤ (N + O) / κmin := by positivity
      simpa using this
    · obtain ⟨a, ha, hg⟩ := hmax he
      have ho : |o a| ≤ O :=
        (Finset.single_le_sum (fun b _ => abs_nonneg (o b)) (Finset.mem_univ a)).trans hO
      have h1 : κmin * (2:ℝ)^e ≤ N + O := by
        have h2 : |κ a * g a| ≤ N + O := by
          have h3 := abs_sub (o a + κ a * g a) (o a)
          rw [add_sub_cancel_left] at h3
          linarith [hN a]
        rw [abs_mul, abs_of_nonneg (hκ a)] at h2
        exact (mul_le_mul ha hg (by positivity) (hκ a)).trans h2
      have h4 : (2:ℝ)^e ≤ (N + O) / κmin := by
        rw [le_div_iff₀ hmin, mul_comm]; exact h1
      linarith
  have hdrop : (∑ a, |(if 2^e ≤ M then o a else 0) - o a|) ≤ 2 * O / (κmin * M) * N := by
    by_cases h : 2^e ≤ M
    · simp only [if_pos h, sub_self, abs_zero, Finset.sum_const_zero]
      positivity
    · simp only [if_neg h, zero_sub, abs_neg]
      refine hO.trans ?_
      have he : 0 < e := by
        rcases Nat.eq_zero_or_pos e with he | he
        · subst he; exact absurd (by simpa using hM) h
        · exact he
      obtain ⟨a, ha, hg⟩ := hmax he
      have hMe : (M:ℝ) ≤ 2^e := by exact_mod_cast (not_le.mp h).le
      have ho : |o a| ≤ O :=
        (Finset.single_le_sum (fun b _ => abs_nonneg (o b)) (Finset.mem_univ a)).trans hO
      have h1 : κmin * M ≤ N + O := by
        have h2 : |κ a * g a| ≤ N + O := by
          have h3 := abs_sub (o a + κ a * g a) (o a)
          rw [add_sub_cancel_left] at h3
          linarith [hN a]
        rw [abs_mul, abs_of_nonneg (hκ a)] at h2
        exact (mul_le_mul ha (hMe.trans hg) hMr.le (hκ a)).trans h2
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hmin hMr)]
      have h5 : κmin * M ≤ 2 * N := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h5 hO0]
  have hterm : ∀ a, |(κ a * (2^e * gs a) + (if 2^e ≤ M then o a else 0)) - (o a + κ a * g a)| ≤
      κ a * (2^e / (P:ℝ)) + |(if 2^e ≤ M then o a else 0) - o a| := by
    intro a
    rw [show (κ a * (2^e * gs a) + (if 2^e ≤ M then o a else 0)) - (o a + κ a * g a) =
      κ a * (2^e * gs a - g a) + ((if 2^e ≤ M then o a else 0) - o a) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg (hκ a)]
    exact mul_le_mul_of_nonneg_left (hround a) (hκ a)
  refine (Finset.sum_le_sum fun a _ => hterm a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hs : 0 ≤ ∑ a, κ a := Finset.sum_nonneg fun a _ => hκ a
  have h1 : (∑ a, κ a) * (2^e / (P:ℝ)) ≤ (∑ a, κ a) / P * (1 + (N + O) / κmin) := by
    rw [show (∑ a, κ a) * (2^e / (P:ℝ)) = (∑ a, κ a) / P * 2^e by ring]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  refine (add_le_add h1 hdrop).trans_eq ?_
  field_simp
  ring

theorem gridQ_close {P : ℕ} (hP : 1 ≤ P) (a : ℚ) : |(gridQ P a : ℝ) - a| ≤ 1 / P := by
  have hP0 : (0:ℚ) < P := by exact_mod_cast hP
  have h1 : gridQ P a ≤ a := by
    unfold gridQ
    rw [div_le_iff₀ hP0, mul_comm a]
    exact Int.floor_le _
  have h2 : a - 1 / P ≤ gridQ P a := by
    unfold gridQ
    rw [le_div_iff₀ hP0, sub_mul, one_div_mul_cancel hP0.ne', mul_comm a]
    exact (Int.sub_one_lt_floor _).le
  have h : |gridQ P a - a| ≤ 1 / P := by
    rw [abs_le]
    have : (0:ℚ) ≤ 1 / P := by positivity
    exact ⟨by linarith, by linarith⟩
  have h' := (Rat.cast_le (K := ℝ)).2 h
  rwa [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at h'

/-- **Residual rounding.** Rounding every axis of the scaled residual costs
`δ a` with `|δ a| ≤ 1/P` at scale `2^-e`. It enters the bound of
`scaled_reply_error` as one extra unit of coefficient per axis. -/
theorem scaled_reply_error_rounded {ι : Type} [Fintype ι] (κ o g gs δ : ι → ℝ) (e M P : ℕ)
    (κmin O N : ℝ) (hP : 1 ≤ P) (hM : 1 ≤ M) (hκ : ∀ a, 0 ≤ κ a) (hmin : 0 < κmin)
    (hO : ∑ a, |o a| ≤ O) (hround : ∀ a, |2^e * gs a - g a| ≤ 2^e / (P:ℝ))
    (hmax : 0 < e → ∃ a, κmin ≤ κ a ∧ (2:ℝ)^e ≤ |g a|)
    (hbig : 2 * O ≤ κmin * M) (hN0 : 0 ≤ N) (hN : ∀ a, |o a + κ a * g a| ≤ N)
    (hδ : ∀ a, |δ a| ≤ 1 / (P:ℝ)) :
    ∑ a, |(κ a * (2^e * gs a) + (if 2^e ≤ M then o a else 0) + 2^e * δ a) -
        (o a + κ a * g a)| ≤
      (∑ a, κ a + Fintype.card ι) / P * (1 + O / κmin) +
        ((∑ a, κ a + Fintype.card ι) / (P * κmin) + 2 * O / (κmin * M)) * N := by
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  have hO0 : 0 ≤ O := (Finset.sum_nonneg fun a _ => abs_nonneg (o a)).trans hO
  have hpow : (2:ℝ)^e ≤ 1 + (N + O) / κmin := by
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      have : 0 ≤ (N + O) / κmin := by positivity
      simpa using this
    · obtain ⟨a, ha, hg⟩ := hmax he
      have ho : |o a| ≤ O :=
        (Finset.single_le_sum (fun b _ => abs_nonneg (o b)) (Finset.mem_univ a)).trans hO
      have h2 : |κ a * g a| ≤ N + O := by
        have h3 := abs_sub (o a + κ a * g a) (o a)
        rw [add_sub_cancel_left] at h3
        linarith [hN a]
      rw [abs_mul, abs_of_nonneg (hκ a)] at h2
      have h4 : (2:ℝ)^e ≤ (N + O) / κmin := by
        rw [le_div_iff₀ hmin, mul_comm]
        exact (mul_le_mul ha hg (by positivity) (hκ a)).trans h2
      linarith
  have hmain := scaled_reply_error κ o g gs e M P κmin O N hP hM hκ hmin hO hround hmax
    hbig hN0 hN
  have hextra : ∑ a, |(2:ℝ)^e * δ a| ≤ Fintype.card ι / P * (1 + (N + O) / κmin) := by
    have h : ∀ a, |(2:ℝ)^e * δ a| ≤ (1 + (N + O) / κmin) * (1 / P) := by
      intro a
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^e)]
      exact mul_le_mul hpow (hδ a) (abs_nonneg _) (le_trans (by positivity) hpow)
    refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have htri : ∀ a, |(κ a * (2^e * gs a) + (if 2^e ≤ M then o a else 0) + 2^e * δ a) -
      (o a + κ a * g a)| ≤
      |(κ a * (2^e * gs a) + (if 2^e ≤ M then o a else 0)) - (o a + κ a * g a)| +
        |(2:ℝ)^e * δ a| := fun a => by
    rw [add_sub_right_comm]
    exact abs_add_le _ _
  refine (Finset.sum_le_sum fun a _ => htri a).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add hmain hextra).trans_eq ?_
  field_simp
  ring

/-- The clamp of the root exponent is inactive once `K` covers the frame bound. -/
theorem rootExp_eq (x : Packet) (h : frameBound x.B ≤ x.K) :
    x.rootExp = tightRootCap (x.size + 2) x.B (x.B + x.B) := by
  set U := upperBits x.B (x.B + x.B) with hU
  have hlog : 4 * (U + 1) ≤ Nat.log2 x.K := by
    have hK : x.K ≠ 0 := by
      have : 0 < frameBound x.B := by unfold frameBound; positivity
      omega
    rw [Nat.le_log2 hK, pow_mul]
    exact h
  have hBU : x.B ≤ U := by rw [hU]; unfold upperBits; omega
  refine min_eq_left ?_
  unfold tightRootCap rootCap
  rw [← hU]
  omega

/-- **Slack budget.** `F` is the true residual, `G0` the residual with the
returned floats and the exact rate, `G1` the same with the packet's rate, and
`A` the word program's residual. The extra errors fit in one spare `η`. -/
theorem slack_budget {V : Type} [NormedAddCommGroup V] (A F G0 G1 : V)
    (a0 b0 d e ca cb R ω η : ℝ) (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (hd : 0 ≤ d) (hca : 0 ≤ ca)
    (hcb : 0 ≤ cb) (hR : 0 ≤ R) (hω : 0 ≤ ω)
    (he : 0 ≤ e) (h0 : ‖G0 - F‖ ≤ a0 + b0 * ‖F‖)
    (h1 : ‖G1 - G0‖ ≤ d * (‖G0‖ + 2 * R) + e)
    (h2 : ‖A - G1‖ ≤ ca + cb * ‖G1‖) (hsmall : a0 + b0 * (ω/3) ≤ ω/6)
    (hslack : d * (2 * R + ω/2) + e + ca + cb * (ω/2 + (d * (2 * R + ω/2) + e)) ≤ η) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b * (ω/3) ≤ a0 + b0 * (ω/3) + η ∧
      ‖A - F‖ ≤ a + b * ‖F‖ := by
  set a1 := d * (a0 + 2 * R) + e with ha1
  set b1 := d * (1 + b0) with hb1
  have ha10 : 0 ≤ a1 := by positivity
  have hb10 : 0 ≤ b1 := by positivity
  refine ⟨a0 + a1 + ca + cb * (a0 + a1), b0 + b1 + cb * (1 + b0 + b1), by positivity,
    by positivity, ?_, ?_⟩
  · have hmid : a1 + b1 * (ω/3) ≤ d * (2 * R + ω/2) + e := by
      rw [ha1, hb1]
      have : a0 + 2 * R + (1 + b0) * (ω/3) ≤ 2 * R + ω/2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this hd]
    have hin : a0 + a1 + (1 + b0 + b1) * (ω/3) ≤ ω/2 + (d * (2 * R + ω/2) + e) := by linarith
    have := mul_le_mul_of_nonneg_left hin hcb
    linarith
  · have hG0 : ‖G0‖ ≤ a0 + (1 + b0) * ‖F‖ := by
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

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-- The precision `b` is fixed from `R`: `a` bits for the evaluator constant
and `(166 j + 4669)` scales for the probe accuracy (WP1e). -/
theorem hbits_of_bits {j : ℕ} (e : BlockFlow.Ipm.Nonlinear.Size.ParameterEnvelope c j)
    (hw : BlockWidth I k) (hk : k ≤ I.m) {l : ℕ} (i : Fin c.saddle.q)
    (order : Fiber c.saddle i ≃ Fin l) (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ)
    {κ : ℝ} {a b : ℕ} (hκ : κ ≤ 2 ^ a)
    (hb : a + (166 * j + 4669) * scaleBits d.R ≤ b) :
    κ ≤ min 1 (probeAccuracyAt c k i order (storedTolerance c k) r v) * 2 ^ b := by
  have hlow := probeAccuracyAt_stored_lower c k e hw hk i order r v
  have hB : dyadicScale d.R = (2:ℝ) ^ scaleBits d.R := rfl
  have h1 : (1:ℝ) ≤ dyadicScale d.R := by rw [hB]; exact one_le_pow₀ one_le_two
  have hmin : 1 / dyadicScale d.R ^ (166 * j + 4669) ≤
      min 1 (probeAccuracyAt c k i order (storedTolerance c k) r v) := by
    refine le_min ?_ hlow
    exact (div_le_one (by positivity)).2 (one_le_pow₀ h1)
  refine hκ.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmin (by positivity))
  rw [hB, ← pow_mul, Nat.mul_comm (scaleBits d.R), div_mul_eq_mul_div, one_mul,
    le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ one_le_two hb

/-- Any positive rational rate can be packed with the exact remaining data and
the exact right side at that rate. -/
theorem gathered_exists {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ)
    (hq : RationalData c k i order r v) (rate : ℚ) (hrate : 0 < rate) :
    ∃ x, Gathered c k i order r v x ∧ x.rate = rate ∧
      ∀ j : Fin x.size, ∀ hj : x.size = l,
        (x.rhs j : ℝ) = rhsAt c i order r v x.rate (Fin.cast hj j) := by
  choose base hbase using hq.base
  choose linear hlinear using hq.linear
  choose price hprice using hq.price
  choose mult hmult using hq.mult
  choose old hold using hq.old
  choose num hnum using hq.numer
  obtain ⟨h, hh⟩ := hq.h
  obtain ⟨alpha, halpha⟩ := hq.alpha
  obtain ⟨tau, htau⟩ := hq.tau
  obtain ⟨rad, hrad⟩ := hq.radius
  obtain ⟨rho, hrho⟩ := hq.guard
  obtain ⟨om, hom⟩ := hq.omega
  obtain ⟨f, hf⟩ := pow_unbounded_of_one_lt (R c + 1) (one_lt_two (α := ℝ))
  have hfuel : R c + 1 ≤ (2 : ℝ) ^ exponentCap f :=
    hf.le.trans (pow_le_pow_right₀ one_le_two (Nat.lt_two_pow_self).le)
  let B := bitsAt c k i (storedTolerance c k)
  let mem : Fin l → Member := fun j =>
    (encode (base j), encode (linear j), encode (price j), encode (mult j),
      encode (old j + num j / rate))
  let x : Packet :=
    (((0, if (src c i order).loads then 1 else 0), (1, 2, 0),
      (B, f, grid (l + 2) B, frameBound B), (1, 1, 2 ^ storedBits c k),
      (encode h, encode alpha, encode tau, encode rate),
      (encode rad, encode om, encode rho)), List.ofFn mem)
  have hsize : x.size = l := List.length_ofFn
  have dec : ∀ a : ℚ, decode (encode a) = a := Engine.RationalWords.domain.left
  have get : ∀ j : Fin x.size, x.2.get j = mem (Fin.cast hsize j) := fun j => by
    simp [x]
    rfl
  have hr : x.rate = rate := by simp only [Packet.rate, x, dec]
  refine ⟨x, ⟨hsize, ?_, ?_, ?_, ?_, hr ▸ hrate, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl,
    rfl, le_rfl, hfuel, le_rfl⟩, hr, ?_⟩
  · intro j
    simp only [Packet.base, get, mem, dec, hbase]
  · intro j
    simp only [Packet.linear, get, mem, dec, hlinear]
  · intro j
    simp only [Packet.price, get, mem, dec, hprice]
  · intro j
    simp only [Packet.mult, get, mem, dec, hmult]
  · simpa only [Packet.h, x, dec] using hh
  · simpa only [Packet.alpha, x, dec] using halpha
  · simpa only [Packet.tau, x, dec] using htau
  · change decide ((if (src c i order).loads then 1 else 0 : ℕ) ≠ 0) = _
    cases (src c i order).loads <;> rfl
  · simpa only [Packet.R, x, dec] using hrad
  · simpa only [Packet.rho, x, dec] using hrho
  · simpa only [Packet.omega, x, dec] using hom
  · intro j hj
    simp only [rhsAt, Packet.rhs, get, mem, dec, hr, Rat.cast_add, Rat.cast_div, hold, hnum]

/-- On gathered packets the local solve uses the tight root cap. -/
theorem solveQ_gathered {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    {l : ℕ} {i : Fin c.saddle.q} {order : Fiber c.saddle i ≃ Fin l}
    {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ} {x : Packet}
    (hx : Gathered c k i order r v x) :
    solveQ E s x = searchM (probeQ E s x) (projectL x.G x.K) (fun _ => 0) x.R (x.omega / 2)
      (tightRootCap (x.size + 2) x.B (x.B + x.B)) (x.B + x.B) := by
  unfold solveQ
  rw [rootExp_eq x hx.frameClamp]

theorem rate_close {R q δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hlo : R < q)
    (hhi : q < R * (1 + δ)) : |R - q| ≤ δ * q := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hlo.le)]
  nlinarith [mul_le_mul_of_nonneg_left hlo.le hδ]

/-- Some rate approximation and words `P`, `M` meet `Slack`. The bounds do not
involve the block cost, so this holds for circuits of any degree. -/
theorem slack_exists {l : ℕ} (hk : BlockWidth I k) (i : Fin c.saddle.q)
    (order : Fiber c.saddle i ≃ Fin l) (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ)
    (hr : c.saddle.Dom r) (hq : RationalData c k i order r v) :
    ∃ x, Gathered c k i order r v x ∧ Slack c k i order r v x := by
  set ω := storedTolerance c k with hωd
  have hω : 0 < ω := storedTolerance_pos c k hk
  set η := probeAccuracyAt c k i order ω r v with hηd
  have hη : 0 < η := (probeAccuracyAt_bounds c k i order ω hω r v).1
  have hRv : 0 < R c := radius_pos c
  set n : ℝ := l + 2 with hn
  have hn0 : 0 < n := by positivity
  have hD : 0 < n * (2 * R c + ω / 2) := by positivity
  set δ := min 1 (η / 2 / (n * (2 * R c + ω / 2))) with hδd
  have hδ : 0 < δ := lt_min one_pos (div_pos (by positivity) hD)
  set τ := n * δ * (2 * R c + ω / 2) with hτd
  have hτ0 : 0 ≤ τ := by positivity
  have hτ : τ ≤ η / 2 := by
    have := (le_div_iff₀ hD).1 (min_le_right 1 (η / 2 / (n * (2 * R c + ω / 2))))
    rw [← hδd] at this
    calc τ = δ * (n * (2 * R c + ω / 2)) := by rw [hτd]; ring
      _ ≤ _ := this
  set Rr := max 1 (c.saddle.blockRate r v i) with hRr
  have hRr0 : 0 < Rr := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨rate, hlo, hhi⟩ := exists_rat_btwn (show Rr < Rr * (1 + δ) by
    nlinarith [mul_pos hRr0 hδ])
  have hrate : (0:ℝ) < rate := hRr0.trans hlo
  obtain ⟨x, hx, hxr, hxrhs⟩ := gathered_exists c k i order r v hq rate (by exact_mod_cast hrate)
  have hbase : ∀ j, 0 < (src c i order).base j :=
    Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le i order
  have hh : 0 < (src c i order).h := c.hyp.h_pos
  have hα : 0 < (src c i order).alpha := c.hyp.α_pos
  have htau : 0 < (src c i order).tau := c.active.ipm.1.tau_pos
  have hκ : ∀ j, 0 < costCoeff c i order rate j := fun j => by
    unfold costCoeff
    exact div_pos (mul_pos (hbase j) htau) (mul_pos (mul_pos hα hh) hrate)
  set κmin := 1 / (1 + ∑ j, 1 / costCoeff c i order rate j) with hκd
  have hsum : 0 ≤ ∑ j, 1 / costCoeff c i order rate j :=
    Finset.sum_nonneg fun j _ => (div_pos one_pos (hκ j)).le
  have hmin : 0 < κmin := div_pos one_pos (by linarith)
  have hle : ∀ j, κmin ≤ costCoeff c i order rate j := fun j => by
    have h1 : 1 / costCoeff c i order rate j ≤ 1 + ∑ j, 1 / costCoeff c i order rate j :=
      (Finset.single_le_sum (fun j _ => (div_pos one_pos (hκ j)).le)
        (Finset.mem_univ j)).trans (by linarith)
    have := one_div_le_one_div_of_le (div_pos one_pos (hκ j)) h1
    rw [hκd]
    simpa only [one_div_one_div] using this
  set A := ∑ j, |(src c i order).base j * (src c i order).linear j| with hA
  set Pp := ∑ j, |(src c i order).base j * (src c i order).price j| with hPp
  set Tt := ∑ j, |(src c i order).mult j| with hTt
  have hρ : 0 < margin c k := by
    unfold margin blockRadius Local.radius
    positivity [blockProgress_nonneg c k, c.hyp.h_pos, d.curvature.1]
  set ob := Oracle.ScaledProbe.otherBound (src c i order) (margin c k) A Pp Tt with hob
  set bnd : BlockSolver.Axis c.saddle i → ℝ := fun a => R c + Sum.elim (fun _ => 0)
    (fun m => |H (r m.val) + numer c r v m.val / rate| +
      |ob / ((src c i order).alpha * (src c i order).h) / rate|) a with hbnd
  set O := ∑ a, bnd a with hOd
  have hO : ∀ y : BlockSolver.Space c.saddle i, ‖y‖ ≤ R c → Inexact.Inside (margin c k) y →
      ∑ a, |probeResidual c i order rate (rhsAt c i order r v rate) (fun _ _ => 0) y a| ≤ O := by
    intro y hy hin
    refine Finset.sum_le_sum fun a _ => ?_
    have hHy : |H (y a)| ≤ R c := (abs_H_le_abs _).trans ((abs_coord y _).trans hy)
    rcases a with b | m
    · simpa [probeResidual, hbnd] using hHy
    set q : Fin l → ℝ := fun j => y (.inr (order.symm j)) with hqd
    have hq1 : ∀ j, |q j| ≤ R c := fun j => (abs_coord y _).trans hy
    have hq2 : ∀ j, -1 / (src c i order).h + margin c k ≤ q j := fun j =>
      (hin (order.symm j)).le
    have hmv := Oracle.ScaledProbe.moved_bounds (src c i order) q (R c) (margin c k)
      hh hρ hRv.le hbase hq1 hq2
    have hoth := Oracle.ScaledProbe.other_bound (src c i order) q (margin c k) A Pp Tt
      hh hρ hbase (fun j => (hmv j).2)
      (fun j => Finset.single_le_sum
        (f := fun j => |(src c i order).base j * (src c i order).linear j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      (fun j => Finset.single_le_sum
        (f := fun j => |(src c i order).base j * (src c i order).price j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      (fun j => Finset.single_le_sum (f := fun j => |(src c i order).mult j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) (order m)
    have hblock : |Oracle.blockValue (src c i order) (fun _ _ => 0) q (order m)| ≤
        ob / ((src c i order).alpha * (src c i order).h) := by
      unfold Oracle.blockValue
      simp only [ite_self, mul_zero, zero_add]
      rw [div_mul_eq_mul_div, abs_div, abs_of_pos (mul_pos hα hh)]
      exact div_le_div_of_nonneg_right hoth (mul_pos hα hh).le
    have hb0 : |Oracle.blockValue (src c i order) (fun _ _ => 0) q (order m) / rate| ≤
        |ob / ((src c i order).alpha * (src c i order).h) / rate| := by
      rw [abs_div, abs_div (ob / _)]
      exact div_le_div_of_nonneg_right (hblock.trans (le_abs_self _)) (abs_nonneg _)
    change |H (y (.inr m)) +
      (Oracle.blockValue (src c i order) (fun _ _ => 0) q (order m) / rate -
        rhsAt c i order r v rate (order m))| ≤
      R c + (|H (r m.val) + numer c r v m.val / rate| +
        |ob / ((src c i order).alpha * (src c i order).h) / rate|)
    rw [show rhsAt c i order r v rate (order m) = H (r m.val) + numer c r v m.val / rate by
      simp [rhsAt]]
    refine (abs_add_le _ _).trans (add_le_add hHy ((abs_sub _ _).trans ?_))
    rw [add_comm]
    exact add_le_add le_rfl hb0
  have hO0 : 0 ≤ O := Finset.sum_nonneg fun a _ => by
    rcases a with b | m
    · simpa [hbnd] using hRv.le
    · simp only [hbnd, Sum.elim_inr]; positivity
  set W := ω / 2 + τ with hWd
  have hW : 0 < W := by positivity
  set s := ∑ j, costCoeff c i order rate j + n with hsd
  have hs0 : 0 ≤ s := add_nonneg (Finset.sum_nonneg fun j _ => (hκ j).le) hn0.le
  set M := ⌈2 * O / κmin + 4 * ω / κmin + 8 * O * W / (κmin * η)⌉₊ + 1 with hMd
  set P := 2 ^ Nat.clog 2 (⌈4 * (s * (1 + O / κmin) + s / κmin * W) / η⌉₊ + 1) with hPd
  have hMlt : 2 * O / κmin + 4 * ω / κmin + 8 * O * W / (κmin * η) < M := by
    rw [hMd]; push_cast; exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hPlt : 4 * (s * (1 + O / κmin) + s / κmin * W) / η < P := by
    have h := Nat.le_pow_clog one_lt_two
      (⌈4 * (s * (1 + O / κmin) + s / κmin * W) / η⌉₊ + 1)
    rw [← hPd] at h
    have h' : (⌈4 * (s * (1 + O / κmin) + s / κmin * W) / η⌉₊ : ℝ) + 1 ≤ P := by
      exact_mod_cast h
    exact (Nat.le_ceil _).trans_lt (lt_of_lt_of_le (lt_add_one _) h')
  have t1 : 0 ≤ 2 * O / κmin := by positivity
  have t2 : 0 ≤ 4 * ω / κmin := by positivity
  have t3 : 0 ≤ 8 * O * W / (κmin * η) := by positivity
  have hM0 : (0:ℝ) < M := by rw [hMd]; positivity
  have hP1 : 1 ≤ P := by rw [hPd]; exact Nat.one_le_two_pow
  have hP0 : (0:ℝ) < P := by exact_mod_cast hP1
  have m1 : 2 * O ≤ κmin * M := by
    have := (div_lt_iff₀ hmin).1 (show 2 * O / κmin < M by linarith)
    linarith
  have m2 : 4 * ω ≤ κmin * M := by
    have := (div_lt_iff₀ hmin).1 (show 4 * ω / κmin < M by linarith)
    linarith
  have m3 : 2 * O / (κmin * M) * W ≤ η / 4 := by
    have := (div_lt_iff₀ (mul_pos hmin hη)).1
      (show 8 * O * W / (κmin * η) < M by linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hmin hM0)]
    linarith
  have m4 : s / P * (1 + O / κmin) + s / (P * κmin) * W ≤ η / 4 := by
    have := (div_lt_iff₀ hη).1 hPlt
    rw [show s / P * (1 + O / κmin) + s / (P * κmin) * W =
      (s * (1 + O / κmin) + s / κmin * W) / P by field_simp,
      div_le_iff₀ hP0]
    linarith
  obtain ⟨x', hx'⟩ : ∃ x' : Packet,
      x' = ((x.1.1, x.1.2.1, x.1.2.2.1, (P, M, x.N), x.1.2.2.2.2), x.2) := ⟨_, rfl⟩
  have hr' : x'.rate = rate := by rw [hx']; exact hxr
  have hM' : x'.M = M := by rw [hx']; rfl
  have hP' : x'.P = P := by rw [hx']; rfl
  have hrhs' : ∀ j : Fin x'.size, ∀ hj : x'.size = l,
      |(x'.rhs j : ℝ) - rhsAt c i order r v x'.rate (Fin.cast hj j)| ≤ 0 := by
    subst hx'
    intro j hj
    exact le_of_eq (abs_eq_zero.2 (sub_eq_zero.2 (hxrhs j hj)))
  have hg' : Gathered c k i order r v x' := by
    subst hx'
    exact ⟨hx.size, hx.base, hx.linear, hx.price, hx.mult, hx.rate_pos, hx.h,
      hx.alpha, hx.tau, hx.loads, hx.radius, hx.guard, hx.omega, hx.radiusBits,
      hx.solverGrid, hx.frameClamp, hx.hFuel, hx.answerGrid⟩
  have hrates : ∀ _ : Fiber c.saddle i, |c.saddle.blockRate r v i - x'.rate| ≤ δ * x'.rate := by
    intro m
    have h1 : 1 ≤ c.saddle.blockRate r v i := rate_ge_one c.saddle i r v m
    have he : Rr = c.saddle.blockRate r v i := max_eq_right h1
    rw [hr', ← he]
    exact rate_close hRr0.le hδ.le hlo hhi
  refine ⟨x', hg', ⟨by rw [hP']; exact hP1,
    by rw [hM']; exact Nat.le_add_left 1 _, δ, 0, κmin, O, hδ.le, le_rfl, hmin, hrhs', hrates,
    ?_, ?_,
    by rw [hM']; exact m1, by rw [hM']; exact m2, ?_⟩⟩
  · rw [hr']; exact hle
  · rw [hr']; exact hO
  · dsimp only
    rw [hr', hM', hP', ← hsd, ← hn, ← hωd, ← hηd, mul_zero, add_zero, ← hτd, ← hWd, add_mul]
    linarith

/-- The evaluator words can be chosen without changing the other words. The
precision `b` is the one of `hbits_of_bits`. -/
theorem calls_exists {S : Type} [Layout S] [Formalgo.Code S ℕ] {F : Family} (κ : ℝ) (W₀ : ℕ)
    {j a : ℕ} (e : BlockFlow.Ipm.Nonlinear.Size.ParameterEnvelope c j)
    (hw : BlockWidth I k) (hk : k ≤ I.m) (hκ : κ ≤ 2 ^ a)
    (i : Fin c.saddle.q) (B : Fin F.K)
    (order : Fiber c.saddle i ≃ Fin (F.width B))
    (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ)
    (hcost : localC c i order = F.cost B)
    (hcurv : ∃ L₀, CurvatureBound L₀ (localC c i order))
    (x : Packet) (hx : Gathered c k i order r v x) (hs : Slack c k i order r v x) :
    ∃ x', Gathered c k i order r v x' ∧ Slack c k i order r v x' ∧
      Calls (S := S) (F := F) c k κ W₀ i B order r v x' ∧
      x'.bits = max 1 (a + (166 * j + 4669) * scaleBits d.R) := by
  classical
  set b := max 1 (a + (166 * j + 4669) * scaleBits d.R) with hb
  let value : Fin (F.width B) → ℤ → ℝ := fun m t => (src c i order).base m *
    (if 0 < 1 + (src c i order).h * ((t : ℝ) / x.G)
      then 1 + (src c i order).h * ((t : ℝ) / x.G) else 1)
  let size : Fin (F.width B) → ℤ → ℕ := fun m t =>
    if h : ∃ z : ℚ, (z : ℝ) = value m t then
      Engine.FixedGrid.magnitude (encode h.choose).1 + (encode h.choose).2 else 0
  set N : ℤ := ⌈R c * x.G⌉ with hN
  set W := W₀ + (Finset.univ ×ˢ Finset.Icc (-N) N).sup (fun p => size p.1 p.2) with hW
  refine ⟨(((B.val, x.1.1.2), (b, Precision.scale b, W), x.1.2.2), x.2),
    ⟨hx.size, hx.base, hx.linear, hx.price, hx.mult, hx.rate_pos, hx.h, hx.alpha,
      hx.tau, hx.loads, hx.radius, hx.guard, hx.omega, hx.radiusBits, hx.solverGrid,
      hx.frameClamp, hx.hFuel, hx.answerGrid⟩,
    ⟨hs.one_le_grid, hs.one_le_cap, hs.bounds⟩,
    ⟨rfl, hcost, hcurv, le_max_left _ _, rfl, Nat.le_add_right _ _,
      hbits_of_bits c k e hw hk i order r v hκ (le_max_right _ _), ?_⟩, rfl⟩
  intro m t ht z hz
  change |(t : ℝ) / x.G| ≤ R c at ht
  change (z : ℝ) = value m t at hz
  change SignedRatio.Fits (encode z) W
  have hG : (0:ℝ) < x.G := by
    have : 0 < x.G := by rw [hx.solverGrid]; unfold Regrid.grid; positivity
    exact_mod_cast this
  have htN : t ∈ Finset.Icc (-N) N := by
    rw [abs_div, abs_of_pos hG, div_le_iff₀ hG] at ht
    have h1 := ht.trans (Int.le_ceil (R c * x.G))
    rw [← hN] at h1
    have h2 : |t| ≤ N := by exact_mod_cast h1
    exact Finset.mem_Icc.2 (abs_le.1 h2)
  have hex : ∃ z : ℚ, (z : ℝ) = value m t := ⟨z, hz⟩
  have he : hex.choose = z := by
    have := hex.choose_spec.trans hz.symm
    exact_mod_cast this
  have hsize : size m t ≤ W := by
    refine le_trans ?_ (Nat.le_add_left _ W₀)
    exact Finset.le_sup (f := fun p : Fin (F.width B) × ℤ => size p.1 p.2)
      (b := (m, t)) (Finset.mem_product.2 ⟨Finset.mem_univ _, htN⟩)
  have hsz : size m t = Engine.FixedGrid.magnitude (encode z).1 + (encode z).2 := by
    simp only [size, dif_pos hex, he]
  have hpow : ∀ n : ℕ, n ≤ W → n ≤ 2 ^ W := fun n hn =>
    hn.trans (Nat.lt_two_pow_self).le
  exact ⟨hpow _ (by omega), hpow _ (by omega)⟩

theorem mem_ratField {x : ℝ} : x ∈ ratField ↔ ∃ a : ℚ, (a : ℝ) = x :=
  RingHom.mem_fieldRange

theorem abs_ratField {x : ℝ} (h : x ∈ ratField) : |x| ∈ ratField := by
  rcases abs_choice x with e | e <;> rw [e]
  exacts [h, neg_mem h]

theorem min_ratField {x y : ℝ} (hx : x ∈ ratField) (hy : y ∈ ratField) :
    min x y ∈ ratField := by
  rcases min_choice x y with e | e <;> rw [e] <;> assumption

theorem max_ratField {x y : ℝ} (hx : x ∈ ratField) (hy : y ∈ ratField) :
    max x y ∈ ratField := by
  rcases max_choice x y with e | e <;> rw [e] <;> assumption

theorem H_ratField {x : ℝ} (hx : x ∈ ratField) : H x ∈ ratField := by
  have pos : ∀ y : ℝ, 0 ≤ y → y ∈ ratField → H y ∈ ratField := by
    intro y hy h
    have hb := Execution.Regularizer.dyadic_branch hy
    rw [BlockFlow.Gen.BregGrid.H_affine _ hy hb.1 hb.2]
    exact sub_mem (add_mem (div_mem (add_mem h (one_mem _)) (pow_mem (ofNat_mem _ 2) _))
      (natCast_mem _ _)) (one_mem _)
  rcases le_total 0 x with h | h
  · exact pos x h hx
  · have := pos (-x) (neg_nonneg.2 h) (neg_mem hx)
    rw [H_neg] at this
    simpa using neg_mem this

theorem Hinv_ratField {x : ℝ} (hx : x ∈ ratField) : Hinv x ∈ ratField := by
  have pos : ∀ y : ℝ, 0 ≤ y → y ∈ ratField → Hinv y ∈ ratField := by
    intro y hy h
    have hb := Execution.Regularizer.inverse_branch hy
    rw [BlockFlow.Gen.BregGrid.Hinv_affine _ hy hb.1 hb.2]
    exact sub_mem (mul_mem (pow_mem (ofNat_mem _ 2) _)
      (sub_mem (add_mem h (one_mem _)) (natCast_mem _ _))) (one_mem _)
  rcases le_total 0 x with h | h
  · exact pos x h hx
  · have := pos (-x) (neg_nonneg.2 h) (neg_mem hx)
    rw [BlockFlow.Gen.BregGrid.Hinv_odd] at this
    simpa using neg_mem this

/-- Every datum of `RationalData` is rational on a finite call. The block rate
is not among them: it contains `‖F_i(0)‖₁`, hence the cost gradient at the
trimmed point. -/
theorem rationalData_of_finite {l : ℕ} (i : Fin c.saddle.q)
    (order : Fiber c.saddle i ≃ Fin l) {r : Fin c.saddle.N → ℝ} {v : Fin c.saddle.p → ℝ}
    (h : FiniteCall c r v) : RationalData c k i order r v := by
  have two : (2 : ℝ) ∈ ratField := ofNat_mem _ 2
  have nat : ∀ n : ℕ, (n : ℝ) ∈ ratField := natCast_mem _
  have hL : d.L ∈ ratField := by
    obtain ⟨n, hn⟩ := h.curvature
    rw [hn]; exact nat n
  have hm : (I.m : ℝ) ∈ ratField := nat _
  have hX : ∀ j, c.trimmed.X j ∈ ratField := fun j => by
    obtain ⟨G, hG⟩ := h.trim
    obtain ⟨z, hz⟩ := hG j
    rw [hz]
    exact div_mem (intCast_mem _ z) (nat G)
  have hsqrt : ∀ y : ℝ, Parameters.sqrtUpper y ∈ ratField := by
    intro y
    unfold Parameters.sqrtUpper Parameters.sqrtLarge
    split
    · exact pow_mem two _
    · exact div_mem two (pow_mem two _)
  have hN : refineDimension I c.cuts.length ∈ ratField := by
    unfold refineDimension
    exact add_mem (nat _) (nat _)
  have hΓ : c.trimmed.Γ ∈ ratField := h.gamma
  have hh : c.params.h ∈ ratField := hsqrt _
  have hα : c.params.alpha ∈ ratField := by
    change (4 + 4 * q) * d.L * Parameters.sqrtUpper d.ε⁻¹ ∈ ratField
    exact mul_mem (mul_mem (add_mem (ofNat_mem _ 4) (mul_mem (ofNat_mem _ 4) h.quality)) hL)
      (hsqrt _)
  have hell : c.params.ell ∈ ratField := nat _
  have hmu : c.params.mu ∈ ratField := by
    unfold RefineParameters.mu kappa
    exact div_mem (div_mem (one_mem _) (ofNat_mem _ 10000)) (mul_mem hα (pow_mem hell 3))
  have heta : c.params.eta ∈ ratField := by
    change Parameters.roundedTolerance (I.m : ℝ) c.trimmed.Γ d.L q
      (refineDimension I c.cuts.length) c.params.h c.params.alpha c.params.ell
      c.params.mu ∈ ratField
    unfold Parameters.roundedTolerance
    have h300 : refineDimension I c.cuts.length + 300 * (I.m : ℝ) ∈ ratField :=
      add_mem hN (mul_mem (ofNat_mem _ 300) hm)
    refine min_ratField (div_mem hmu two) (min_ratField ?_ (min_ratField (div_mem hmu h300)
      (min_ratField ?_ ?_)))
    · exact div_mem hΓ (mul_mem (mul_mem (mul_mem (ofNat_mem _ 20) hα) (pow_mem hh 2)) h300)
    · exact div_mem (div_mem (mul_mem hm hh) two)
        (mul_mem (mul_mem (mul_mem (ofNat_mem _ 8) hα) hh)
          (add_mem (mul_mem (ofNat_mem _ 3) hm)
            (mul_mem hh (mul_mem (mul_mem (ofNat_mem _ 1300) hm) hell))))
    · exact div_mem (div_mem (one_mem _) (ofNat_mem _ 1000000))
        (mul_mem (add_mem (ofNat_mem _ 4) (mul_mem (ofNat_mem _ 4) h.quality)) hL)
  have hU : initialBound c ∈ ratField := by
    unfold initialBound refinementU
    exact add_mem (add_mem (add_mem hN (mul_mem (mul_mem (ofNat_mem _ 1200) hm) hell))
      (mul_mem (mul_mem (ofNat_mem _ 9) hm)
        (add_mem (mul_mem two (nat _)) (one_mem _)))) (mul_mem (ofNat_mem _ 12) hm)
  have hcut : ∀ U ∈ ratField, cutoff U ∈ ratField := fun U hU => mul_mem (ofNat_mem _ 260) hU
  have hresp : ∀ U ∈ ratField, responseBound U ∈ ratField := fun U hU =>
    mul_mem (ofNat_mem _ 7) (add_mem hU (hcut U hU))
  have hR : R c ∈ ratField := hresp _ hU
  have hG : baseCost c ∈ ratField := div_mem (mul_mem (ofNat_mem _ 200) hm) h.eps
  have hradius : ∀ B ∈ ratField, Local.radius c.params.h d.L B ∈ ratField := fun B hB => by
    unfold Local.radius
    exact div_mem (one_mem _) (mul_mem (mul_mem (mul_mem (ofNat_mem _ 24) hL) hh)
      (add_mem hB two))
  have hlip : ∀ B ∈ ratField, Local.lip I c.params.alpha d.L B (baseCost c) ∈ ratField :=
      fun B hB => by
    unfold Local.lip Local.modulus Local.growth
    have hg : B + (1 + (B + 2) * (5 * d.L)) * baseCost c ∈ ratField :=
      add_mem hB (mul_mem (add_mem (one_mem _) (mul_mem (add_mem hB two)
        (mul_mem (ofNat_mem _ 5) hL))) hG)
    exact div_mem (mul_mem (add_mem (mul_mem two (add_mem hm (one_mem _)))
      (mul_mem (mul_mem (ofNat_mem _ 576) (pow_mem hL 2)) hg)) (pow_mem (add_mem hB two) 2)) hα
  have hprog : blockProgress c k ∈ ratField := by
    unfold blockProgress localPairBound rate
    exact mul_mem (mul_mem hα (pow_mem hh 2)) (mul_mem (add_mem (add_mem (mul_mem two
      (mul_mem (mul_mem (ofNat_mem _ 200) (add_mem (ofNat_mem _ 800) (mul_mem (ofNat_mem _ 300)
        (mul_mem (add_mem (mul_mem two (nat _)) (one_mem _)) (nat _))))) hU))
      (add_mem (mul_mem two (nat _)) (one_mem _))) two) (pow_mem (hresp _ hU) 2))
  have hρ : blockRadius c k ∈ ratField := hradius _ hprog
  have hguard : margin c k ∈ ratField := div_mem hρ two
  have hs : (2 * (overlap : ℝ) + 1) ∈ ratField := add_mem (mul_mem two (nat _)) (one_mem _)
  have htol : tolerance c k ∈ ratField := by
    have hcr : callRadius c ∈ ratField := by
      unfold callRadius progressBound
      exact hradius _ (mul_mem (mul_mem hα (pow_mem hh 2))
        (mul_mem (ofNat_mem _ 3) (pow_mem hU 2)))
    have hcl : callLip c ∈ ratField := by
      unfold callLip progressBound
      exact hlip _ (mul_mem (mul_mem hα (pow_mem hh 2))
        (mul_mem (ofNat_mem _ 3) (pow_mem hU 2)))
    have hY : priceBound (initialBound c) ∈ ratField :=
      mul_mem two (add_mem (one_mem _) (hresp _ hU))
    have hacc : accuracy (priceBound (initialBound c)) (callRadius c) c.params.eta (callLip c)
        (2 * overlap + 1 : ℕ) ∈ ratField := by
      unfold accuracy distance
      exact min_ratField (one_mem _) (div_mem (pow_mem (min_ratField hcr
        (div_mem heta (add_mem (add_mem two hcl) (by push_cast; exact hs)))) 2)
        (mul_mem two (add_mem (one_mem _) hY)))
    unfold tolerance rootError callPlan plan localError allowance SaddleSystem.lam
    dsimp only
    refine div_mem (div_mem (div_mem ?_ (mul_mem (ofNat_mem _ 64) (add_mem (nat _) (one_mem _))))
      (add_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem _ 4) hY)
        (add_mem (one_mem _) (mul_mem (add_mem (one_mem _) hY) hs)))))
      (mul_mem (add_mem (one_mem _) (hresp _ hU)) (max_ratField (one_mem _) (nat _)))
    exact_mod_cast hacc
  have homega : storedTolerance c k ∈ ratField := by
    unfold storedTolerance BlockSolver.GridResponse.solveTolerance
      BlockSolver.GridResponse.distanceCap blockLip
    exact div_mem (min_ratField hρ (div_mem htol (add_mem (one_mem _) (hlip _ hprog))))
      (mul_mem (mul_mem two (add_mem (one_mem _) hR)) (nat _))
  -- the instance data seen by the saddle system
  have hflow : ∀ e, I.flowOf c.trimmed.X e ∈ ratField := fun e => hX _
  have hload : ∀ u, I.loadOf c.trimmed.X u ∈ ratField := fun u => hX _
  have hw : ∀ e, splitWeights I c.trimmed.X e ∈ ratField := by
    intro e
    unfold splitWeights
    induction e using Fin.addCases with
    | left e => simp only [Fin.addCases_left]; exact hX _
    | right e => simp only [Fin.addCases_right]; exact hX _
  have hcol : ∀ kk row, colQ I c.trimmed.X c.cuts kk row ∈ ratField := by
    intro kk row
    cases kk with
    | inl kk =>
      have hp : ∀ u, ind I (c.cuts.get kk) u /
          (splitGraph I.G).boundary (splitWeights I c.trimmed.X) (c.cuts.get kk) ∈ ratField := by
        intro u
        refine div_mem ?_ ?_
        · unfold ind
          split
          exacts [one_mem _, zero_mem _]
        · refine sum_mem fun e _ => ?_
          split
          exacts [hw e, zero_mem _]
      rcases row with u | e | u
      · exact hp _
      · exact sub_mem (hp _) (hp _)
      · exact zero_mem _
    | inr u =>
      rcases row with a | a | a
      · exact zero_mem _
      · exact zero_mem _
      · change (if a = u then 1 / (4 * I.loadOf c.trimmed.X u) else 0) ∈ ratField
        split
        · exact div_mem (one_mem _) (mul_mem (ofNat_mem _ 4) (hload _))
        · exact zero_mem _
  have hAT : ∀ y : I.Row → ℝ, (∀ a, y a ∈ ratField) → ∀ j, I.AT y j ∈ ratField := by
    intro y hy j
    rcases j with e | e | u
    · exact sub_mem (add_mem (sub_mem (hy _) (hy _)) (hy _)) (mul_mem (h.coeff e) (hy _))
    · exact hy _
    · exact hy _
  have hinflow : ∀ f : Fin I.m → ℝ, (∀ e, f e ∈ ratField) → ∀ u,
      I.G.inflow f u ∈ ratField := by
    intro f hf u
    refine sum_mem fun e _ => sub_mem ?_ ?_ <;> split
    exacts [hf e, zero_mem _, hf e, zero_mem _]
  have hA : ∀ row, I.A c.trimmed.X row - I.rhs row ∈ ratField := by
    intro row
    rcases row with u | e | u
    · refine sub_mem (hinflow _ hflow u) (sub_mem (h.demand u) (hinflow _ h.lower u))
    · exact sub_mem (add_mem (hX _) (hX _)) (sub_mem (h.upper e) (h.lower e))
    · refine sub_mem (sub_mem (hload u) (sum_mem fun e _ => mul_mem (h.coeff e) (hX _)))
        (zero_mem _)
  have hM : ∀ a j, c.saddle.M a j ∈ ratField := fun a j =>
    mul_mem (hX _) (hAT _ (fun row => hcol _ row) _)
  have hg : ∀ j, c.saddle.g j ∈ ratField := fun j =>
    div_mem (sum_mem fun row _ => mul_mem (hcol _ row) (hA row)) hh
  have hsmu : c.saddle.mu ∈ ratField := hmu
  have hpred : ∀ j, c.saddle.predict r v j ∈ ratField := by
    intro j
    unfold SaddleSystem.predict SaddleSystem.priceResidual SaddleSystem.priceRate
      SaddleSystem.aCoef SaddleSystem.bCoef SaddleSystem.mBlock SaddleSystem.MT
    refine Hinv_ratField (sub_mem (H_ratField (h.dual j)) (div_mem ?_ ?_))
    · exact add_mem (add_mem (hg j) (sum_mem fun a _ => mul_mem (hM a j) (h.state a)))
        (mul_mem hsmu (H_ratField (h.dual j)))
    · refine mul_mem (ofNat_mem _ 200) (add_mem (add_mem (add_mem (one_mem _)
        (abs_ratField (h.dual j))) (abs_ratField (hg j))) (sum_mem fun b _ => ?_))
      exact mul_mem (sum_mem fun a _ => abs_ratField (hM a j))
        (add_mem (nat _) (sum_mem fun a _ => abs_ratField (h.state a)))
  have hnum : ∀ a, numer c r v a ∈ ratField := fun a =>
    sub_mem (sum_mem fun j _ => mul_mem (hM a j) (hpred j)) (mul_mem hsmu (H_ratField (h.state a)))
  have q' : ∀ {x : ℝ}, x ∈ ratField → ∃ a : ℚ, (a : ℝ) = x := fun hx => mem_ratField.1 hx
  refine ⟨fun j => q' (hX _), fun j => q' (h.linear _), fun j => q' (hAT _ h.prices _),
    fun j => q' ?_, fun j => q' (H_ratField (h.state _)), fun j => q' (hnum _), q' hh, q' hα,
    q' h.tau, q' hR, q' hguard, q' homega⟩
  change I.mult _ ∈ ratField
  unfold BlockInstance.mult
  split
  exacts [one_mem _, one_mem _, nat _]

/-- The rate word is within a relative error `error + (p + ‖v‖₁)/n` of the
block rate. It needs no evaluator call during a gather. -/
theorem rate_of_sampleWords {D K n : ℕ} {t : Cap.Stored.Trial c.saddle D K}
    (w : Cap.Stored.SampleWords t n) (hn : 0 < n) (r : Fin c.saddle.N → ℝ)
    (v : Fin c.saddle.p → ℝ) (i : Fin c.saddle.q) :
    |c.saddle.blockRate r v i - rateWord c n w.primal r v i| ≤
      (w.error + (c.saddle.p + ∑ j, |v j|) / n) * rateWord c n w.primal r v i := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  set F := univ.filter fun a => c.saddle.blk a = i with hF
  have he : 0 ≤ w.error := (div_nonneg zero_le_one hnr.le).trans w.grid_le
  have hmass : ∀ j, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n =
      ∑ a ∈ F, |value n (truncateReal n (c.saddle.M a j))| := by
    intro j
    unfold Words.Sampler.blockGridMass
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [truncateReal_abs, truncateReal_magnitude]
  have hlo : ∀ j, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n ≤ c.saddle.mBlock i j := fun j => by
    rw [hmass]
    exact sum_le_sum fun a _ => (truncateReal_bound hn _).1
  have hhi : ∀ j, c.saddle.mBlock i j ≤ (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n + F.card / n := by
    intro j
    rw [hmass, show (F.card : ℝ) / n = ∑ _a ∈ F, (1:ℝ) / n by
      rw [sum_const, nsmul_eq_mul, mul_one_div], ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have h := (truncateReal_bound hn (c.saddle.M a j)).2.le
    have h2 := abs_sub_abs_le_abs_sub (c.saddle.M a j) (value n (truncateReal n (c.saddle.M a j)))
    rw [abs_sub_comm] at h2
    linarith
  have ha : ∀ j, 0 ≤ c.saddle.aCoef v j := fun j => by unfold SaddleSystem.aCoef; positivity
  have hp0 : ∑ a ∈ F, (w.primal a : ℝ) / n ≤ ∑ a ∈ F, |c.saddle.F 0 a| :=
    sum_le_sum fun a _ => w.lower a
  have hp1 : ∑ a ∈ F, |c.saddle.F 0 a| ≤ (∑ a ∈ F, (w.primal a : ℝ) / n) + F.card * w.error := by
    rw [show (F.card : ℝ) * w.error = ∑ _a ∈ F, w.error by rw [sum_const, nsmul_eq_mul],
      ← sum_add_distrib]
    exact sum_le_sum fun a _ => by linarith [w.close a]
  have hm0 : ∑ j, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n * c.saddle.aCoef v j ≤
      ∑ j, c.saddle.mBlock i j * c.saddle.aCoef v j :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlo j) (ha j)
  have hsum : ∑ j, c.saddle.aCoef v j = c.saddle.p + ∑ j, |v j| := by
    unfold SaddleSystem.aCoef
    rw [sum_add_distrib]
    simp
  have hm1 : ∑ j, c.saddle.mBlock i j * c.saddle.aCoef v j ≤
      (∑ j, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n * c.saddle.aCoef v j) +
        F.card / n * (c.saddle.p + ∑ j, |v j|) := by
    rw [← hsum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hhi j) (ha j)
  have hcard : (F.card : ℝ) ≤ c.saddle.bCoef r i := by
    unfold SaddleSystem.bCoef
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have hrate : 200 * (F.card : ℝ) ≤ rateWord c n w.primal r v i := by
    unfold rateWord
    have h1 : 0 ≤ ∑ a ∈ F, (w.primal a : ℝ) / n := sum_nonneg fun _ _ => by positivity
    have h2 : 0 ≤ ∑ j, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n * c.saddle.aCoef v j :=
      sum_nonneg fun j _ => mul_nonneg (by positivity) (ha j)
    linarith
  have hE : 0 ≤ w.error + (c.saddle.p + ∑ j, |v j|) / n := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hrate hE)
  have hdiff : c.saddle.blockRate r v i - rateWord c n w.primal r v i =
      200 * ((∑ a ∈ F, |c.saddle.F 0 a|) - (∑ a ∈ F, (w.primal a : ℝ) / n)) +
      200 * ((∑ j, c.saddle.mBlock i j * c.saddle.aCoef v j) -
        ∑ j, (Words.Sampler.blockGridMass c.saddle n i j : ℝ) / n * c.saddle.aCoef v j) := by
    unfold SaddleSystem.blockRate rateWord
    change 200 * (c.saddle.bCoef r i + (∑ a ∈ F, |c.saddle.F 0 a|) + _) -
      200 * (c.saddle.bCoef r i + (∑ a ∈ F, (w.primal a : ℝ) / n) + _) = _
    ring
  have hfin : (w.error + (c.saddle.p + ∑ j, |v j|) / n) * (200 * (F.card : ℝ)) =
      200 * (F.card * w.error) + 200 * (F.card / n * (c.saddle.p + ∑ j, |v j|)) := by ring
  rw [hdiff, abs_of_nonneg (by linarith), hfin]
  linarith

theorem provider_reads {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (h : Trial.Head (Ctx S)) :
    Trial.Reads (provider E) h (oracle E h.ctx h.fixed.2) := by
  intro z i fuel
  have : blockOf (Trial.selectedAt h.fixed z i fuel) = i := Nat.add_sub_cancel_left _ _
  unfold provider oracle packetAt
  rw [this]
  rfl

theorem search_accepts {n : ℕ} (probe : Dense.DomainCall ℚ n)
    (project : Dense.Frame ℚ n → Method (OpRet ℚ) (Dense.Frame ℚ n)) (M : ℕ)
    (P : Dense.Vec ℚ n → Prop) (hp : ∀ y, evalRat (probe y) = some none → P y) :
    ∀ (m : ℕ) (s st : Dense.Frame ℚ n) (z : Dense.Vec ℚ n),
      evalRat (tightRunM probe project M m s) = some (some z, st) → P z := by
  intro m
  induction m with
  | zero =>
    intro s st z h
    simp [tightRunM] at h
  | succ m ih =>
    intro s st z h
    rw [tightRunM, evalRat_bind] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    cases a with
    | none =>
      simp only [evalRat_pure, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ hp _ ha
    | some a =>
      simp only [evalRat_bind] at h
      obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact ih _ _ _ h

theorem dot_value {n : ℕ} (a b : Dense.Vec ℚ n) :
    evalRat (Dense.dotM 0 a b) = some (∑ j, a j * b j) := by
  have go : ∀ (l : List (Fin n)) (s : ℚ),
      evalRat (l.foldlM (Dense.dotStep a b) s) = some (s + (l.map fun j => a j * b j).sum) := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons j l ih =>
      intro s
      have h : evalRat (Dense.dotStep a b s j) = some (s + a j * b j) := by
        unfold Dense.dotStep
        rw [evalRat_bind, evalRat_ask]
        exact evalRat_ask _
      rw [List.foldlM_cons, evalRat_bind, h, Option.bind_some, ih, List.map_cons,
        List.sum_cons, add_assoc]
  unfold Dense.dotM
  rw [go, zero_add, Fin.sum_univ_def]

/-- A center is accepted only inside the starting ball. -/
theorem probe_accepts {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) (y : Dense.Vec ℚ (x.size + 2))
    (h : evalRat (probeQ E s x y) = some none) : ∑ j, y j * y j ≤ x.R ^ 2 := by
  rw [probeQ, evalRat_bind, dot_value, Option.bind_some, evalRat_bind] at h
  obtain ⟨inside, hin, h⟩ := Option.bind_eq_some_iff.1 h
  rw [evalRat_ask] at hin
  cases inside with
  | false => simp at h
  | true =>
    exact of_decide_eq_true (Option.some.inj hin)

/-- On every input the answer has at most one word per member, each canonical
and of magnitude at most the packet's radius. -/
theorem answer_bounded {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
    (x : Packet) : (answer E s x).length ≤ x.size ∧
      ∀ w ∈ answer E s x, canonical w ∧ |Engine.FixedGrid.value x.N w| ≤ |(x.R : ℝ)| := by
  unfold answer
  split
  case h_2 => simp
  case h_1 z st h =>
    refine ⟨by simp, fun w hw => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hw
    unfold solveQ searchM at h
    rw [evalRat_bind] at h
    obtain ⟨init, _, h⟩ := Option.bind_eq_some_iff.1 h
    have hz := search_accepts _ _ _ (fun y => ∑ j, y j * y j ≤ x.R ^ 2)
      (probe_accepts E s x) _ _ _ _ h
    have hj : z ⟨j.val + 2, by omega⟩ * z ⟨j.val + 2, by omega⟩ ≤ x.R ^ 2 :=
      (Finset.single_le_sum (f := fun a => z a * z a) (fun a _ => mul_self_nonneg _)
        (Finset.mem_univ _)).trans hz
    rw [← sq] at hj
    have habs : |((z ⟨j.val + 2, by omega⟩ : ℚ) : ℝ)| ≤ |(x.R : ℝ)| := by
      exact_mod_cast sq_le_sq.1 hj
    rw [SignedRatio.convert_eq, Engine.RationalWords.model_encode]
    refine ⟨truncateReal_canonical _ _, ?_⟩
    rcases Nat.eq_zero_or_pos x.N with hN | hN
    · simp [Engine.FixedGrid.value, hN]
    · exact (truncateReal_bound hN _).1.trans habs

theorem headOf_static {Ctx' : Type} {hk : BlockWidth I k} (ctx : Ctx')
    (l : CallSetup.ApproxLocal c hk) (slot : LocalBlock.Slots c.saddle) :
    (Trial.headOf ctx l slot).fixed.2 =
      staticOf c l.n slot (offsetWords l.words.primal) := rfl

/-- The canonical-word part of `Trial.AnswersBounded`. -/
theorem answers_bounded {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    {F : Family} {κ : ℝ} {W₀ : ℕ} (hk : BlockWidth I k) {size : Fin c.saddle.q → ℕ}
    {order : ∀ i, Fiber c.saddle i ≃ Fin (size i)} {ctx : Ctx S}
    (l : CallSetup.ApproxLocal c hk)
    (hg : CtxGood c k F κ W₀ size order l.n ctx) (offset : Fin c.saddle.N → Parts) :
    Trial.AnswersBounded l
      (oracle E ctx (staticOf c l.n (slotsBy c.saddle size order) offset)) := by
  intro z _ _ i
  set static := staticOf c l.n (slotsBy c.saddle size order) offset with hs
  set x := gather ctx.2 static z i.val with hx
  have hsize : x.size = size i := by
    rw [hx]
    unfold gather Packet.size
    simp [hg.members i]
  have hR : (x.R : ℝ) = R c := hg.radius
  have hN : x.N = l.n := rfl
  have hwidth : size i ≤ k := by
    have h1 := system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp c.active.ipm.1.tau_pos.le hk i
    have h2 : size i = c.saddle.blockDim i := by
      have := Fintype.card_congr (order i)
      rw [Fintype.card_fin, Fintype.card_subtype] at this
      exact this.symm
    rw [h2]; exact h1
  have hb := answer_bounded E ctx.1 x
  refine ⟨?_, fun w hw => ?_⟩
  · change (answer E ctx.1 x).length ≤ k
    exact hb.1.trans (hsize ▸ hwidth)
  · have h := hb.2 w hw
    refine ⟨h.1, ?_⟩
    rw [← hN]
    refine h.2.trans ?_
    rw [hR, abs_of_pos (radius_pos c)]
    change responseBound (initialBound c) ≤ priceBound (initialBound c)
    unfold priceBound
    have : 0 ≤ responseBound (initialBound c) := (radius_pos c).le
    linarith

end BlockFlow.Word.BlockStep

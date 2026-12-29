import BlockFlow.Word.Applications.High.Codec
import BlockFlow.Applications.Circuit.Precision.Physical.ScalarRegions

/-!
# Compiled interiorization and `SmoothClip.total` approximate evaluator (`EvalTotal`)

Runs inside the wide VM during both Stage 1 (bisection) and Stage 2 (verification) of `THigh`:
Given `(h : ParsedHigh, store : ClipStore, (b_eval, S_eval, W_eval), y : Word.Output)`:
1. Normalizes `y`'s edge flows and computes exact rational `y_tilde = interiorFlow x.1 y.flow`
   with common denominator `D_out = h.interiorDen * U * D_y` (`O(m)`).
2. Accumulates exact group loads `z_j` over `D_load = U * D_out` as `SignedRatio.Ratio`s (`O(m + J)`).
3. Builds the ascending-order CSR block directory `(dir, members)` in `O(J + K)` time.
4. Evaluates each block `B = 0, ..., K - 1` via `E : Evaluator ClipStore` and sums the floating
   values with `FloatWords.additionRegion` (`O(J + K * (1 + T_q + b_eval))`).
5. Tests `real b_eval v_sum ≤ 1 / 2` via exact `isLeHalf S_eval v_sum`.

Proves:
- Exact flow decoding: `y_tilde.flow = interiorFlow x.1 y.flow`, `0 < y_tilde.2.1`,
  `y_tilde.2.2.1.length = x.1.m`.
- Relative `1 / 16` accuracy (`TotalApprox`) whenever `y` is feasible, `2 ^ b_eval ≥ max (32 * κ) (64 * K)`,
  and `W_eval` covers `W₀` and the load numerators/denominators.
- Exact threshold test: `accFlag = 1 ↔ real b_eval v_sum ≤ 1 / 2`.
- Total cost `O((m + J + K * (1 + T_q + b_eval)) + 1)`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.High

open Engine Engine.Library Engine.SignedRatio
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow BlockFlow.Gen.Curvature BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Scaling BlockFlow.Applications.Scaling.SmoothClip
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. Exact threshold `isLeHalf` and floating-sum error bounds -/

/-- Exact test for `real b w ≤ 1 / 2` when `S = scale b` and `Valid b w`. -/
def isLeHalf (S : ℕ) (w : Words) : ℕ :=
  if w.2 = 0 ∨ w.1.1 + 1 < w.1.2 ∨ (w.1.1 + 1 = w.1.2 ∧ w.2 ≤ S) then 1 else 0

theorem isLeHalf_iff (b : ℕ) (w : Words) (hw : Valid b w) :
    isLeHalf (scale b) w = 1 ↔ real b w ≤ 1 / 2 := by
  unfold isLeHalf
  have hS_pos : (0 : ℝ) < scale b := by unfold scale; positivity
  rcases hw with hm0 | ⟨hlo, hhi⟩
  · simp only [hm0, true_or, ↓reduceIte, true_iff]
    unfold real FloatWords.model Precision.decode
    simp [hm0]
  · have hm_ne : w.2 ≠ 0 := by
      have : 1 ≤ scale b := Nat.one_le_two_pow; omega
    have hfrac_lo : (1 : ℝ) ≤ (w.2 : ℝ) / scale b := by
      rw [one_le_div hS_pos]; exact_mod_cast hlo
    have hfrac_hi : (w.2 : ℝ) / scale b < 2 := by
      rw [div_lt_iff₀ hS_pos]; exact_mod_cast hhi
    set e : ℤ := (w.1.1 : ℤ) - (w.1.2 : ℤ) with he_def
    have hreal : real b w = ((w.2 : ℝ) / scale b) * (2 : ℝ) ^ e := by
      unfold real FloatWords.model Precision.decode FixedGrid.integer scale; rfl
    split_ifs with hcond
    · simp only [true_iff]
      rcases hcond with h0 | hlt | ⟨heq, hle⟩
      · exact absurd h0 hm_ne
      · have he_le : e ≤ -2 := by omega
        have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_le
        have h2m2 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
        have hpow_le : (2 : ℝ) ^ e ≤ 1 / 4 := hpow.trans_eq h2m2
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ e := by positivity
        rw [hreal]
        have hmul : (w.2 : ℝ) / scale b * (2 : ℝ) ^ e ≤ 2 * (1 / 4) :=
          mul_le_mul hfrac_hi.le hpow_le hpow_nn (by norm_num)
        linarith only [hmul]
      · have he_eq : e = -1 := by omega
        have h2m1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
        have hfrac_le1 : (w.2 : ℝ) / scale b ≤ 1 := by
          rw [div_le_one hS_pos]; exact_mod_cast hle
        rw [hreal, he_eq, h2m1]
        linarith only [hfrac_le1]
    · simp only [false_iff, not_le]
      push Not at hcond
      obtain ⟨_, hge, hgt⟩ := hcond
      rcases Nat.eq_or_lt_of_le hge with heq | hlt
      · have hgt' : scale b < w.2 := hgt heq.symm
        have he_eq : e = -1 := by omega
        have h2m1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
        have hfrac_gt1 : 1 < (w.2 : ℝ) / scale b := by
          rw [one_lt_div hS_pos]; exact_mod_cast hgt'
        rw [hreal, he_eq, h2m1]
        linarith only [hfrac_gt1]
      · have he_nn : (0 : ℤ) ≤ e := by omega
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ e := by
          simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_nn
        rw [hreal]
        nlinarith only [hfrac_lo, hpow]

/-- Raw value growth bound of `FloatWords.addWords` on arbitrary inputs (no `Valid` needed). -/
theorem addWords_raw_bounds (S : ℕ) (a c : Words) :
    let res := addWords (S, a, c)
    res.1.1 ≤ max (max a.1.1 a.1.2) (max c.1.1 c.1.2) + 1 ∧
    res.1.2 ≤ max (max a.1.1 a.1.2) (max c.1.1 c.1.2) ∧
    res.2 ≤ max (2 * S) (max a.2 c.2) := by
  have hfin : ∀ (p d : ℕ) (e : FixedGrid.Parts),
      let r := finish ((p, d), e)
      r.1.1 ≤ e.1 ∧ r.1.2 ≤ e.2 ∧ r.2 ≤ p / d := by
    intro p d e
    unfold finish; dsimp only; omega
  have hnorm_add : ∀ (e : FixedGrid.Parts),
      (FixedGrid.add e (1, 0)).1 ≤ e.1 + 1 ∧ (FixedGrid.add e (1, 0)).2 ≤ e.2 := by
    intro e; unfold FixedGrid.add FixedGrid.normalize; dsimp only; omega
  have halign : ∀ (x y : Words) (q : ℕ),
      let r := finish (aligned S x y q)
      r.1.1 ≤ max (max x.1.1 x.1.2) (max y.1.1 y.1.2) + 1 ∧
      r.1.2 ≤ max (max x.1.1 x.1.2) (max y.1.1 y.1.2) ∧
      r.2 ≤ max (2 * S) (max x.2 y.2) := by
    intro x y q
    unfold aligned
    dsimp only
    split_ifs with hx0 hy0 hge
    · obtain ⟨h1, h2, h3⟩ := hfin y.2 1 y.1
      rw [Nat.div_one] at h3
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hfin x.2 1 x.1
      rw [Nat.div_one] at h3
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hfin (x.2 * q + y.2) (2 * q) (FixedGrid.add x.1 (1, 0))
      obtain ⟨ha1, ha2⟩ := hnorm_add x.1
      have hdiv : (x.2 * q + y.2) / (2 * q) ≤ max x.2 y.2 := by
        cases q with
        | zero => simp
        | succ q' =>
          rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 2 * (q' + 1))]
          have h1' : x.2 * (q' + 1) ≤ max x.2 y.2 * (q' + 1) :=
            Nat.mul_le_mul_right _ (le_max_left _ _)
          have h2' : y.2 ≤ max x.2 y.2 * (q' + 1) :=
            (le_max_right x.2 y.2).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q'))
          have hmul : 2 * (q' + 1) * max x.2 y.2 = 2 * (max x.2 y.2 * (q' + 1)) := by ring
          omega
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hfin (x.2 * q + y.2) q x.1
      have hdiv : (x.2 * q + y.2) / q ≤ 2 * S := by
        cases q with
        | zero => simp
        | succ q' =>
          have hlt : x.2 * (q' + 1) + y.2 < (q' + 1) * (2 * S) := by
            have h1' : 2 * S * (q' + 1) = (q' + 1) * (2 * S) := Nat.mul_comm _ _
            omega
          exact (Nat.div_lt_of_lt_mul hlt).le
      exact ⟨by omega, by omega, by omega⟩
  unfold addWords addRequest
  dsimp only
  have hord := ordered_spec a c
  rcases hord.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact halign a c _
  · rw [h1, h2]
    have ha := halign c a (cappedPower (alignPowerInput (S, a, c)).1 (alignPowerInput (S, a, c)).2)
    omega

/-- Bernoulli inequality `(1 - x) ^ n ≥ 1 - n * x` for `x ≤ 1`. -/
private theorem one_sub_pow_ge (x : ℝ) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have h2 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : (n : ℝ) * x ^ 2 ≥ 0 := by positivity
    nlinarith

/-- Induction bound for summing `K` floating-point `Words` with `addWords`. -/
theorem floatSum_accuracy (b K : ℕ) (ws : Fin K → Words) (exact : Fin K → ℝ)
    (hw : ∀ B, Valid b (ws B))
    (hex : ∀ B, 0 ≤ exact B)
    (hacc : ∀ B, |real b (ws B) - exact B| ≤ (1 / 32 : ℝ) * exact B)
    (hbK : 64 * K ≤ scale b) :
    let sumW := (List.range K).foldl
      (fun acc i => if h : i < K then addWords (scale b, acc, ws ⟨i, h⟩) else acc) ((0, 0), 0)
    Valid b sumW ∧
    |real b sumW - ∑ B, exact B| ≤ (1 / 16 : ℝ) * ∑ B, exact B := by
  have hS_pos : (0 : ℝ) < scale b := by unfold scale; positivity
  have hS1 : (1 : ℝ) ≤ scale b := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ scale b)
  have hinv_le : 1 / (scale b : ℝ) ≤ 1 := by rw [div_le_one hS_pos]; exact hS1
  have hstep : ∀ k (hk : k ≤ K),
      let w := (List.range k).foldl
        (fun acc i => if h : i < K then addWords (scale b, acc, ws ⟨i, h⟩) else acc) ((0, 0), 0)
      Valid b w ∧
      (1 - 1 / (scale b : ℝ)) ^ k *
          (∑ B ∈ Finset.univ.filter (fun B : Fin K => B.val < k), real b (ws B)) ≤ real b w ∧
      real b w ≤ ∑ B ∈ Finset.univ.filter (fun B : Fin K => B.val < k), real b (ws B) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Or.inl rfl, ?_, ?_⟩ <;> simp [real, FloatWords.model, Precision.decode]
    | succ k ih =>
      obtain ⟨hv, hlo, hhi⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      have hklt : k < K := by omega
      rw [dif_pos hklt]
      set prev := (List.range k).foldl
        (fun acc i => if h : i < K then addWords (scale b, acc, ws ⟨i, h⟩) else acc) ((0, 0), 0)
      set B0 : Fin K := ⟨k, hklt⟩
      have hset : (Finset.univ.filter fun B : Fin K => B.val < k + 1) =
          (Finset.univ.filter fun B : Fin K => B.val < k) ∪ {B0} := by
        ext B; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inl hlt'
          · exact Or.inr (Fin.ext heq)
        · rintro (hlt | rfl)
          · exact Nat.lt_succ_of_lt hlt
          · exact Nat.lt_succ_self k
      have hdisj : Disjoint (Finset.univ.filter fun B : Fin K => B.val < k) {B0} := by
        rw [Finset.disjoint_singleton_right]; simp [B0]
      have hsum_eq : ∑ B ∈ Finset.univ.filter (fun B : Fin K => B.val < k + 1), real b (ws B) =
          (∑ B ∈ Finset.univ.filter (fun B : Fin K => B.val < k), real b (ws B)) +
          real b (ws B0) := by
        rw [hset, Finset.sum_union hdisj, Finset.sum_singleton]
      have hadd := addWords_bounds b prev (ws B0) hv (hw B0)
      have hval : Valid b (addWords (scale b, prev, ws B0)) :=
        (add_correct b prev (ws B0) hv (hw B0)).2
      refine ⟨hval, ?_, ?_⟩
      · rw [hsum_eq, pow_succ]
        have h1m : 0 ≤ 1 - 1 / (scale b : ℝ) := sub_nonneg.mpr hinv_le
        have h1m_le : 1 - 1 / (scale b : ℝ) ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (scale b : ℝ) := by positivity
          linarith
        have hpow_le1 : (1 - 1 / (scale b : ℝ)) ^ k ≤ 1 := pow_le_one₀ h1m h1m_le
        have hws_nn : 0 ≤ real b (ws B0) := by
          unfold real FloatWords.model Precision.decode; positivity
        have hB0_le : (1 - 1 / (scale b : ℝ)) ^ k * real b (ws B0) ≤ real b (ws B0) :=
          mul_le_of_le_one_left hws_nn hpow_le1
        have hcomb : (1 - 1 / (scale b : ℝ)) ^ k *
            ((∑ B ∈ Finset.univ.filter (fun B : Fin K => B.val < k), real b (ws B)) +
              real b (ws B0)) ≤ real b prev + real b (ws B0) := by
          rw [mul_add]; linarith only [hlo, hB0_le]
        have hmul := mul_le_mul_of_nonneg_right hcomb h1m
        linarith only [hadd.1, hmul]
      · rw [hsum_eq]; linarith only [hadd.2, hhi]
  obtain ⟨hv, hlo, hhi⟩ := hstep K le_rfl
  have hfilt : (Finset.univ.filter fun B : Fin K => B.val < K) = Finset.univ := by
    ext B; simp
  rw [hfilt] at hlo hhi
  refine ⟨hv, ?_⟩
  have hsum_lo : (31 / 32 : ℝ) * ∑ B, exact B ≤ ∑ B, real b (ws B) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B _ => ?_
    have h1 := (abs_le.mp (hacc B)).1
    linarith only [h1]
  have hsum_hi : ∑ B, real b (ws B) ≤ (33 / 32 : ℝ) * ∑ B, exact B := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B _ => ?_
    have h1 := (abs_le.mp (hacc B)).2
    linarith only [h1]
  have hbern : 1 - (K : ℝ) / (scale b : ℝ) ≤ (1 - 1 / (scale b : ℝ)) ^ K := by
    have := one_sub_pow_ge (1 / (scale b : ℝ)) hinv_le K
    rwa [mul_one_div] at this
  have hKS : (K : ℝ) / (scale b : ℝ) ≤ 1 / 64 := by
    rw [div_le_div_iff₀ hS_pos (by norm_num : (0 : ℝ) < 64)]
    have : (64 * K : ℝ) ≤ (scale b : ℝ) := by exact_mod_cast hbK
    linarith only [this]
  have hsum_nn : 0 ≤ ∑ B, exact B := Finset.sum_nonneg fun B _ => hex B
  have hws_sum_nn : 0 ≤ ∑ B, real b (ws B) :=
    Finset.sum_nonneg fun B _ => by unfold real FloatWords.model Precision.decode; positivity
  have hlo2 : (63 / 64 : ℝ) * ∑ B, real b (ws B) ≤
      (1 - 1 / (scale b : ℝ)) ^ K * ∑ B, real b (ws B) :=
    mul_le_mul_of_nonneg_right (by linarith only [hbern, hKS]) hws_sum_nn
  rw [abs_le]
  constructor
  · nlinarith only [hlo, hlo2, hsum_lo, hsum_nn]
  · linarith only [hhi, hsum_hi, hsum_nn]

/-! ## 2. Quartic envelope helper for `Scan` loops -/

/-- Monotone polynomial envelope `4 * m^4 + 4 * k * m^3 + 4 * m + 1` for accumulation scans. -/
def quarticEnvelope : Envelope where
  eval m k := 4 * m * m * m * m + 4 * k * m * m * m + 4 * m + 1
  mono := by
    intro m₁ m₂ k₁ k₂ hm hk_le
    have h1 : m₁ * m₁ ≤ m₂ * m₂ := Nat.mul_le_mul hm hm
    have h2 : m₁ * m₁ * m₁ ≤ m₂ * m₂ * m₂ := Nat.mul_le_mul h1 hm
    have h3 : m₁ * m₁ * m₁ * m₁ ≤ m₂ * m₂ * m₂ * m₂ := Nat.mul_le_mul h2 hm
    have hk : 4 * k₁ * (m₁ * m₁ * m₁) ≤ 4 * k₂ * (m₂ * m₂ * m₂) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hk_le) h2
    have h4 : ∀ k a, 4 * k * a * a * a = 4 * k * (a * a * a) := fun k a => by ring
    rw [h4 k₁ m₁, h4 k₂ m₂]
    nlinarith only [hm, h3, hk]
  covers := fun m _ => by omega
  small := by
    intro α _ f g hf hg
    letI := hf
    letI := hg
    have h2 : Growth (fun x => f x * f x) := Growth.mul
    have h3 : Growth (fun x => f x * f x * f x) := Growth.mul
    have h4 : Growth (fun x => f x * f x * f x * f x) := Growth.mul
    have h4' : Growth (fun x => 4 * f x * f x * f x * f x) := by
      have : (fun x => 4 * f x * f x * f x * f x) = (fun x => 4 * (f x * f x * f x * f x)) := by
        funext x; ring
      rw [this]; exact Growth.mul
    have hgk : Growth (fun x => 4 * g x) := Growth.mul
    have hk' : Growth (fun x => 4 * g x * f x * f x * f x) := by
      have : (fun x => 4 * g x * f x * f x * f x) = (fun x => (4 * g x) * (f x * f x * f x)) := by
        funext x; ring
      rw [this]; exact Growth.mul
    have hl : Growth (fun x => 4 * f x) := Growth.mul
    have hsum1 : Growth (fun x => 4 * f x * f x * f x * f x + 4 * g x * f x * f x * f x) :=
      Growth.add
    have hsum2 : Growth (fun x => 4 * f x * f x * f x * f x + 4 * g x * f x * f x * f x + 4 * f x) :=
      Growth.add
    exact Growth.add (f := fun x => 4 * f x * f x * f x * f x + 4 * g x * f x * f x * f x + 4 * f x)
      (g := fun _ => 1)

def quarticScanBound {P A : Type} [Layout P] [Layout A] [Code P Nat] [Code A Nat]
    (f : Physical.Scan.State P A → Physical.Scan.State P A)
    (fee : Physical.Scan.State P A → Nat)
    (h1 : ∀ s, (f s).1 = s.1)
    (hrem : ∀ s, (f s).2.2 = s.2.2 - 1)
    (invA : ℕ → ℕ → P → A → Prop)
    (hstart : ∀ M (s : Physical.Scan.State P A), SizeOK M s.1 → SizeOK M s.2 → invA M 0 s.1 s.2.1)
    (hstep : ∀ M k (s : Physical.Scan.State P A), SizeOK M s.1 → invA M k s.1 s.2.1 →
      s.2.2 < M → invA M (k + 1) s.1 (f s).2.1)
    (hfits : ∀ M k (s : Physical.Scan.State P A), SizeOK M s.1 → invA M k s.1 s.2.1 →
      SizeOK (quarticEnvelope.eval M k) s.2.1) :
    IterationBound (Kernel.call f fee) where
  cap := quarticEnvelope
  inv M k s := SizeOK M s.1 ∧ invA M k s.1 s.2.1 ∧ s.2.2 < M
  start h := by
    obtain ⟨hP, hA⟩ := SizeOK.pair_iff.mp h
    obtain ⟨_, hrem0⟩ := SizeOK.pair_iff.mp hA
    exact ⟨hP, hstart _ _ hP hA, SizeOK.nat_iff.mp hrem0⟩
  step := by
    intro M k x y j h hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨by rw [h1]; exact h.1, ?_, ?_⟩
    · rw [h1]; exact hstep M k x h.1 h.2.1 h.2.2
    · rw [hrem]; exact (Nat.sub_le _ _).trans_lt h.2.2
  fits := by
    intro M k s _ h
    exact SizeOK.pair_iff.mpr ⟨SizeOK.widen h.1 (quarticEnvelope.covers M k),
      SizeOK.pair_iff.mpr ⟨hfits M k s h.1 h.2.1,
        SizeOK.nat_iff.mpr (lt_of_lt_of_le h.2.2 (quarticEnvelope.covers M k))⟩⟩

noncomputable def quarticScanRegion {P A : Type} [Layout P] [Layout A] [Code P Nat] [Code A Nat]
    [Loader (Physical.Scan.State P A)] [Layout.MetricBound (Physical.Scan.State P A)]
    (f : Physical.Scan.State P A → Physical.Scan.State P A) (b : VerifiedRegion f)
    (test : CheckedProbe (Countdown.more (Physical.Scan.remaining (P := P) (A := A)) Physical.Scan.flag))
    (h1 : ∀ s, (f s).1 = s.1)
    (hrem : ∀ s, (f s).2.2 = s.2.2 - 1)
    (invA : ℕ → ℕ → P → A → Prop)
    (hstart : ∀ M (s : Physical.Scan.State P A), SizeOK M s.1 → SizeOK M s.2 → invA M 0 s.1 s.2.1)
    (hstep : ∀ M k (s : Physical.Scan.State P A), SizeOK M s.1 → invA M k s.1 s.2.1 →
      s.2.2 < M → invA M (k + 1) s.1 (f s).2.1)
    (hfits : ∀ M k (s : Physical.Scan.State P A), SizeOK M s.1 → invA M k s.1 s.2.1 →
      SizeOK (quarticEnvelope.eval M k) s.2.1) :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag f) :=
  VerifiedRegion.countdown Physical.Scan.remaining Physical.Scan.flag f b test
    (fun s _ => hrem s)
    (quarticScanBound f b.plan.cost h1 hrem invA hstart hstep hfits)

/-! ## 3. Helper lemmas for `SizeOK` and `FixedGrid.normalize` -/

private theorem sizeOK_default_parts {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : FixedGrid.Parts) :=
  SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hM, SizeOK.nat_iff.mpr hM⟩

private theorem sizeOK_default_edge {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : ParsedEdge) := by
  simp only [default, SizeOK.pair_iff, SizeOK.nat_iff]
  exact ⟨⟨hM, hM⟩, ⟨⟨hM, hM⟩, ⟨hM, hM⟩, ⟨hM, hM⟩⟩, ⟨hM, hM⟩⟩

private theorem sizeOK_default_ratio {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : SignedRatio.Ratio) :=
  SizeOK.pair_iff.mpr ⟨sizeOK_default_parts hM, SizeOK.nat_iff.mpr hM⟩

private theorem sizeOK_normalize {M : ℕ} {p : FixedGrid.Parts} (hp : SizeOK M p) :
    SizeOK M (FixedGrid.normalize p) := by
  rcases p with ⟨a, b⟩
  simp only [SizeOK.pair_iff, SizeOK.nat_iff] at hp
  unfold FixedGrid.normalize
  simp only [SizeOK.pair_iff, SizeOK.nat_iff]
  omega

private theorem raw_normalize (p : FixedGrid.Parts) :
    FixedGrid.raw (FixedGrid.normalize p) = FixedGrid.raw p := by
  rcases p with ⟨a, b⟩
  unfold FixedGrid.normalize FixedGrid.raw
  by_cases h : b ≤ a
  · have h0 : b - a = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, Nat.cast_sub h]; simp
  · have hlt : a ≤ b := by omega
    have h0 : a - b = 0 := Nat.sub_eq_zero_of_le hlt
    rw [h0, Nat.cast_sub hlt]; simp

private theorem magnitude_normalize_eq_abs (p : FixedGrid.Parts) :
    (FixedGrid.magnitude (FixedGrid.normalize p) : ℝ) = |FixedGrid.raw p| := by
  rcases p with ⟨a, b⟩
  unfold FixedGrid.normalize FixedGrid.magnitude FixedGrid.raw
  by_cases h : b ≤ a
  · have h0 : b - a = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hlt : a ≤ b := by omega
    have h0 : a - b = 0 := Nat.sub_eq_zero_of_le hlt
    rw [h0, Nat.zero_add, Nat.cast_sub hlt, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hlt)),
      neg_sub]

/-! ## 4. Pass 1: Interiorize edge flows (`O(m)`) -/

def intFlowEntry (D_int U D_y : ℕ) (e : ParsedEdge) (yf : FixedGrid.Parts) : FixedGrid.Parts :=
  let yn := FixedGrid.normalize yf
  let sn := FixedGrid.normalize e.2.1.2.2
  FixedGrid.normalize ((D_int - 1) * U * yn.1 + D_y * sn.1, (D_int - 1) * U * yn.2 + D_y * sn.2)

private theorem sizeOK_intFlowEntry {M D_int U D_y : ℕ} {e : ParsedEdge} {yf : FixedGrid.Parts}
    (hD : D_int < M) (hU : U < M) (hDy : D_y < M) (he : SizeOK M e) (hy : SizeOK M yf) :
    SizeOK (quarticEnvelope.eval M 0) (intFlowEntry D_int U D_y e yf) := by
  unfold intFlowEntry
  apply sizeOK_normalize
  have hyn := sizeOK_normalize hy
  obtain ⟨_, he2⟩ := SizeOK.pair_iff.mp he
  obtain ⟨he21, _⟩ := SizeOK.pair_iff.mp he2
  obtain ⟨_, he212⟩ := SizeOK.pair_iff.mp he21
  obtain ⟨_, heStart⟩ := SizeOK.pair_iff.mp he212
  have hsn := sizeOK_normalize heStart
  obtain ⟨hyn1s, hyn2s⟩ := SizeOK.pair_iff.mp hyn
  obtain ⟨hsn1s, hsn2s⟩ := SizeOK.pair_iff.mp hsn
  have hyn1 : (FixedGrid.normalize yf).1 < M := SizeOK.nat_iff.mp hyn1s
  have hyn2 : (FixedGrid.normalize yf).2 < M := SizeOK.nat_iff.mp hyn2s
  have hsn1 : (FixedGrid.normalize e.2.1.2.2).1 < M := SizeOK.nat_iff.mp hsn1s
  have hsn2 : (FixedGrid.normalize e.2.1.2.2).2 < M := SizeOK.nat_iff.mp hsn2s
  simp only [SizeOK.pair_iff, SizeOK.nat_iff]
  have h1 : (D_int - 1) * U * (FixedGrid.normalize yf).1 < M * M * M := by
    have : D_int - 1 < M := by omega
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt this hU) hyn1
  have h2 : D_y * (FixedGrid.normalize e.2.1.2.2).1 < M * M :=
    Nat.mul_lt_mul_of_lt_of_lt hDy hsn1
  have h3 : (D_int - 1) * U * (FixedGrid.normalize yf).2 < M * M * M := by
    have : D_int - 1 < M := by omega
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt this hU) hyn2
  have h4 : D_y * (FixedGrid.normalize e.2.1.2.2).2 < M * M :=
    Nat.mul_lt_mul_of_lt_of_lt hDy hsn2
  have hm1 : 1 ≤ M := by omega
  have hle : M * M ≤ M * M * M := Nat.le_mul_of_pos_right _ (by omega)
  have hle4 : M * M * M ≤ M * M * M * M := Nat.le_mul_of_pos_right _ (by omega)
  have h4eq : 4 * M * M * M * M = 4 * (M * M * M * M) := by ring
  change _ < 4 * M * M * M * M + 4 * 0 * M * M * M + 4 * M + 1 ∧
         _ < 4 * M * M * M * M + 4 * 0 * M * M * M + 4 * M + 1
  rw [h4eq]
  omega

private abbrev IntFrame := (ℕ × ℕ × ℕ) × ParsedHigh × List FixedGrid.Parts
private abbrev IntState := Physical.Scan.State IntFrame (List FixedGrid.Parts)

private def intTick : IntState → IntState :=
  Physical.Scan.forwardTick (fun p => p.2.1.2.2.2.1.length)
    (fun p acc i =>
      acc.set i (intFlowEntry p.1.1 p.1.2.1 p.1.2.2
        (p.2.1.2.2.2.1.getD i default) (p.2.2.getD i (0, 0))))

set_option maxHeartbeats 600000 in
private noncomputable def intTickRegion : VerifiedRegion intTick :=
  ((verified_action(fun s : IntState =>
      let idx := s.1.2.1.2.2.2.1.length - s.2.2
      (intFlowEntry s.1.1.1 s.1.1.2.1 s.1.1.2.2
        (s.1.2.1.2.2.2.1.getD idx default) (s.1.2.2.getD idx (0, 0)), s))).thenDo
    (verified_action(fun z : FixedGrid.Parts × IntState =>
      (z.2.1, z.2.2.1.set (z.2.1.2.1.2.2.2.1.length - z.2.2.2) z.1, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def intAllocWork (p : IntFrame) : ℕ := p.2.1.2.2.2.1.length + 2
private instance : Growth intAllocWork := by unfold intAllocWork; infer_instance

private theorem intAlloc_cost (p : IntFrame) :
    (((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : IntFrame => q.2.1.2.2.2.1.length)).map
      (fun z => (z.1, z.2, z.1.2.1.2.2.2.1.length))).congr (fun _ => rfl)).cost p ≤
      intAllocWork p := by
  change p.2.1.2.2.2.1.length + 1 + 1 ≤ p.2.1.2.2.2.1.length + 2; omega

private noncomputable def intAllocRegion :
    VerifiedRegion (fun p : IntFrame =>
      (p, List.replicate p.2.1.2.2.2.1.length (default : FixedGrid.Parts), p.2.1.2.2.2.1.length)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : IntFrame => q.2.1.2.2.2.1.length)).map
      (fun z => (z.1, z.2, z.1.2.1.2.2.2.1.length))).congr (fun _ => rfl),
    intAllocWork, intAlloc_cost)

private noncomputable def intLoopRegion :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag intTick) :=
  quarticScanRegion intTick intTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := IntFrame) (A := List FixedGrid.Parts)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M _ _ acc => SizeOK (quarticEnvelope.eval M 0) acc)
    (fun M s _ hA => SizeOK.widen (SizeOK.pair_iff.mp hA).1 (quarticEnvelope.covers M 0))
    (fun M _ s hP hinv _ => by
      obtain ⟨hSc, hRest⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hD, hSc2⟩ := SizeOK.pair_iff.mp hSc
      obtain ⟨hU, hDy⟩ := SizeOK.pair_iff.mp hSc2
      obtain ⟨hH, hYf⟩ := SizeOK.pair_iff.mp hRest
      obtain ⟨_, hH2⟩ := SizeOK.pair_iff.mp hH
      obtain ⟨_, hH3⟩ := SizeOK.pair_iff.mp hH2
      obtain ⟨_, hH4⟩ := SizeOK.pair_iff.mp hH3
      obtain ⟨hEdges, _⟩ := SizeOK.pair_iff.mp hH4
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (SizeOK.nat_iff.mp hD)
      apply SizeOK.rowSet hinv
      exact sizeOK_intFlowEntry (SizeOK.nat_iff.mp hD) (SizeOK.nat_iff.mp hU) (SizeOK.nat_iff.mp hDy)
        (SizeOK.rowGet hEdges (sizeOK_default_edge hMpos))
        (SizeOK.rowGet hYf (sizeOK_default_parts hMpos)))
    (fun M k _ _ hinv => SizeOK.widen hinv (by
      change 4 * M * M * M * M + 4 * 0 * M * M * M + 4 * M + 1 ≤
        4 * M * M * M * M + 4 * k * M * M * M + 4 * M + 1
      omega))

def interiorizeFlows (p : IntFrame) : ParsedHigh × List FixedGrid.Parts :=
  (p.2.1, (List.range p.2.1.edges.length).map (fun i =>
    intFlowEntry p.1.1 p.1.2.1 p.1.2.2
      (p.2.1.edges.getD i default) (p.2.2.getD i (0, 0))))

noncomputable def interiorizeFlowsRegion : VerifiedRegion interiorizeFlows :=
  ((intAllocRegion.thenDo intLoopRegion).thenDo
    (verified_action(fun s : IntState => (s.1.2.1, s.2.1)))).congr (fun p => by
      dsimp only [interiorizeFlows, ParsedHigh.edges, Countdown.output, Physical.Scan.remaining, intTick]
      rw [Physical.Scan.forward_run _ _ _ _ _ le_rfl]
      simp only [Nat.sub_self, ← List.range_eq_range', foldl_range_set_eq])

theorem interiorizeFlowsRegion_cost_le (p : IntFrame) :
    interiorizeFlowsRegion.plan.cost p ≤ 5 * p.2.1.edges.length + 10 := by
  simp only [interiorizeFlowsRegion, intAllocRegion, intLoopRegion, quarticScanRegion,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost, intAllocWork]
  change (p.2.1.edges.length + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag intTick
        intTickRegion.plan.cost
        (p, List.replicate p.2.1.edges.length (default : FixedGrid.Parts), p.2.1.edges.length) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining
  dsimp only
  have htick : ∀ s : IntState, intTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [intTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have hch := scan_charge_le (f := intTick) (p := intTickRegion.plan.cost) (B := 2)
    p.2.1.edges.length
    (p, List.replicate p.2.1.edges.length (default : FixedGrid.Parts), p.2.1.edges.length)
    (fun j _ => htick _)
  omega

/-! ## 5. Pass 2: Accumulate exact group loads (`O(m + J)`) -/

private abbrev LoadAccumFrame := (ℕ × ℕ) × ParsedHigh × List FixedGrid.Parts
private abbrev LoadAccumState := Physical.Scan.State LoadAccumFrame (List FixedGrid.Parts)

private def loadAccumStep (D_low : ℕ) (edges : List ParsedEdge) (yfs : List FixedGrid.Parts)
    (acc : List FixedGrid.Parts) (i : ℕ) : List FixedGrid.Parts :=
  let edge := edges.getD i default
  let yf := yfs.getD i (0, 0)
  let g := edge.2.2.1
  let coeff := edge.2.2.2
  let lo := edge.2.1.1
  let cur := acc.getD g (0, 0)
  acc.set g (cur.1 + coeff * (yf.1 + D_low * lo.2), cur.2 + coeff * (yf.2 + D_low * lo.1))

private def loadAccumTick : LoadAccumState → LoadAccumState :=
  Physical.Scan.forwardTick (fun p => p.2.1.edges.length)
    (fun p acc i => loadAccumStep p.1.1 p.2.1.edges p.2.2 acc i)

set_option maxHeartbeats 600000 in
private noncomputable def loadAccumTickRegion : VerifiedRegion loadAccumTick :=
  ((verified_action(fun s : LoadAccumState =>
      let idx := s.1.2.1.edges.length - s.2.2
      let edge := s.1.2.1.edges.getD idx default
      let yf := s.1.2.2.getD idx (0, 0)
      let g := edge.2.2.1
      let coeff := edge.2.2.2
      let lo := edge.2.1.1
      let cur := s.2.1.getD g (0, 0)
      ((g, (cur.1 + coeff * (yf.1 + s.1.1.1 * lo.2),
            cur.2 + coeff * (yf.2 + s.1.1.1 * lo.1))), s))).thenDo
    (verified_action(fun z : (ℕ × FixedGrid.Parts) × LoadAccumState =>
      (z.2.1, z.2.2.1.set z.1.1 z.1.2, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def loadAccumAllocWork (p : LoadAccumFrame) : ℕ := p.1.2 + 2
private instance : Growth loadAccumAllocWork := by unfold loadAccumAllocWork; infer_instance

private theorem loadAccumAlloc_cost (p : LoadAccumFrame) :
    (((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : LoadAccumFrame => q.1.2)).map
      (fun z => (z.1, z.2, z.1.2.1.edges.length))).congr (fun _ => rfl)).cost p ≤
      loadAccumAllocWork p := by
  change p.1.2 + 1 + 1 ≤ p.1.2 + 2; omega

private noncomputable def loadAccumAllocRegion :
    VerifiedRegion (fun p : LoadAccumFrame =>
      (p, List.replicate p.1.2 (default : FixedGrid.Parts), p.2.1.edges.length)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : LoadAccumFrame => q.1.2)).map
      (fun z => (z.1, z.2, z.1.2.1.edges.length))).congr (fun _ => rfl),
    loadAccumAllocWork, loadAccumAlloc_cost)

private theorem sizeOK_parts_list_iff {B : ℕ} {xs : List FixedGrid.Parts} :
    SizeOK B xs ↔ xs.length < B ∧ 2 * xs.length < B ∧ ∀ p ∈ xs, p.1 < B ∧ p.2 < B := by
  have hl : (xs.flatMap words).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, ih,
        show (words p).length = 2 from rfl, List.length_cons]
      omega
  have hw : ∀ p : FixedGrid.Parts,
      (∀ w ∈ words p, w < B) ↔ p.1 < B ∧ p.2 < B := by
    intro p; change (∀ w ∈ [p.1, p.2], w < B) ↔ _; simp
  have hrows : SizeOK B xs ↔ SizeOK B (MachineKit.Control.rows xs) :=
    ⟨fun h => ⟨h.fits, h.bounded⟩, fun h => ⟨h.fits, h.bounded⟩⟩
  rw [hrows]
  unfold MachineKit.Control.rows
  rw [SizeOK.pair_iff, SizeOK.nat_iff, SizeOK.list_iff, hl]
  simp only [List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · rintro ⟨hlen, h2len, hmem⟩
    exact ⟨hlen, h2len, fun p hp => (hw p).mp (fun w hw' => hmem w p hp hw')⟩
  · rintro ⟨hlen, h2len, hmem⟩
    exact ⟨hlen, h2len, fun w p hp hw' => (hw p).mpr (hmem p hp) w hw'⟩

private noncomputable def loadAccumLoopRegion :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag loadAccumTick) :=
  quarticScanRegion loadAccumTick loadAccumTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := LoadAccumFrame) (A := List FixedGrid.Parts)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M k _ acc => acc.length < M ∧ 2 * acc.length < M ∧
      ∀ q ∈ acc, q.1 < M + 2 * k * M * M * M ∧ q.2 < M + 2 * k * M * M * M)
    (fun M s _ hA => by
      have hacc := (SizeOK.pair_iff.mp hA).1
      obtain ⟨hlen, h2len, hmem⟩ := sizeOK_parts_list_iff.mp hacc
      exact ⟨hlen, h2len, fun q hq => by have := hmem q hq; omega⟩)
    (fun M k s hP hinv _ => by
      obtain ⟨hSc, hRest⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hDlow, _⟩ := SizeOK.pair_iff.mp hSc
      obtain ⟨hH, hYfs⟩ := SizeOK.pair_iff.mp hRest
      obtain ⟨_, hH2⟩ := SizeOK.pair_iff.mp hH
      obtain ⟨_, hH3⟩ := SizeOK.pair_iff.mp hH2
      obtain ⟨_, hH4⟩ := SizeOK.pair_iff.mp hH3
      obtain ⟨hEdges, _⟩ := SizeOK.pair_iff.mp hH4
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (SizeOK.nat_iff.mp hDlow)
      set idx := s.1.2.1.edges.length - s.2.2
      have hEdge : SizeOK M (s.1.2.1.edges.getD idx default) :=
        SizeOK.rowGet hEdges (sizeOK_default_edge hMpos)
      have hYf : SizeOK M (s.1.2.2.getD idx (0, 0)) :=
        SizeOK.rowGet hYfs (sizeOK_default_parts hMpos)
      set edge := s.1.2.1.edges.getD idx default
      set yf := s.1.2.2.getD idx (0, 0)
      have hD : s.1.1.1 < M := SizeOK.nat_iff.mp hDlow
      obtain ⟨_, hE2⟩ := SizeOK.pair_iff.mp hEdge
      obtain ⟨hE21, hE22⟩ := SizeOK.pair_iff.mp hE2
      obtain ⟨hLo, _⟩ := SizeOK.pair_iff.mp hE21
      obtain ⟨hLo1s, hLo2s⟩ := SizeOK.pair_iff.mp hLo
      obtain ⟨_, hCoeffs⟩ := SizeOK.pair_iff.mp hE22
      obtain ⟨hYf1s, hYf2s⟩ := SizeOK.pair_iff.mp hYf
      have hCoeff : edge.2.2.2 < M := SizeOK.nat_iff.mp hCoeffs
      have hLo1 : edge.2.1.1.1 < M := SizeOK.nat_iff.mp hLo1s
      have hLo2 : edge.2.1.1.2 < M := SizeOK.nat_iff.mp hLo2s
      have hYf1 : yf.1 < M := SizeOK.nat_iff.mp hYf1s
      have hYf2 : yf.2 < M := SizeOK.nat_iff.mp hYf2s
      have h2MM : 2 * M * M = 2 * (M * M) := by ring
      have hterm1 : edge.2.2.2 * (yf.1 + s.1.1.1 * edge.2.1.1.2) < 2 * M * M * M := by
        have h1 : s.1.1.1 * edge.2.1.1.2 < M * M := Nat.mul_lt_mul_of_lt_of_lt hD hLo2
        have h2 : yf.1 + s.1.1.1 * edge.2.1.1.2 < 2 * M * M := by
          have : M ≤ M * M := Nat.le_mul_self M; rw [h2MM]; omega
        have h3 := Nat.mul_lt_mul_of_lt_of_lt hCoeff h2
        have h4 : M * (2 * M * M) = 2 * M * M * M := by ring
        omega
      have hterm2 : edge.2.2.2 * (yf.2 + s.1.1.1 * edge.2.1.1.1) < 2 * M * M * M := by
        have h1 : s.1.1.1 * edge.2.1.1.1 < M * M := Nat.mul_lt_mul_of_lt_of_lt hD hLo1
        have h2 : yf.2 + s.1.1.1 * edge.2.1.1.1 < 2 * M * M := by
          have : M ≤ M * M := Nat.le_mul_self M; rw [h2MM]; omega
        have h3 := Nat.mul_lt_mul_of_lt_of_lt hCoeff h2
        have h4 : M * (2 * M * M) = 2 * M * M * M := by ring
        omega
      have hcur : (s.2.1.getD edge.2.2.1 (0, 0)).1 < M + 2 * k * M * M * M ∧
                  (s.2.1.getD edge.2.2.1 (0, 0)).2 < M + 2 * k * M * M * M := by
        by_cases hlt : edge.2.2.1 < s.2.1.length
        · rw [List.getD_eq_getElem _ _ hlt]
          exact hinv.2.2 _ (List.getElem_mem hlt)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
          exact ⟨by omega, by omega⟩
      refine ⟨by simpa [loadAccumTick, Physical.Scan.forwardTick, loadAccumStep] using hinv.1,
              by simpa [loadAccumTick, Physical.Scan.forwardTick, loadAccumStep] using hinv.2.1, ?_⟩
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      dsimp only [loadAccumTick, Physical.Scan.forwardTick, loadAccumStep] at hi ⊢
      rw [List.getElem_set]
      split_ifs with heq
      · have hstep_eq : 2 * (k + 1) * M * M * M = 2 * k * M * M * M + 2 * M * M * M := by ring
        dsimp only [edge, yf, idx] at hcur hterm1 hterm2
        exact ⟨by omega, by omega⟩
      · have hi' : i < s.2.1.length := by simpa using hi
        have hq0 := hinv.2.2 _ (List.getElem_mem hi')
        have hstep_eq : 2 * (k + 1) * M * M * M = 2 * k * M * M * M + 2 * M * M * M := by ring
        omega)
    (fun M k _ _ hinv => by
      apply sizeOK_parts_list_iff.mpr
      refine ⟨lt_of_lt_of_le hinv.1 (quarticEnvelope.covers M k),
              lt_of_lt_of_le hinv.2.1 (quarticEnvelope.covers M k), fun q hq => ?_⟩
      have hq0 := hinv.2.2 q hq
      change q.1 < 4 * M * M * M * M + 4 * k * M * M * M + 4 * M + 1 ∧
             q.2 < 4 * M * M * M * M + 4 * k * M * M * M + 4 * M + 1
      have h4eq : 4 * k * M * M * M = 2 * (2 * k * M * M * M) := by ring
      rw [h4eq]
      omega)

/-- Sub-pass 2b: Normalize each group load pair and attach denominator `D_load`. -/
private abbrev NormLoadFrame := ℕ × List FixedGrid.Parts
private abbrev NormLoadState := Physical.Scan.State NormLoadFrame (List SignedRatio.Ratio)

private def normLoadTick : NormLoadState → NormLoadState :=
  Physical.Scan.forwardTick (fun p => p.2.length)
    (fun p acc i => acc.set i (FixedGrid.normalize (p.2.getD i (0, 0)), p.1))

set_option maxHeartbeats 600000 in
private noncomputable def normLoadTickRegion : VerifiedRegion normLoadTick :=
  ((verified_action(fun s : NormLoadState =>
      let idx := s.1.2.length - s.2.2
      ((FixedGrid.normalize (s.1.2.getD idx (0, 0)), s.1.1), s))).thenDo
    (verified_action(fun z : SignedRatio.Ratio × NormLoadState =>
      (z.2.1, z.2.2.1.set (z.2.1.2.length - z.2.2.2) z.1, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def normLoadAllocWork (p : NormLoadFrame) : ℕ := p.2.length + 2
private instance : Growth normLoadAllocWork := by unfold normLoadAllocWork; infer_instance

private theorem normLoadAlloc_cost (p : NormLoadFrame) :
    (((Algorithm.appendRowsDefault SignedRatio.Ratio (fun q : NormLoadFrame => q.2.length)).map
      (fun z => (z.1, z.2, z.1.2.length))).congr (fun _ => rfl)).cost p ≤
      normLoadAllocWork p := by
  change p.2.length + 1 + 1 ≤ p.2.length + 2; omega

private noncomputable def normLoadAllocRegion :
    VerifiedRegion (fun p : NormLoadFrame =>
      (p, List.replicate p.2.length (default : SignedRatio.Ratio), p.2.length)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault SignedRatio.Ratio (fun q : NormLoadFrame => q.2.length)).map
      (fun z => (z.1, z.2, z.1.2.length))).congr (fun _ => rfl),
    normLoadAllocWork, normLoadAlloc_cost)

private noncomputable def normLoadLoopRegion :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag normLoadTick) :=
  squareScanRegion normLoadTick normLoadTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := NormLoadFrame) (A := List SignedRatio.Ratio)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M s hP hA => by
      obtain ⟨hD, hAcc⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hOut, hRem⟩ := SizeOK.pair_iff.mp hA
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (SizeOK.nat_iff.mp hD)
      have hsq : M ≤ M * M + M := Envelope.square.covers M 0
      refine SizeOK.pair_iff.mpr ⟨?_, SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hRem))⟩
      apply SizeOK.rowSet hOut
      exact SizeOK.pair_iff.mpr ⟨SizeOK.widen (sizeOK_normalize (SizeOK.rowGet hAcc (sizeOK_default_parts hMpos))) hsq,
        SizeOK.widen hD hsq⟩)

def accumLoads (p : (ℕ × ℕ) × ParsedHigh × List FixedGrid.Parts) :
    ParsedHigh × List FixedGrid.Parts × List SignedRatio.Ratio :=
  let D_low := p.1.1
  let D_load := p.1.2
  let h := p.2.1
  let yfs := p.2.2
  let rawLoads := (List.range h.edges.length).foldl
    (loadAccumStep D_low h.edges yfs) (List.replicate h.J (0, 0))
  (h, yfs, (List.range rawLoads.length).map (fun j =>
    (FixedGrid.normalize (rawLoads.getD j (0, 0)), D_load)))

noncomputable def accumLoadsRegion : VerifiedRegion accumLoads :=
  (((((verified_action(fun p : (ℕ × ℕ) × ParsedHigh × List FixedGrid.Parts =>
      (((p.1.1, p.2.1.J), p.2.1, p.2.2), p.1.2))).thenDo
    (loadAccumAllocRegion.first ℕ)).thenDo
    (loadAccumLoopRegion.first ℕ)).thenDo
    (verified_action(fun z : LoadAccumState × ℕ =>
      ((z.2, z.1.2.1), (z.1.1.2.1, z.1.1.2.2))))).thenDo
    ((normLoadAllocRegion.thenDo normLoadLoopRegion).first (ParsedHigh × List FixedGrid.Parts))).thenDo
    (verified_action(fun z : NormLoadState × (ParsedHigh × List FixedGrid.Parts) =>
      (z.2.1, z.2.2, z.1.2.1))) |>.congr (fun p => by
      dsimp only [accumLoads, Countdown.output, Physical.Scan.remaining, loadAccumTick, normLoadTick]
      have h1 := Physical.Scan.forward_run (fun q : LoadAccumFrame => q.2.1.edges.length)
        (fun q acc i => loadAccumStep q.1.1 q.2.1.edges q.2.2 acc i)
        ((p.1.1, p.2.1.J), p.2.1, p.2.2) (List.replicate p.2.1.J (0, 0)) p.2.1.edges.length le_rfl
      dsimp only at h1
      rw [show (default : FixedGrid.Parts) = (0, 0) from rfl, h1]
      simp only [Nat.sub_self, ← List.range_eq_range']
      set rawL := (List.range p.2.1.edges.length).foldl
        (loadAccumStep p.1.1 p.2.1.edges p.2.2) (List.replicate p.2.1.J (0, 0))
      have h2 := Physical.Scan.forward_run (fun q : NormLoadFrame => q.2.length)
        (fun q acc i => acc.set i (FixedGrid.normalize (q.2.getD i (0, 0)), q.1))
        (p.1.2, rawL) (List.replicate rawL.length (default : SignedRatio.Ratio)) rawL.length le_rfl
      dsimp only at h2
      rw [h2]
      simp only [Nat.sub_self, ← List.range_eq_range', foldl_range_set_eq])

theorem accumLoadsRegion_cost_le (p : (ℕ × ℕ) × ParsedHigh × List FixedGrid.Parts) :
    accumLoadsRegion.plan.cost p ≤ 5 * p.2.1.edges.length + 6 * p.2.1.J + 24 := by
  simp only [accumLoadsRegion, loadAccumAllocRegion, loadAccumLoopRegion, quarticScanRegion,
    normLoadAllocRegion, normLoadLoopRegion, squareScanRegion,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost, loadAccumAllocWork, normLoadAllocWork]
  set rawLoads := (Countdown.output Physical.Scan.remaining Physical.Scan.flag loadAccumTick
    (((p.1.1, p.2.1.J), p.2.1, p.2.2), List.replicate p.2.1.J (0, 0), p.2.1.edges.length)).2.1
  have hraw_len : rawLoads.length = p.2.1.J := by
    dsimp only [rawLoads, Countdown.output, Physical.Scan.remaining, loadAccumTick]
    have h1 := Physical.Scan.forward_run (fun q : LoadAccumFrame => q.2.1.edges.length)
      (fun q acc i => loadAccumStep q.1.1 q.2.1.edges q.2.2 acc i)
      ((p.1.1, p.2.1.J), p.2.1, p.2.2) (List.replicate p.2.1.J (0, 0)) p.2.1.edges.length le_rfl
    dsimp only at h1
    rw [h1]
    have hfold : ∀ (l : List ℕ) (acc : List FixedGrid.Parts),
        (l.foldl (loadAccumStep p.1.1 p.2.1.edges p.2.2) acc).length = acc.length := by
      intro l; induction l with
      | nil => intro acc; rfl
      | cons a l ih => intro acc; simp [loadAccumStep, ih]
    rw [hfold]; simp
  change 1 + (p.2.1.J + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag loadAccumTick
        loadAccumTickRegion.plan.cost
        (((p.1.1, p.2.1.J), p.2.1, p.2.2), List.replicate p.2.1.J (0, 0), p.2.1.edges.length) +
      1 + ((rawLoads.length + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag normLoadTick
        normLoadTickRegion.plan.cost
        ((p.1.2, rawLoads), List.replicate rawLoads.length (default : SignedRatio.Ratio), rawLoads.length)) +
      1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining
  dsimp only
  have ht1 : ∀ s : LoadAccumState, loadAccumTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [loadAccumTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have ht2 : ∀ s : NormLoadState, normLoadTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [normLoadTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have hc1 := scan_charge_le (f := loadAccumTick) (p := loadAccumTickRegion.plan.cost) (B := 2)
    p.2.1.edges.length
    (((p.1.1, p.2.1.J), p.2.1, p.2.2), List.replicate p.2.1.J (0, 0), p.2.1.edges.length)
    (fun j _ => ht1 _)
  have hc2 := scan_charge_le (f := normLoadTick) (p := normLoadTickRegion.plan.cost) (B := 2)
    rawLoads.length
    ((p.1.2, rawLoads), List.replicate rawLoads.length (default : SignedRatio.Ratio), rawLoads.length)
    (fun j _ => ht2 _)
  omega

/-! ## 6. Pass 3: Build ascending-order CSR block directory (`O(J + K)`) -/

private theorem sizeOK_ratios_iff {B : ℕ} {xs : List SignedRatio.Ratio} :
    SizeOK B xs ↔ xs.length < B ∧ 3 * xs.length < B ∧
      ∀ p ∈ xs, p.1.1 < B ∧ p.1.2 < B ∧ p.2 < B := by
  have hl : (xs.flatMap words).length = 3 * xs.length := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, ih,
        show (words p).length = 3 from rfl, List.length_cons]
      omega
  have hw : ∀ p : SignedRatio.Ratio,
      (∀ w ∈ words p, w < B) ↔ p.1.1 < B ∧ p.1.2 < B ∧ p.2 < B := by
    intro p; change (∀ w ∈ [p.1.1, p.1.2, p.2], w < B) ↔ _; simp
  have hrows : SizeOK B xs ↔ SizeOK B (MachineKit.Control.rows xs) :=
    ⟨fun h => ⟨h.fits, h.bounded⟩, fun h => ⟨h.fits, h.bounded⟩⟩
  rw [hrows]
  unfold MachineKit.Control.rows
  rw [SizeOK.pair_iff, SizeOK.nat_iff, SizeOK.list_iff, hl]
  simp only [List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · rintro ⟨hlen, h3len, hmem⟩
    exact ⟨hlen, h3len, fun p hp => (hw p).mp (fun w hw' => hmem w p hp hw')⟩
  · rintro ⟨hlen, h3len, hmem⟩
    exact ⟨hlen, h3len, fun w p hp hw' => (hw p).mpr (hmem p hp) w hw'⟩

/-- Sub-pass 3a: Count members per block (`J` steps). -/
private abbrev CntState := Physical.Scan.State ParsedHigh (List ℕ)

private def cntStep (blocks : List ℕ) (counts : List ℕ) (j : ℕ) : List ℕ :=
  let B := blocks.getD j 0
  counts.set B (counts.getD B 0 + 1)

private def cntTick : CntState → CntState :=
  Physical.Scan.forwardTick (fun h => h.J) (fun h acc j => cntStep h.blocks acc j)

private noncomputable def cntTickRegion : VerifiedRegion cntTick :=
  ((verified_action(fun s : CntState =>
      let j := s.1.J - s.2.2
      let B := s.1.blocks.getD j 0
      ((B, s.2.1.getD B 0 + 1), s))).thenDo
    (verified_action(fun z : (ℕ × ℕ) × CntState =>
      (z.2.1, z.2.2.1.set z.1.1 z.1.2, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def cntAllocWork (h : ParsedHigh) : ℕ := h.1.1.2.2.2 + 2
private instance : Growth cntAllocWork := by unfold cntAllocWork; infer_instance

private theorem cntAlloc_cost (h : ParsedHigh) :
    (((Algorithm.appendRowsNat (fun q : ParsedHigh => q.1.1.2.2.2) (fun _ => 0)).map
      (fun z => (z.1, z.2, z.1.J))).congr (fun _ => rfl)).cost h ≤ cntAllocWork h := by
  change h.1.1.2.2.2 + 1 + 1 ≤ h.1.1.2.2.2 + 2; omega

private noncomputable def cntAllocRegion :
    VerifiedRegion (fun h : ParsedHigh => (h, List.replicate h.K 0, h.J)) :=
  verified_bounded(
    ((Algorithm.appendRowsNat (fun q : ParsedHigh => q.1.1.2.2.2) (fun _ => 0)).map
      (fun z => (z.1, z.2, z.1.J))).congr (fun _ => rfl),
    cntAllocWork, cntAlloc_cost)

private noncomputable def cntLoopRegion :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag cntTick) :=
  quarticScanRegion cntTick cntTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := ParsedHigh) (A := List ℕ)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M k _ acc => acc.length < M ∧ ∀ c ∈ acc, c < M + k)
    (fun M s _ hA => by
      obtain ⟨hlen, hmem⟩ := SizeOK.list_iff.mp (SizeOK.pair_iff.mp hA).1
      exact ⟨hlen, fun c hc => by have := hmem c hc; omega⟩)
    (fun M k s hP hinv _ => by
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hinv.1
      set j := s.1.J - s.2.2
      set B := s.1.blocks.getD j 0
      have hcur : s.2.1.getD B 0 < M + k := by
        by_cases hlt : B < s.2.1.length
        · rw [List.getD_eq_getElem _ _ hlt]; exact hinv.2 _ (List.getElem_mem hlt)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; omega
      refine ⟨by simpa [cntTick, Physical.Scan.forwardTick, cntStep] using hinv.1, ?_⟩
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      dsimp only [cntTick, Physical.Scan.forwardTick, cntStep] at hi ⊢
      rw [List.getElem_set]
      split_ifs
      · dsimp only [B, j] at hcur; omega
      · have hi' : i < s.2.1.length := by simpa using hi
        have := hinv.2 _ (List.getElem_mem hi'); omega)
    (fun M k _ _ hinv => by
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hinv.1
      have hkm : k ≤ k * M * M * M := by
        have h1 : 1 ≤ M * M * M := Nat.mul_pos (Nat.mul_pos hMpos hMpos) hMpos
        have h2 : k * 1 ≤ k * (M * M * M) := Nat.mul_le_mul_left k h1
        have h3 : k * (M * M * M) = k * M * M * M := by ring
        omega
      refine SizeOK.list_iff.mpr ⟨lt_of_lt_of_le hinv.1 (quarticEnvelope.covers M k), fun c hc => ?_⟩
      have hc0 := hinv.2 c hc
      change c < 4 * M * M * M * M + 4 * k * M * M * M + 4 * M + 1
      have h4eq : 4 * k * M * M * M = 4 * (k * M * M * M) := by ring
      rw [h4eq]; omega)

/-- Sub-pass 3b: Prefix sums of `counts` into `(dir, cursors, offset)` (`K` steps). -/
private abbrev PrefAcc := List (ℕ × ℕ) × List ℕ × ℕ
private abbrev PrefState := Physical.Scan.State (List ℕ) PrefAcc

private def prefStep (counts : List ℕ) (acc : PrefAcc) (i : ℕ) : PrefAcc :=
  let c := counts.getD i 0
  (acc.1.set i (acc.2.2, c), acc.2.1.set i acc.2.2, acc.2.2 + c)

private def prefTick : PrefState → PrefState :=
  Physical.Scan.forwardTick (fun cs => cs.length) (fun cs acc i => prefStep cs acc i)

private noncomputable def prefTickRegion : VerifiedRegion prefTick :=
  ((verified_action(fun s : PrefState =>
      let i := s.1.length - s.2.2
      let c := s.1.getD i 0
      ((i, c), s))).thenDo
    (verified_action(fun z : (ℕ × ℕ) × PrefState =>
      let off := z.2.2.1.2.2
      (z.2.1,
       (z.2.2.1.1.set z.1.1 (off, z.1.2), z.2.2.1.2.1.set z.1.1 off, off + z.1.2),
       z.2.2.2 - 1)))).congr (fun _ => rfl)

private def prefAllocWork1 (cs : List ℕ) : ℕ := cs.length + 2
private instance : Growth prefAllocWork1 := by unfold prefAllocWork1; infer_instance
private theorem prefAlloc1_cost (cs : List ℕ) :
    (Algorithm.appendRowsDefault (ℕ × ℕ) (fun q : List ℕ => q.length)).cost cs ≤
      prefAllocWork1 cs := by
  change cs.length + 1 ≤ cs.length + 2; omega

private noncomputable def prefAlloc1 :
    VerifiedRegion (fun cs : List ℕ => (cs, List.replicate cs.length (0, 0))) :=
  verified_bounded(
    Algorithm.appendRowsDefault (ℕ × ℕ) (fun q : List ℕ => q.length),
    prefAllocWork1, prefAlloc1_cost)

private def prefAllocWork2 (z : List ℕ × List (ℕ × ℕ)) : ℕ := z.1.length + 2
private instance : Growth prefAllocWork2 := by unfold prefAllocWork2; infer_instance
private theorem prefAlloc2_cost (z : List ℕ × List (ℕ × ℕ)) :
    (((Algorithm.appendRowsNat (fun q : List ℕ × List (ℕ × ℕ) => q.1.length) (fun _ => 0)).map
      (fun w => (w.1.1, (w.1.2, w.2, 0), w.1.1.length))).congr (fun _ => rfl)).cost z ≤
      prefAllocWork2 z := by
  change z.1.length + 1 + 1 ≤ z.1.length + 2; omega

private noncomputable def prefAlloc2 :
    VerifiedRegion (fun z : List ℕ × List (ℕ × ℕ) =>
      (z.1, (z.2, List.replicate z.1.length 0, 0), z.1.length)) :=
  verified_bounded(
    ((Algorithm.appendRowsNat (fun q : List ℕ × List (ℕ × ℕ) => q.1.length) (fun _ => 0)).map
      (fun w => (w.1.1, (w.1.2, w.2, 0), w.1.1.length))).congr (fun _ => rfl),
    prefAllocWork2, prefAlloc2_cost)

private noncomputable def prefLoopRegion :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag prefTick) :=
  quarticScanRegion prefTick prefTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := List ℕ) (A := PrefAcc)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M k _ acc =>
      acc.1.length < M ∧ 2 * acc.1.length < M ∧ acc.2.1.length < M ∧
      acc.2.2 < M + k * M ∧
      (∀ d ∈ acc.1, d.1 < M + k * M ∧ d.2 < M) ∧
      (∀ c ∈ acc.2.1, c < M + k * M))
    (fun M s _ hA => by
      obtain ⟨hAcc, _⟩ := SizeOK.pair_iff.mp hA
      obtain ⟨hDir, hR⟩ := SizeOK.pair_iff.mp hAcc
      obtain ⟨hCur, hOff⟩ := SizeOK.pair_iff.mp hR
      obtain ⟨hd1, hd2, hdm⟩ := sizeOK_parts_list_iff.mp hDir
      obtain ⟨hc1, hcm⟩ := SizeOK.list_iff.mp hCur
      have hoff : s.2.1.2.2 < M := SizeOK.nat_iff.mp hOff
      exact ⟨hd1, hd2, hc1, by omega,
        fun d hd => by have := hdm d hd; omega,
        fun c hc => by have := hcm c hc; omega⟩)
    (fun M k s hP hinv _ => by
      obtain ⟨_, hcs⟩ := SizeOK.list_iff.mp hP
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hinv.1
      set i := s.1.length - s.2.2
      set c := s.1.getD i 0
      have hc_lt : c < M := by
        by_cases hlt : i < s.1.length
        · rw [show c = s.1[i] from List.getD_eq_getElem _ _ hlt]; exact hcs _ (List.getElem_mem hlt)
        · rw [show c = 0 from List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact hMpos
      have hk1 : (k + 1) * M = k * M + M := by ring
      refine ⟨by simpa [prefTick, Physical.Scan.forwardTick, prefStep] using hinv.1,
              by simpa [prefTick, Physical.Scan.forwardTick, prefStep] using hinv.2.1,
              by simpa [prefTick, Physical.Scan.forwardTick, prefStep] using hinv.2.2.1,
              ?_, ?_, ?_⟩
      · dsimp only [prefTick, Physical.Scan.forwardTick, prefStep]
        have := hinv.2.2.2.1; dsimp only [c, i] at hc_lt; omega
      · intro d hd
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
        dsimp only [prefTick, Physical.Scan.forwardTick, prefStep] at hidx ⊢
        rw [List.getElem_set]
        split_ifs
        · have := hinv.2.2.2.1; dsimp only [c, i] at hc_lt; exact ⟨by omega, hc_lt⟩
        · have hidx' : idx < s.2.1.1.length := by simpa using hidx
          have := hinv.2.2.2.2.1 _ (List.getElem_mem hidx'); exact ⟨by omega, this.2⟩
      · intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
        dsimp only [prefTick, Physical.Scan.forwardTick, prefStep] at hidx ⊢
        rw [List.getElem_set]
        split_ifs
        · have := hinv.2.2.2.1; omega
        · have hidx' : idx < s.2.1.2.1.length := by simpa using hidx
          have := hinv.2.2.2.2.2 _ (List.getElem_mem hidx'); omega)
    (fun M k _ _ hinv => by
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hinv.1
      have hkm : k * M ≤ k * M * M * M := by
        have h1 : 1 ≤ M * M := Nat.mul_pos hMpos hMpos
        have h2 : (k * M) * 1 ≤ (k * M) * (M * M) := Nat.mul_le_mul_left (k * M) h1
        have h3 : (k * M) * (M * M) = k * M * M * M := by ring
        omega
      have h4eq : 4 * k * M * M * M = 4 * (k * M * M * M) := by ring
      have hcov : M ≤ quarticEnvelope.eval M k := quarticEnvelope.covers M k
      have hlt_env : ∀ v, v < M + k * M → v < quarticEnvelope.eval M k := fun v hv => by
        change v < 4 * M * M * M * M + 4 * k * M * M * M + 4 * M + 1
        rw [h4eq]; omega
      refine SizeOK.pair_iff.mpr ⟨sizeOK_parts_list_iff.mpr ⟨lt_of_lt_of_le hinv.1 hcov,
        lt_of_lt_of_le hinv.2.1 hcov, fun d hd =>
          ⟨hlt_env _ (hinv.2.2.2.2.1 d hd).1, lt_of_lt_of_le (hinv.2.2.2.2.1 d hd).2 hcov⟩⟩,
        SizeOK.pair_iff.mpr ⟨SizeOK.list_iff.mpr ⟨lt_of_lt_of_le hinv.2.2.1 hcov,
          fun x hx => hlt_env _ (hinv.2.2.2.2.2 x hx)⟩,
          SizeOK.nat_iff.mpr (hlt_env _ hinv.2.2.2.1)⟩⟩)

/-- Sub-pass 3c: Scatter group indices `0 .. J - 1` into `members` in ascending order (`J` steps). -/
private abbrev ScatAcc := List ℕ × List ℕ
private abbrev ScatState := Physical.Scan.State ParsedHigh ScatAcc

private def scatStep (blocks : List ℕ) (acc : ScatAcc) (j : ℕ) : ScatAcc :=
  let B := blocks.getD j 0
  let pos := acc.2.getD B 0
  (acc.1.set pos j, acc.2.set B (pos + 1))

private def scatTick : ScatState → ScatState :=
  Physical.Scan.forwardTick (fun h => h.J) (fun h acc j => scatStep h.blocks acc j)

private noncomputable def scatTickRegion : VerifiedRegion scatTick :=
  ((verified_action(fun s : ScatState =>
      let j := s.1.J - s.2.2
      let B := s.1.blocks.getD j 0
      let pos := s.2.1.2.getD B 0
      ((j, B, pos), s))).thenDo
    (verified_action(fun z : (ℕ × ℕ × ℕ) × ScatState =>
      (z.2.1, (z.2.2.1.1.set z.1.2.2 z.1.1, z.2.2.1.2.set z.1.2.1 (z.1.2.2 + 1)), z.2.2.2 - 1)))).congr
    (fun _ => rfl)

private def scatAllocWork (z : ParsedHigh × List ℕ) : ℕ := z.1.1.1.2.2.1 + 2
private instance : Growth scatAllocWork := by unfold scatAllocWork; infer_instance

private theorem scatAlloc_cost (z : ParsedHigh × List ℕ) :
    (((Algorithm.appendRowsNat (fun q : ParsedHigh × List ℕ => q.1.1.1.2.2.1) (fun _ => 0)).map
      (fun w => (w.1.1, (w.2, w.1.2), w.1.1.J))).congr (fun _ => rfl)).cost z ≤
      scatAllocWork z := by
  change z.1.1.1.2.2.1 + 1 + 1 ≤ z.1.1.1.2.2.1 + 2; omega

private noncomputable def scatAllocRegion :
    VerifiedRegion (fun z : ParsedHigh × List ℕ => (z.1, (List.replicate z.1.J 0, z.2), z.1.J)) :=
  verified_bounded(
    ((Algorithm.appendRowsNat (fun q : ParsedHigh × List ℕ => q.1.1.1.2.2.1) (fun _ => 0)).map
      (fun w => (w.1.1, (w.2, w.1.2), w.1.1.J))).congr (fun _ => rfl),
    scatAllocWork, scatAlloc_cost)

private noncomputable def scatLoopRegion :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag scatTick) :=
  quarticScanRegion scatTick scatTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := ParsedHigh) (A := ScatAcc)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M k _ acc =>
      acc.1.length < M ∧ acc.2.length < M ∧
      (∀ x ∈ acc.1, x < M) ∧ (∀ c ∈ acc.2, c < M + k))
    (fun M s _ hA => by
      obtain ⟨hAcc, _⟩ := SizeOK.pair_iff.mp hA
      obtain ⟨hMem, hCur⟩ := SizeOK.pair_iff.mp hAcc
      obtain ⟨hm1, hmm⟩ := SizeOK.list_iff.mp hMem
      obtain ⟨hc1, hcm⟩ := SizeOK.list_iff.mp hCur
      exact ⟨hm1, hc1, hmm, fun c hc => by have := hcm c hc; omega⟩)
    (fun M k s hP hinv _ => by
      obtain ⟨hHdr, _⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hDims, _⟩ := SizeOK.pair_iff.mp hHdr
      obtain ⟨_, h2⟩ := SizeOK.pair_iff.mp hDims
      obtain ⟨_, h3⟩ := SizeOK.pair_iff.mp h2
      obtain ⟨hJs, _⟩ := SizeOK.pair_iff.mp h3
      have hJlt : s.1.J < M := SizeOK.nat_iff.mp hJs
      set j := s.1.J - s.2.2
      set B := s.1.blocks.getD j 0
      have hpos : s.2.1.2.getD B 0 < M + k := by
        by_cases hlt : B < s.2.1.2.length
        · rw [List.getD_eq_getElem _ _ hlt]; exact hinv.2.2.2 _ (List.getElem_mem hlt)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; omega
      refine ⟨by simpa [scatTick, Physical.Scan.forwardTick, scatStep] using hinv.1,
              by simpa [scatTick, Physical.Scan.forwardTick, scatStep] using hinv.2.1, ?_, ?_⟩
      · intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
        dsimp only [scatTick, Physical.Scan.forwardTick, scatStep] at hidx ⊢
        rw [List.getElem_set]
        split_ifs
        · omega
        · have hidx' : idx < s.2.1.1.length := by simpa using hidx
          exact hinv.2.2.1 _ (List.getElem_mem hidx')
      · intro c hc
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
        dsimp only [scatTick, Physical.Scan.forwardTick, scatStep] at hidx ⊢
        rw [List.getElem_set]
        split_ifs
        · dsimp only [B, j] at hpos; omega
        · have hidx' : idx < s.2.1.2.length := by simpa using hidx
          have := hinv.2.2.2 _ (List.getElem_mem hidx'); omega)
    (fun M k _ _ hinv => by
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hinv.1
      have hcov : M ≤ quarticEnvelope.eval M k := quarticEnvelope.covers M k
      have hkm : k ≤ k * M * M * M := by
        have h1 : 1 ≤ M * M * M := Nat.mul_pos (Nat.mul_pos hMpos hMpos) hMpos
        have h2 : k * 1 ≤ k * (M * M * M) := Nat.mul_le_mul_left k h1
        have h3 : k * (M * M * M) = k * M * M * M := by ring
        omega
      have h4eq : 4 * k * M * M * M = 4 * (k * M * M * M) := by ring
      refine SizeOK.pair_iff.mpr ⟨SizeOK.list_iff.mpr ⟨lt_of_lt_of_le hinv.1 hcov,
        fun x hx => lt_of_lt_of_le (hinv.2.2.1 x hx) hcov⟩,
        SizeOK.list_iff.mpr ⟨lt_of_lt_of_le hinv.2.1 hcov, fun c hc => ?_⟩⟩
      have hc0 := hinv.2.2.2 c hc
      change c < 4 * M * M * M * M + 4 * k * M * M * M + 4 * M + 1
      rw [h4eq]; omega)

def buildBlockCSR (h : ParsedHigh) : ParsedHigh × List (ℕ × ℕ) × List ℕ :=
  let counts := (List.range h.J).foldl (cntStep h.blocks) (List.replicate h.K 0)
  let pref := (List.range counts.length).foldl (prefStep counts)
    (List.replicate counts.length (0, 0), List.replicate counts.length 0, 0)
  let scat := (List.range h.J).foldl (scatStep h.blocks) (List.replicate h.J 0, pref.2.1)
  (h, pref.1, scat.1)

noncomputable def buildBlockCSRRegion : VerifiedRegion buildBlockCSR :=
  (((((cntAllocRegion.thenDo cntLoopRegion).thenDo
    (verified_action(fun s : CntState => (s.2.1, s.1)))).thenDo
    (((prefAlloc1.thenDo prefAlloc2).thenDo prefLoopRegion).first ParsedHigh)).thenDo
    (verified_action(fun z : PrefState × ParsedHigh => ((z.2, z.1.2.1.2.1), z.1.2.1.1)))).thenDo
    ((scatAllocRegion.thenDo scatLoopRegion).first (List (ℕ × ℕ)))).thenDo
    (verified_action(fun z : ScatState × List (ℕ × ℕ) => (z.1.1, z.2, z.1.2.1.1))) |>.congr (fun h => by
      dsimp only [buildBlockCSR, Countdown.output, Physical.Scan.remaining, cntTick, prefTick, scatTick]
      have h1 := Physical.Scan.forward_run (fun q : ParsedHigh => q.J)
        (fun q acc j => cntStep q.blocks acc j) h (List.replicate h.K 0) h.J le_rfl
      rw [h1]; simp only [Nat.sub_self, ← List.range_eq_range']
      set cs := (List.range h.J).foldl (cntStep h.blocks) (List.replicate h.K 0)
      have h2 := Physical.Scan.forward_run (fun q : List ℕ => q.length)
        (fun q acc i => prefStep q acc i) cs (List.replicate cs.length (0, 0), List.replicate cs.length 0, 0)
        cs.length le_rfl
      rw [h2]
      simp only [Nat.sub_self, ← List.range_eq_range']
      set pr := (List.range cs.length).foldl (prefStep cs)
        (List.replicate cs.length (0, 0), List.replicate cs.length 0, 0)
      have h3 := Physical.Scan.forward_run (fun q : ParsedHigh => q.J)
        (fun q acc j => scatStep q.blocks acc j) h (List.replicate h.J 0, pr.2.1) h.J le_rfl
      rw [h3]; simp only [Nat.sub_self, ← List.range_eq_range'])

theorem buildBlockCSRRegion_cost_le (h : ParsedHigh) :
    buildBlockCSRRegion.plan.cost h ≤ 10 * h.J + 10 * h.K + 30 := by
  simp only [buildBlockCSRRegion, cntAllocRegion, cntLoopRegion, prefAlloc1, prefAlloc2,
    prefLoopRegion, scatAllocRegion, scatLoopRegion, quarticScanRegion,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost, cntAllocWork, prefAllocWork1,
    prefAllocWork2, scatAllocWork]
  set st1 := Countdown.output Physical.Scan.remaining Physical.Scan.flag cntTick
    (h, List.replicate h.K 0, h.J)
  have hcs_len : st1.2.1.length = h.K := by
    dsimp only [st1, Countdown.output, Physical.Scan.remaining, cntTick]
    have h1 := Physical.Scan.forward_run (fun q : ParsedHigh => q.J)
      (fun q acc j => cntStep q.blocks acc j) h (List.replicate h.K 0) h.J le_rfl
    rw [h1]
    have hfold : ∀ (l : List ℕ) (acc : List ℕ), (l.foldl (cntStep h.blocks) acc).length = acc.length := by
      intro l; induction l with
      | nil => intro acc; rfl
      | cons a l ih => intro acc; simp [cntStep, ih]
    rw [hfold]; simp
  set st2 := Countdown.output Physical.Scan.remaining Physical.Scan.flag prefTick
    (st1.2.1, (List.replicate st1.2.1.length (0, 0), List.replicate st1.2.1.length 0, 0), st1.2.1.length)
  have ht1 : ∀ s : CntState, cntTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [cntTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have ht2 : ∀ s : PrefState, prefTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [prefTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have ht3 : ∀ s : ScatState, scatTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [scatTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have hc1 := scan_charge_le (f := cntTick) (p := cntTickRegion.plan.cost) (B := 2) h.J
    (h, List.replicate h.K 0, h.J) (fun _ _ => ht1 _)
  have hc2 := scan_charge_le (f := prefTick) (p := prefTickRegion.plan.cost) (B := 2) st1.2.1.length
    (st1.2.1, (List.replicate st1.2.1.length (0, 0), List.replicate st1.2.1.length 0, 0), st1.2.1.length)
    (fun _ _ => ht2 _)
  have hc3 := scan_charge_le (f := scatTick) (p := scatTickRegion.plan.cost) (B := 2) st1.1.J
    (st1.1, (List.replicate st1.1.J 0, st2.2.1.2.1), st1.1.J) (fun _ _ => ht3 _)
  have hst1_1 : st1.1 = h := by
    dsimp only [st1, Countdown.output, Physical.Scan.remaining, cntTick]
    have h1 := Physical.Scan.forward_run (fun q : ParsedHigh => q.J)
      (fun q acc j => cntStep q.blocks acc j) h (List.replicate h.K 0) h.J le_rfl
    rw [h1]
  have hKeq : h.1.1.2.2.2 = h.K := rfl
  have hJeq : st1.1.1.1.2.2.1 = h.J := by rw [hst1_1]; rfl
  have hJeq2 : st1.1.J = h.J := by rw [hst1_1]
  change ((h.1.1.2.2.2 + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag cntTick cntTickRegion.plan.cost
        (h, List.replicate h.K 0, h.J) + 1) +
      (((st1.2.1.length + 2) + (st1.2.1.length + 2)) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag prefTick prefTickRegion.plan.cost
        (st1.2.1, (List.replicate st1.2.1.length (0, 0), List.replicate st1.2.1.length 0, 0), st1.2.1.length)) +
      1 + ((st1.1.1.1.2.2.1 + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag scatTick scatTickRegion.plan.cost
        (st1.1, (List.replicate st1.1.J 0, st2.2.1.2.1), st1.1.J)) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining
  dsimp only
  omega

/-! ## 7. Pass 4: Gather local loads & evaluate + sum all `K` blocks (`O(J + K * (T_q + b_eval))`) -/

private abbrev GatherFrame := (ℕ × ℕ) × List ℕ × List SignedRatio.Ratio
private abbrev GatherState := Physical.Scan.State GatherFrame (List SignedRatio.Ratio)

private def gatherTick : GatherState → GatherState :=
  Physical.Scan.forwardTick (fun p => p.1.2)
    (fun p acc idx => acc.set idx (p.2.2.getD (p.2.1.getD (p.1.1 + idx) 0) default))

private noncomputable def gatherTickRegion : VerifiedRegion gatherTick :=
  ((verified_action(fun s : GatherState =>
      let idx := s.1.1.2 - s.2.2
      let g := s.1.2.1.getD (s.1.1.1 + idx) 0
      (s.1.2.2.getD g default, s))).thenDo
    (verified_action(fun z : SignedRatio.Ratio × GatherState =>
      (z.2.1, z.2.2.1.set (z.2.1.1.2 - z.2.2.2) z.1, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def gatherAllocWork (p : GatherFrame) : ℕ := p.1.2 + 2
private instance : Growth gatherAllocWork := by unfold gatherAllocWork; infer_instance

private theorem gatherAlloc_cost (p : GatherFrame) :
    (((Algorithm.appendRowsDefault SignedRatio.Ratio (fun q : GatherFrame => q.1.2)).map
      (fun z => (z.1, z.2, z.1.1.2))).congr (fun _ => rfl)).cost p ≤ gatherAllocWork p := by
  change p.1.2 + 1 + 1 ≤ p.1.2 + 2; omega

private noncomputable def gatherAllocRegion :
    VerifiedRegion (fun p : GatherFrame =>
      (p, List.replicate p.1.2 (default : SignedRatio.Ratio), p.1.2)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault SignedRatio.Ratio (fun q : GatherFrame => q.1.2)).map
      (fun z => (z.1, z.2, z.1.1.2))).congr (fun _ => rfl),
    gatherAllocWork, gatherAlloc_cost)

private noncomputable def gatherLoopRegion :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag gatherTick) :=
  squareScanRegion gatherTick gatherTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := GatherFrame) (A := List SignedRatio.Ratio)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M s hP hA => by
      obtain ⟨hOC, hML⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hOff, _⟩ := SizeOK.pair_iff.mp hOC
      obtain ⟨_, hLoads⟩ := SizeOK.pair_iff.mp hML
      obtain ⟨hOut, hRem⟩ := SizeOK.pair_iff.mp hA
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (SizeOK.nat_iff.mp hOff)
      have hsq : M ≤ M * M + M := Envelope.square.covers M 0
      refine SizeOK.pair_iff.mpr ⟨?_, SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hRem))⟩
      apply SizeOK.rowSet hOut
      exact SizeOK.widen (SizeOK.rowGet hLoads (sizeOK_default_ratio hMpos)) hsq)

def gatherLocal (p : GatherFrame) : (List ℕ × List SignedRatio.Ratio) × List SignedRatio.Ratio :=
  (p.2, (List.range p.1.2).map (fun idx => p.2.2.getD (p.2.1.getD (p.1.1 + idx) 0) default))

noncomputable def gatherLocalRegion : VerifiedRegion gatherLocal :=
  ((gatherAllocRegion.thenDo gatherLoopRegion).thenDo
    (verified_action(fun s : GatherState => (s.1.2, s.2.1)))).congr (fun p => by
      dsimp only [gatherLocal, Countdown.output, Physical.Scan.remaining, gatherTick]
      have h1 := Physical.Scan.forward_run (fun q : GatherFrame => q.1.2)
        (fun q acc idx => acc.set idx (q.2.2.getD (q.2.1.getD (q.1.1 + idx) 0) default))
        p (List.replicate p.1.2 (default : SignedRatio.Ratio)) p.1.2 le_rfl
      rw [h1]
      simp only [Nat.sub_self, ← List.range_eq_range', foldl_range_set_eq])

theorem gatherLocalRegion_cost_le (p : GatherFrame) :
    gatherLocalRegion.plan.cost p ≤ 5 * p.1.2 + 10 := by
  simp only [gatherLocalRegion, gatherAllocRegion, gatherLoopRegion, squareScanRegion,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost, gatherAllocWork]
  change (p.1.2 + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag gatherTick
        gatherTickRegion.plan.cost
        (p, List.replicate p.1.2 (default : SignedRatio.Ratio), p.1.2) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining
  dsimp only
  have ht : ∀ s : GatherState, gatherTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [gatherTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have hc := scan_charge_le (f := gatherTick) (p := gatherTickRegion.plan.cost) (B := 2) p.1.2
    (p, List.replicate p.1.2 (default : SignedRatio.Ratio), p.1.2) (fun _ _ => ht _)
  omega

/-- Read-only environment for the `K`-block evaluation loop. -/
abbrev EvalEnv := List (ℕ × ℕ) × List ℕ × List SignedRatio.Ratio × (ℕ × ℕ × ℕ)

/-- State of the `K`-block evaluation loop: `(rem, i, v_sum, store, env)`. -/
abbrev EvalLoopState := ℕ × ℕ × Words × ClipStore × EvalEnv

def evalBlockReq (env : EvalEnv) (i : ℕ) : Eval.Request :=
  let oc := env.1.getD i (0, 0)
  let localLoads := (List.range oc.2).map (fun idx =>
    env.2.2.1.getD (env.2.1.getD (oc.1 + idx) 0) default)
  (i, env.2.2.2.1, env.2.2.2.2.1, env.2.2.2.2.2, localLoads)

def evalBlockStep (E : Evaluator ClipStore) (s : EvalLoopState) : EvalLoopState :=
  let env := s.2.2.2.2
  let i := s.2.1
  let res := E.run (s.2.2.2.1, evalBlockReq env i)
  let v_sum' := addWords (env.2.2.2.2.1, s.2.2.1, res.2.1)
  (s.1 - 1, i + 1, v_sum', res.1, env)

private abbrev EvalBack1 := ℕ × ℕ × Words × ClipStore × List (ℕ × ℕ) × (ℕ × ℕ × ℕ)
private abbrev EvalBack2 := ℕ × ℕ × Words × EvalEnv
private abbrev EvalBack3 := ℕ × ℕ × ClipStore × EvalEnv

noncomputable def evalBlockStepRegion (E : Evaluator ClipStore) :
    VerifiedRegion (evalBlockStep E) :=
  ((((((verified_action(fun s : EvalLoopState =>
      (((s.2.2.2.2.1.getD s.2.1 (0, 0)), s.2.2.2.2.2.1, s.2.2.2.2.2.2.1),
       (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2.2)))).thenDo
    (gatherLocalRegion.first EvalBack1)).thenDo
    (verified_action(fun z : ((List ℕ × List SignedRatio.Ratio) × List SignedRatio.Ratio) × EvalBack1 =>
      let b := z.2
      ((b.2.2.2.1, (b.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2, z.1.2)),
       (b.1, b.2.1, b.2.2.1, (b.2.2.2.2.1, z.1.1.1, z.1.1.2, b.2.2.2.2.2)))))).thenDo
    (E.region.first EvalBack2)).thenDo
    (verified_action(fun z : (ClipStore × Eval.Answer) × EvalBack2 =>
      ((z.2.2.2.2.2.2.2.2.1, z.2.2.2.1, z.1.2.1),
       (z.2.1, z.2.2.1, z.1.1, z.2.2.2.2))))).thenDo
    (FloatWords.additionRegion.first EvalBack3)).thenDo
    (verified_action(fun z : Words × EvalBack3 =>
      (z.2.1 - 1, z.2.2.1 + 1, z.1, z.2.2.2.1, z.2.2.2.2))) |>.congr (fun _ => rfl)

private noncomputable def evalOutputBound (E : Evaluator ClipStore) : OutputBound E.run :=
  letI := E.region.growth
  Classical.choice (E.region.code.outputBound E.region.plan.correct)

private def evalStepCap {E : Evaluator ClipStore} (ob : OutputBound E.run) (m k : ℕ) : ℕ :=
  ob.cap.eval (4 * m + k + 1) 0 + 4 * m + k + 1

private def evalLoopCap {E : Evaluator ClipStore} (ob : OutputBound E.run) : Envelope where
  eval m k := (k + 1) * evalStepCap ob m k + 4 * m + 1
  mono := by
    intro m₁ m₂ k₁ k₂ hm hk
    have hb : ob.cap.eval (4 * m₁ + k₁ + 1) 0 ≤ ob.cap.eval (4 * m₂ + k₂ + 1) 0 :=
      ob.cap.mono (show 4 * m₁ + k₁ + 1 ≤ 4 * m₂ + k₂ + 1 by omega) le_rfl
    have hs : evalStepCap ob m₁ k₁ ≤ evalStepCap ob m₂ k₂ := by
      unfold evalStepCap; omega
    have hmul : (k₁ + 1) * evalStepCap ob m₁ k₁ ≤ (k₂ + 1) * evalStepCap ob m₂ k₂ :=
      Nat.mul_le_mul (by omega) hs
    omega
  covers m _ := by omega
  small := by
    intro α _ f g hf hg
    letI := hf
    letI := hg
    have h4f : Growth (fun x => 4 * f x) := Growth.mul
    have h4fg : Growth (fun x => 4 * f x + g x) := Growth.add
    have harg : Growth (fun x => 4 * f x + g x + 1) := Growth.add
    have hob : Growth (fun x => ob.cap.eval (4 * f x + g x + 1) 0) :=
      ob.cap.small (f := fun x => 4 * f x + g x + 1) (g := fun _ => 0) harg inferInstance
    have hsc1 : Growth (fun x => ob.cap.eval (4 * f x + g x + 1) 0 + 4 * f x) := Growth.add
    have hsc2 : Growth (fun x => ob.cap.eval (4 * f x + g x + 1) 0 + 4 * f x + g x) := Growth.add
    have hsc : Growth (fun x => evalStepCap ob (f x) (g x)) :=
      Growth.add (f := fun x => ob.cap.eval (4 * f x + g x + 1) 0 + 4 * f x + g x) (g := fun _ => 1)
    have hg1 : Growth (fun x => g x + 1) := Growth.add
    have hprod : Growth (fun x => (g x + 1) * evalStepCap ob (f x) (g x)) := Growth.mul
    have hsum1 : Growth (fun x => (g x + 1) * evalStepCap ob (f x) (g x) + 4 * f x) := Growth.add
    exact Growth.add (f := fun x => (g x + 1) * evalStepCap ob (f x) (g x) + 4 * f x) (g := fun _ => 1)

private theorem sizeOK_evalBlockReq {M k i : ℕ} {env : EvalEnv}
    (henv : SizeOK M env) (hi : i ≤ M + k) :
    SizeOK (4 * M + k + 1) (evalBlockReq env i) := by
  obtain ⟨hDir, hE2⟩ := SizeOK.pair_iff.mp henv
  obtain ⟨hMem, hE3⟩ := SizeOK.pair_iff.mp hE2
  obtain ⟨hLoads, hPar⟩ := SizeOK.pair_iff.mp hE3
  obtain ⟨hb, hPar2⟩ := SizeOK.pair_iff.mp hPar
  obtain ⟨hS, hW⟩ := SizeOK.pair_iff.mp hPar2
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (SizeOK.nat_iff.mp hb)
  have hoc : SizeOK M (env.1.getD i (0, 0)) := SizeOK.rowGet hDir (sizeOK_default_parts hMpos)
  obtain ⟨_, hcnts⟩ := SizeOK.pair_iff.mp hoc
  have hcnt : (env.1.getD i (0, 0)).2 < M := SizeOK.nat_iff.mp hcnts
  have hbig : M ≤ 4 * M + k + 1 := by omega
  obtain ⟨_, _, hlmem⟩ := sizeOK_ratios_iff.mp hLoads
  refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
    SizeOK.pair_iff.mpr ⟨SizeOK.widen hb hbig,
      SizeOK.pair_iff.mpr ⟨SizeOK.widen hS hbig,
        SizeOK.pair_iff.mpr ⟨SizeOK.widen hW hbig, ?_⟩⟩⟩⟩
  apply sizeOK_ratios_iff.mpr
  refine ⟨by simp only [List.length_map, List.length_range]; omega,
          by simp only [List.length_map, List.length_range]; omega, fun p hp => ?_⟩
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨idx, _, rfl⟩ := hp
  set g := env.2.1.getD ((env.1.getD i (0, 0)).1 + idx) 0
  by_cases hlt : g < env.2.2.1.length
  · rw [List.getD_eq_getElem _ _ hlt]
    have hp0 := hlmem _ (List.getElem_mem hlt)
    exact ⟨by omega, by omega, by omega⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    change 0 < 4 * M + k + 1 ∧ 0 < 4 * M + k + 1 ∧ 0 < 4 * M + k + 1
    omega

private def evalLoopBound (E : Evaluator ClipStore) (ob : OutputBound E.run)
    (fee : EvalLoopState → ℕ) : IterationBound (Kernel.call (evalBlockStep E) fee) where
  cap := evalLoopCap ob
  inv M k s :=
    s.1 < M ∧ s.2.1 ≤ M + k ∧ SizeOK M s.2.2.2.1 ∧ SizeOK M s.2.2.2.2 ∧
    s.2.2.1.1.1 ≤ M + k * evalStepCap ob M k ∧
    s.2.2.1.1.2 ≤ M + k * evalStepCap ob M k ∧
    s.2.2.1.2 ≤ 2 * M + evalStepCap ob M k
  start := by
    intro M s hs
    rcases s with ⟨rem, i, ⟨⟨v1, v2⟩, vm⟩, st, env⟩
    obtain ⟨hrem, hs2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hi, hs3⟩ := SizeOK.pair_iff.mp hs2
    obtain ⟨hv, hs4⟩ := SizeOK.pair_iff.mp hs3
    obtain ⟨hst, henv⟩ := SizeOK.pair_iff.mp hs4
    obtain ⟨hve, hvm⟩ := SizeOK.pair_iff.mp hv
    obtain ⟨hve1, hve2⟩ := SizeOK.pair_iff.mp hve
    dsimp only
    exact ⟨SizeOK.nat_iff.mp hrem, (SizeOK.nat_iff.mp hi).le, hst, henv,
      by have := SizeOK.nat_iff.mp hve1; omega,
      by have := SizeOK.nat_iff.mp hve2; omega,
      by have := SizeOK.nat_iff.mp hvm; omega⟩
  step := by
    intro M k x y j h hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hrem, hi, hst, henv, hv1, hv2, hvm⟩ := h
    have hreq : SizeOK (4 * M + k + 1) (evalBlockReq x.2.2.2.2 x.2.1) :=
      sizeOK_evalBlockReq henv hi
    have hin : SizeOK (4 * M + k + 1) (x.2.2.2.1, evalBlockReq x.2.2.2.2 x.2.1) :=
      SizeOK.pair_iff.mpr ⟨SizeOK.widen hst (by omega), hreq⟩
    have hout : SizeOK (ob.cap.eval (4 * M + k + 1) 0) (E.run (x.2.2.2.1, evalBlockReq x.2.2.2.2 x.2.1)) :=
      ob.size hin
    obtain ⟨_, hans⟩ := SizeOK.pair_iff.mp hout
    obtain ⟨hansv, _⟩ := SizeOK.pair_iff.mp hans
    obtain ⟨hanse, hansm⟩ := SizeOK.pair_iff.mp hansv
    obtain ⟨hanse1, hanse2⟩ := SizeOK.pair_iff.mp hanse
    have ha1 : (E.run (x.2.2.2.1, evalBlockReq x.2.2.2.2 x.2.1)).2.1.1.1 < ob.cap.eval (4 * M + k + 1) 0 :=
      SizeOK.nat_iff.mp hanse1
    have ha2 : (E.run (x.2.2.2.1, evalBlockReq x.2.2.2.2 x.2.1)).2.1.1.2 < ob.cap.eval (4 * M + k + 1) 0 :=
      SizeOK.nat_iff.mp hanse2
    have ham : (E.run (x.2.2.2.1, evalBlockReq x.2.2.2.2 x.2.1)).2.1.2 < ob.cap.eval (4 * M + k + 1) 0 :=
      SizeOK.nat_iff.mp hansm
    obtain ⟨_, hE2⟩ := SizeOK.pair_iff.mp henv
    obtain ⟨_, hE3⟩ := SizeOK.pair_iff.mp hE2
    obtain ⟨_, hPar⟩ := SizeOK.pair_iff.mp hE3
    obtain ⟨_, hPar2⟩ := SizeOK.pair_iff.mp hPar
    obtain ⟨hSs, _⟩ := SizeOK.pair_iff.mp hPar2
    have hS_lt : x.2.2.2.2.2.2.2.2.1 < M := SizeOK.nat_iff.mp hSs
    have hraw := addWords_raw_bounds x.2.2.2.2.2.2.2.2.1 x.2.2.1
      (E.run (x.2.2.2.1, evalBlockReq x.2.2.2.2 x.2.1)).2.1
    have hmono : evalStepCap ob M k ≤ evalStepCap ob M (k + 1) := by
      unfold evalStepCap
      have := ob.cap.mono (i := 0) (j := 0) (show 4 * M + k + 1 ≤ 4 * M + (k + 1) + 1 by omega) le_rfl
      omega
    have hkm : k * evalStepCap ob M k ≤ k * evalStepCap ob M (k + 1) :=
      Nat.mul_le_mul_left k hmono
    have hsucc : (k + 1) * evalStepCap ob M (k + 1) = k * evalStepCap ob M (k + 1) + evalStepCap ob M (k + 1) := by ring
    have hob_le : ob.cap.eval (4 * M + k + 1) 0 + 1 ≤ evalStepCap ob M (k + 1) := by
      unfold evalStepCap
      have := ob.cap.mono (i := 0) (j := 0) (show 4 * M + k + 1 ≤ 4 * M + (k + 1) + 1 by omega) le_rfl
      omega
    have h1_le : 1 ≤ evalStepCap ob M (k + 1) := by unfold evalStepCap; omega
    refine ⟨(Nat.sub_le _ _).trans_lt hrem, ?_,
      by rw [show (evalBlockStep E x).2.2.2.1 = x.2.2.2.1 from E.keeps _]; exact hst,
      henv, ?_, ?_, ?_⟩
    · change x.2.1 + 1 ≤ M + (k + 1); omega
    · change (addWords _).1.1 ≤ _; omega
    · change (addWords _).1.2 ≤ _; omega
    · change (addWords _).2 ≤ _; omega
  fits := by
    intro M k s _ h
    rcases s with ⟨rem, i, ⟨⟨v1, v2⟩, vm⟩, st, env⟩
    obtain ⟨hrem, hi, hst, henv, hv1, hv2, hvm⟩ := h
    have hcov : M ≤ (evalLoopCap ob).eval M k := (evalLoopCap ob).covers M k
    have hcap_eq : (evalLoopCap ob).eval M k = (k + 1) * evalStepCap ob M k + 4 * M + 1 := rfl
    have hsucc : (k + 1) * evalStepCap ob M k = k * evalStepCap ob M k + evalStepCap ob M k := by ring
    have hsc1 : 1 ≤ evalStepCap ob M k := by unfold evalStepCap; omega
    have hk_le : k < evalStepCap ob M k := by unfold evalStepCap; omega
    dsimp only at hrem hi hv1 hv2 hvm
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hrem hcov),
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
        SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
          ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega)⟩,
          SizeOK.nat_iff.mpr (by omega)⟩,
          SizeOK.pair_iff.mpr ⟨SizeOK.widen hst hcov, SizeOK.widen henv hcov⟩⟩⟩⟩

private def evalRemaining (s : EvalLoopState) : ℕ := s.1
private instance : Growth evalRemaining := by unfold evalRemaining; infer_instance
private def evalNever (_ : EvalLoopState) : ℕ := 0

private noncomputable def evalProbe :
    CheckedProbe (Countdown.more evalRemaining evalNever) := by
  have h : Countdown.more evalRemaining evalNever = fun s : EvalLoopState => 0 < s.1 := by
    funext s; simp [Countdown.more, evalRemaining, evalNever]
  rw [h]
  exact compile_checked_probe(fun s : EvalLoopState => 0 < s.1)

def evalBlocks (E : Evaluator ClipStore) (s : EvalLoopState) : EvalLoopState :=
  (evalBlockStep E)^[s.1] s

private theorem eval_run_never (E : Evaluator ClipStore) (n : ℕ) (s : EvalLoopState) :
    Countdown.run evalNever (evalBlockStep E) n s = (evalBlockStep E)^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp [Countdown.run, evalNever, ih, Function.iterate_succ_apply]

noncomputable def evalBlocksRegion (E : Evaluator ClipStore) :
    VerifiedRegion (evalBlocks E) :=
  (VerifiedRegion.countdown evalRemaining evalNever (evalBlockStep E)
    (evalBlockStepRegion E) evalProbe (fun _ _ => rfl)
    (evalLoopBound E (evalOutputBound E) (evalBlockStepRegion E).plan.cost)).congr
    (fun s => eval_run_never E s.1 s)

/-! ## 8. Full `EvalTotal` composition -/

abbrev EvalTotalIn := ParsedHigh × ClipStore × (ℕ × ℕ × ℕ) × Word.Output
abbrev EvalTotalOut := ParsedHigh × ClipStore × ℕ × Words × Word.Output

def evalTotalFn (E : Evaluator ClipStore) (x : EvalTotalIn) : EvalTotalOut :=
  let h := x.1
  let store := x.2.1
  let params := x.2.2.1
  let y := x.2.2.2
  let D_int := h.interiorDen
  let U := h.U
  let D_y := max 1 y.2.1
  let D_low := D_int * D_y
  let D_out := D_low * U
  let D_load := U * D_out
  let p1 := interiorizeFlows ((D_int, U, D_y), h, y.2.2.1)
  let p2 := accumLoads ((D_low, D_load), p1.1, p1.2)
  let p3 := buildBlockCSR p2.1
  let env : EvalEnv := (p3.2.1, p3.2.2, p2.2.2, params)
  let fin := evalBlocks E (p3.1.K, 0, ((0, 0), 0), store, env)
  let accFlag := isLeHalf fin.2.2.2.2.2.2.2.2.1 fin.2.2.1
  (p3.1, fin.2.2.2.1, accFlag, fin.2.2.1, (1, D_out, p2.2.1, []))

private abbrev ETBack1 := ℕ × ℕ × ℕ × ClipStore × (ℕ × ℕ × ℕ)
private abbrev ETBack2 := ℕ × ClipStore × (ℕ × ℕ × ℕ)
private abbrev ETBack3 := List FixedGrid.Parts × List SignedRatio.Ratio × ℕ × ClipStore × (ℕ × ℕ × ℕ)
private abbrev ETBack4 := ParsedHigh × ℕ × List FixedGrid.Parts

private def emptyPricesWork (_ : EvalLoopState × ETBack4) : ℕ := 1
private instance : Growth emptyPricesWork := by unfold emptyPricesWork; infer_instance
private theorem emptyPrices_cost (z : EvalLoopState × ETBack4) :
    (Algorithm.appendRowsDefault (ℕ × ℕ) (fun _ : EvalLoopState × ETBack4 => 0)).cost z ≤
      emptyPricesWork z := le_rfl

private noncomputable def emptyPricesRegion :
    VerifiedRegion (fun z : EvalLoopState × ETBack4 => (z, ([] : List (ℕ × ℕ)))) :=
  verified_bounded(
    (Algorithm.appendRowsDefault (ℕ × ℕ) (fun _ : EvalLoopState × ETBack4 => 0)).congr (fun _ => rfl),
    emptyPricesWork, emptyPrices_cost)

noncomputable def evalTotalRegion (E : Evaluator ClipStore) :
    VerifiedRegion (evalTotalFn E) :=
  (((((((((verified_action(fun x : EvalTotalIn =>
      let h := x.1
      let D_int := h.interiorDen
      let U := h.U
      let D_y := if x.2.2.2.2.1 = 0 then 1 else x.2.2.2.2.1
      let D_low := D_int * D_y
      let D_out := D_low * U
      let D_load := U * D_out
      (((D_int, U, D_y), h, x.2.2.2.2.2.1),
       (D_low, D_out, D_load, x.2.1, x.2.2.1)))).thenDo
    (interiorizeFlowsRegion.first ETBack1)).thenDo
    (verified_action(fun z : (ParsedHigh × List FixedGrid.Parts) × ETBack1 =>
      (((z.2.1, z.2.2.2.1), z.1.1, z.1.2), (z.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2))))).thenDo
    (accumLoadsRegion.first ETBack2)).thenDo
    (verified_action(fun z : (ParsedHigh × List FixedGrid.Parts × List SignedRatio.Ratio) × ETBack2 =>
      (z.1.1, (z.1.2.1, z.1.2.2, z.2.1, z.2.2.1, z.2.2.2))))).thenDo
    (buildBlockCSRRegion.first ETBack3)).thenDo
    (verified_action(fun z : (ParsedHigh × List (ℕ × ℕ) × List ℕ) × ETBack3 =>
      ((z.1.1.K, 0, ((0, 0), 0), z.2.2.2.2.1, (z.1.2.1, z.1.2.2, z.2.2.1, z.2.2.2.2.2)),
       (z.1.1, z.2.2.2.1, z.2.1))))).thenDo
    ((evalBlocksRegion E).first ETBack4)).thenDo
    emptyPricesRegion).thenDo
    (verified_action(fun w : (EvalLoopState × ETBack4) × List (ℕ × ℕ) =>
      let z := w.1
      let accFlag := isLeHalf z.1.2.2.2.2.2.2.2.2.1 z.1.2.2.1
      (z.2.1, z.1.2.2.2.1, accFlag, z.1.2.2.1, (1, z.2.2.1, z.2.2.2, w.2)))) |>.congr (fun x => by
        dsimp only [evalTotalFn]
        have hDy : (if x.2.2.2.2.1 = 0 then 1 else x.2.2.2.2.1) = max 1 x.2.2.2.2.1 := by
          split_ifs <;> omega
        rw [hDy])

/-! ## 9. Exactness, accuracy, and cost theorems for `evalTotalFn` / `evalTotalRegion` -/

private theorem evalBlockStep_preserves (E : Evaluator ClipStore) (s : EvalLoopState) :
    (evalBlockStep E s).2.2.2.1 = s.2.2.2.1 ∧ (evalBlockStep E s).2.2.2.2 = s.2.2.2.2 :=
  ⟨E.keeps _, rfl⟩

private theorem evalBlocks_preserves (E : Evaluator ClipStore) (n : ℕ) (s : EvalLoopState) :
    ((evalBlockStep E)^[n] s).2.2.2.1 = s.2.2.2.1 ∧
    ((evalBlockStep E)^[n] s).2.2.2.2 = s.2.2.2.2 := by
  induction n generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h1 := evalBlockStep_preserves E s
    have h2 := ih (evalBlockStep E s)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem evalTotal_preserves (E : Evaluator ClipStore) (x : EvalTotalIn) :
    (evalTotalFn E x).1 = x.1 ∧ (evalTotalFn E x).2.1 = x.2.1 := by
  dsimp only [evalTotalFn, interiorizeFlows, accumLoads, buildBlockCSR, evalBlocks]
  exact ⟨rfl, (evalBlocks_preserves E _ _).1⟩

private theorem raw_of_signed (j : ℤ) :
    FixedGrid.raw (j.toNat, (-j).toNat) = (j : ℝ) := by
  unfold FixedGrid.raw
  by_cases h : 0 ≤ j
  · have h1 : (j.toNat : ℤ) = j := Int.toNat_of_nonneg h
    have h2 : (-j).toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [h2]; simp only [Nat.cast_zero, sub_zero]; exact_mod_cast h1
  · have h1 : j.toNat = 0 := Int.toNat_of_nonpos (by omega)
    have h2 : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (by omega)
    rw [h1]; simp only [Nat.cast_zero, zero_sub]
    have h3 : (((-j).toNat : ℤ) : ℝ) = ((-j : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h3; linarith

private theorem ofHighData_interiorDen (d : HighData) :
    (ParsedHigh.ofHighData d).interiorDen = interiorDenom d := by
  unfold ParsedHigh.interiorDen ParsedHigh.subU ParsedHigh.subMult ParsedHigh.scaleMult
    interiorDenom highSubU highScaleMult ParsedHigh.ofHighData
    ParsedHigh.U ParsedHigh.K ParsedHigh.p
  dsimp only
  ring

private theorem ofHighData_edges_getD (d : HighData) (e : Fin d.m) :
    (ParsedHigh.ofHighData d).edges.getD e.val default =
      (((d.tail e).val, (d.head e).val),
       (((d.lower e).toNat, (-d.lower e).toNat),
        ((d.upper e).toNat, (-d.upper e).toNat),
        ((d.start e).toNat, (-d.start e).toNat)),
       ((d.group e).val, d.coeff e)) := by
  unfold ParsedHigh.ofHighData ParsedHigh.edges
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]

private theorem interiorizeFlows_raw (x : HighInput) (y : Word.Output) (hy : 0 < y.2.1)
    (e : Fin x.1.m) :
    let h := ParsedHigh.ofHighData x.1
    let D_int := h.interiorDen
    let D_y := max 1 y.2.1
    let D_out := D_int * D_y * h.U
    let yfs := (interiorizeFlows ((D_int, h.U, D_y), h, y.2.2.1)).2
    FixedGrid.raw (yfs.getD e.val (0, 0)) = (D_out : ℝ) * interiorFlow x.1 y.flow e := by
  intro h D_int D_y D_out yfs
  have hDy : D_y = y.2.1 := Nat.max_eq_right hy
  have hDint : D_int = interiorDenom x.1 := ofHighData_interiorDen x.1
  have hU_eq : h.U = x.1.U := rfl
  have hDint_pos : 0 < interiorDenom x.1 := interiorDenom_pos x
  have hU_pos : 0 < x.1.U := le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le
  have hlen : h.edges.length = x.1.m := by simp [h, ParsedHigh.ofHighData, ParsedHigh.edges]
  have he : e.val < h.edges.length := by rw [hlen]; exact e.isLt
  have hyfs_get : yfs.getD e.val (0, 0) =
      intFlowEntry D_int h.U D_y (h.edges.getD e.val default) (y.2.2.1.getD e.val (0, 0)) := by
    dsimp only [yfs, interiorizeFlows]
    rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_map, List.getElem_range]
  rw [hyfs_get]
  unfold intFlowEntry
  rw [raw_normalize, ofHighData_edges_getD x.1 e, hDint, hDy, hU_eq]
  dsimp only
  have hyn := raw_normalize (y.2.2.1.getD e.val (0, 0))
  have hsn := raw_normalize ((x.1.start e).toNat, (-x.1.start e).toNat)
  rw [raw_of_signed] at hsn
  unfold FixedGrid.raw at hyn hsn ⊢
  have hDout_eq : (D_out : ℝ) = (interiorDenom x.1 : ℝ) * y.2.1 * x.1.U := by
    dsimp only [D_out]; rw [hDint, hDy, hU_eq]; push_cast; rfl
  rw [hDout_eq]
  push_cast
  have hDsub : ((interiorDenom x.1 - 1 : ℕ) : ℝ) = (interiorDenom x.1 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ interiorDenom x.1), Nat.cast_one]
  rw [hDsub]
  have hDintR : (interiorDenom x.1 : ℝ) ≠ 0 := by positivity
  have hDyR : (y.2.1 : ℝ) ≠ 0 := by positivity
  have hUR : (x.1.U : ℝ) ≠ 0 := by positivity
  unfold interiorFlow NetData.startFlow NetData.val Output.flow readNumber
  have hnum : ((interiorDenom x.1 : ℝ) - 1) * x.1.U * (FixedGrid.normalize (y.2.2.1.getD e.val (0, 0))).1 +
      y.2.1 * (FixedGrid.normalize ((x.1.start e).toNat, (-x.1.start e).toNat)).1 -
      (((interiorDenom x.1 : ℝ) - 1) * x.1.U * (FixedGrid.normalize (y.2.2.1.getD e.val (0, 0))).2 +
      y.2.1 * (FixedGrid.normalize ((x.1.start e).toNat, (-x.1.start e).toNat)).2) =
      ((interiorDenom x.1 : ℝ) - 1) * x.1.U * ((y.2.2.1.getD e.val (0, 0)).1 - (y.2.2.1.getD e.val (0, 0)).2) +
      y.2.1 * (x.1.start e : ℝ) := by
    calc _ = ((interiorDenom x.1 : ℝ) - 1) * x.1.U *
              ((FixedGrid.normalize (y.2.2.1.getD e.val (0, 0))).1 -
               (FixedGrid.normalize (y.2.2.1.getD e.val (0, 0))).2) +
             y.2.1 *
              ((FixedGrid.normalize ((x.1.start e).toNat, (-x.1.start e).toNat)).1 -
               (FixedGrid.normalize ((x.1.start e).toNat, (-x.1.start e).toNat)).2) := by ring
      _ = _ := by rw [hyn, hsn]
  rw [hnum]
  field_simp [hDintR, hDyR, hUR]

theorem evalTotal_flow (E : Evaluator ClipStore) (x : HighInput) (store : ClipStore)
    (params : ℕ × ℕ × ℕ) (y : Word.Output) (hy : 0 < y.2.1) :
    let y_tilde := (evalTotalFn E (ParsedHigh.ofHighData x.1, store, params, y)).2.2.2.2
    y_tilde.1 = 1 ∧
    y_tilde.2.1 = interiorDenom x.1 * y.2.1 * x.1.U ∧
    0 < y_tilde.2.1 ∧
    y_tilde.2.2.1.length = x.1.m ∧
    y_tilde.flow = interiorFlow x.1 y.flow := by
  have hDy : max 1 y.2.1 = y.2.1 := Nat.max_eq_right hy
  have hDint_eq : (ParsedHigh.ofHighData x.1).interiorDen = interiorDenom x.1 :=
    ofHighData_interiorDen x.1
  have hDint_pos : 0 < interiorDenom x.1 := interiorDenom_pos x
  have hU_pos : 0 < x.1.U := le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le
  have hDout_pos : 0 < interiorDenom x.1 * y.2.1 * x.1.U :=
    Nat.mul_pos (Nat.mul_pos hDint_pos hy) hU_pos
  have hlen : (ParsedHigh.ofHighData x.1).edges.length = x.1.m := by
    simp [ParsedHigh.ofHighData, ParsedHigh.edges]
  refine ⟨rfl, by dsimp only [evalTotalFn]; rw [hDint_eq, hDy]; rfl,
    by dsimp only [evalTotalFn]; rw [hDint_eq, hDy]; exact hDout_pos,
    by simp [evalTotalFn, interiorizeFlows, accumLoads, hlen], ?_⟩
  funext e
  have hraw := interiorizeFlows_raw x y hy e
  dsimp only [Output.flow, readNumber, evalTotalFn, accumLoads]
  change FixedGrid.raw _ / (((ParsedHigh.ofHighData x.1).interiorDen * max 1 y.2.1 * (ParsedHigh.ofHighData x.1).U : ℕ) : ℝ) = _
  rw [hraw]
  have hDoutR : (((ParsedHigh.ofHighData x.1).interiorDen * max 1 y.2.1 * (ParsedHigh.ofHighData x.1).U : ℕ) : ℝ) ≠ 0 := by
    rw [hDint_eq, hDy]; change ((interiorDenom x.1 * y.2.1 * x.1.U : ℕ) : ℝ) ≠ 0; positivity
  exact mul_div_cancel_left₀ _ hDoutR

/-- Exactness and `SignedRatio.Fits` of Pass 2 (`accumLoads`). -/
private theorem accumLoads_exact (x : HighInput) (y : Word.Output)
    (hy_pos : 0 < y.2.1) (hy_feas : x.1.toNetData.Feasible y.flow)
    (W_eval : ℕ)
    (hW_load : 2 * (x.1.m + 1) * x.1.U ^ 2 * (interiorDenom x.1 * y.2.1 * x.1.U ^ 2) ≤ 2 ^ W_eval) :
    let h := ParsedHigh.ofHighData x.1
    let D_int := h.interiorDen
    let D_y := max 1 y.2.1
    let D_low := D_int * D_y
    let D_out := D_low * h.U
    let D_load := h.U * D_out
    let yfs := (interiorizeFlows ((D_int, h.U, D_y), h, y.2.2.1)).2
    let loads := (accumLoads ((D_low, D_load), h, yfs)).2.2
    loads.length = x.1.J ∧
    (∀ j : Fin x.1.J,
      SignedRatio.model (loads.getD j.val default) = x.1.load (interiorFlow x.1 y.flow) j ∧
      SignedRatio.Fits (loads.getD j.val default) W_eval) := by
  intro h D_int D_y D_low D_out D_load yfs loads
  have hDy : D_y = y.2.1 := Nat.max_eq_right hy_pos
  have hDint : D_int = interiorDenom x.1 := ofHighData_interiorDen x.1
  have hU_eq : h.U = x.1.U := rfl
  have hJ_eq : h.J = x.1.J := rfl
  have hlen_e : h.edges.length = x.1.m := by simp [h, ParsedHigh.ofHighData, ParsedHigh.edges]
  have hDint_pos : 0 < interiorDenom x.1 := interiorDenom_pos x
  have hU_pos : 0 < x.1.U := le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le
  have hDout_pos : 0 < D_out := by
    dsimp only [D_out, D_low]; rw [hDint, hDy, hU_eq]; positivity
  have hDload_pos : 0 < D_load := by
    dsimp only [D_load]; rw [hU_eq]; positivity
  have hyfs_raw : ∀ e : Fin x.1.m,
      FixedGrid.raw (yfs.getD e.val (0, 0)) = (D_out : ℝ) * interiorFlow x.1 y.flow e :=
    fun e => interiorizeFlows_raw x y hy_pos e
  have hstep : ∀ k (hk : k ≤ x.1.m),
      let rawL := (List.range k).foldl (loadAccumStep D_low h.edges yfs) (List.replicate x.1.J (0, 0))
      rawL.length = x.1.J ∧
      ∀ j : Fin x.1.J, FixedGrid.raw (rawL.getD j.val (0, 0)) =
        ∑ e ∈ Finset.univ.filter (fun e : Fin x.1.m => e.val < k ∧ x.1.group e = j),
          (x.1.coeff e : ℝ) * (FixedGrid.raw (yfs.getD e.val (0, 0)) - (D_low : ℝ) * (x.1.lower e : ℝ)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, fun j => ?_⟩
      rw [List.range_zero, List.foldl_nil, List.getD_eq_getElem _ _ (by simp [j.isLt])]
      simp [FixedGrid.raw]
    | succ k ih =>
      obtain ⟨hlen_r, hraw_r⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range k).foldl (loadAccumStep D_low h.edges yfs) (List.replicate x.1.J (0, 0))
      have hklt : k < x.1.m := by omega
      set e0 : Fin x.1.m := ⟨k, hklt⟩
      have hedge0 : h.edges.getD k default =
          (((x.1.tail e0).val, (x.1.head e0).val),
           (((x.1.lower e0).toNat, (-x.1.lower e0).toNat),
            ((x.1.upper e0).toNat, (-x.1.upper e0).toNat),
            ((x.1.start e0).toNat, (-x.1.start e0).toNat)),
           ((x.1.group e0).val, x.1.coeff e0)) := ofHighData_edges_getD x.1 e0
      refine ⟨by simp [loadAccumStep, hlen_r], fun j => ?_⟩
      dsimp only [loadAccumStep]
      rw [hedge0]
      dsimp only
      have hset : (Finset.univ.filter fun e : Fin x.1.m => e.val < k + 1 ∧ x.1.group e = j) =
          (Finset.univ.filter fun e : Fin x.1.m => e.val < k ∧ x.1.group e = j) ∪
          (if x.1.group e0 = j then {e0} else ∅) := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hge
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨hlt, hg⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inl ⟨hlt', hg⟩
            · exact Or.inr (Fin.ext (show e.val = e0.val from heq))
          · rintro (⟨hlt, hg⟩ | rfl)
            · exact ⟨Nat.lt_succ_of_lt hlt, hg⟩
            · exact ⟨Nat.lt_succ_self k, hge⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨hlt, hg⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact ⟨hlt', hg⟩
            · have he0 : e = e0 := Fin.ext heq
              exact absurd (he0 ▸ hg) hge
          · rintro ⟨hlt, hg⟩; exact ⟨Nat.lt_succ_of_lt hlt, hg⟩
      have hdisj : Disjoint (Finset.univ.filter fun e : Fin x.1.m => e.val < k ∧ x.1.group e = j)
          (if x.1.group e0 = j then {e0} else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton_right]; simp [e0]
        · exact Finset.disjoint_empty_right _
      rw [hset, Finset.sum_union hdisj]
      by_cases hge : x.1.group e0 = j
      · rw [if_pos hge, Finset.sum_singleton, hge]
        rw [List.getD_eq_getElem _ _ (by simp [hlen_r, j.isLt]), List.getElem_set_self]
        rw [← hraw_r j]
        have hlo := raw_of_signed (x.1.lower e0)
        unfold FixedGrid.raw at hlo ⊢
        push_cast
        dsimp only [e0] at hlo ⊢
        rw [← hlo]
        ring
      · rw [if_neg hge, Finset.sum_empty, add_zero]
        have hne : (x.1.group e0).val ≠ j.val := fun heq => hge (Fin.ext heq)
        rw [List.getD_eq_getElem _ _ (by simp [hlen_r, j.isLt]), List.getElem_set_ne hne,
          ← List.getD_eq_getElem prev (0, 0) (by omega : j.val < prev.length)]
        exact hraw_r j
  obtain ⟨hraw_len, hraw_eq⟩ := hstep x.1.m le_rfl
  set rawL := (List.range x.1.m).foldl (loadAccumStep D_low h.edges yfs) (List.replicate x.1.J (0, 0))
  have hloads_eq : loads = (List.range rawL.length).map (fun j => (FixedGrid.normalize (rawL.getD j (0, 0)), D_load)) := by
    dsimp only [loads, accumLoads]; rw [hlen_e, hJ_eq]
  refine ⟨by rw [hloads_eq, List.length_map, List.length_range, hraw_len], fun j => ?_⟩
  have hj_lt : j.val < loads.length := by rw [hloads_eq, List.length_map, List.length_range, hraw_len]; exact j.isLt
  have hget_l : loads.getD j.val default = (FixedGrid.normalize (rawL.getD j.val (0, 0)), D_load) := by
    rw [List.getD_eq_getElem _ _ hj_lt]
    simp only [hloads_eq, List.getElem_map, List.getElem_range]
  rw [hget_l]
  have hfilt : (Finset.univ.filter fun e : Fin x.1.m => e.val < x.1.m ∧ x.1.group e = j) =
      Finset.univ.filter (fun e : Fin x.1.m => x.1.group e = j) := by
    ext e; simp
  have hraw_j : FixedGrid.raw (rawL.getD j.val (0, 0)) =
      (D_load : ℝ) * x.1.load (interiorFlow x.1 y.flow) j := by
    rw [hraw_eq j, hfilt]
    unfold CircData.load NetData.val
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hyfs_raw e]
    have hDout_eq : (D_out : ℝ) = (D_low : ℝ) * x.1.U := by dsimp only [D_out]; rw [hU_eq]; push_cast; rfl
    have hDload_eq : (D_load : ℝ) = (x.1.U : ℝ) * D_out := by dsimp only [D_load]; rw [hU_eq]; push_cast; rfl
    have hUR : (x.1.U : ℝ) ≠ 0 := by positivity
    rw [hDload_eq, hDout_eq]
    field_simp [hUR]
  have hmod : SignedRatio.model (FixedGrid.normalize (rawL.getD j.val (0, 0)), D_load) =
      x.1.load (interiorFlow x.1 y.flow) j := by
    unfold SignedRatio.model
    rw [raw_normalize, hraw_j]
    have hDloadR : (D_load : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hDloadR]
  refine ⟨hmod, ?_⟩
  -- Prove `SignedRatio.Fits` using feasibility of `interiorFlow`
  have hfeas_int : x.1.toNetData.Feasible (interiorFlow x.1 y.flow) :=
    (interiorize_good x (r := (x.1.lo : ℝ) / (2 * (x.1.U : ℝ))) le_rfl hy_feas).1
  have hload_nn : 0 ≤ x.1.load (interiorFlow x.1 y.flow) j := by
    unfold CircData.load
    refine Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (sub_nonneg.mpr (hfeas_int.1 e).1)
  have hload_le : x.1.load (interiorFlow x.1 y.flow) j ≤ 2 * (x.1.m : ℝ) * (x.1.U : ℝ) ^ 2 := by
    unfold CircData.load
    have hterm : ∀ e : Fin x.1.m,
        (x.1.coeff e : ℝ) / x.1.U * (interiorFlow x.1 y.flow e - x.1.val (x.1.lower e)) ≤
        2 * (x.1.U : ℝ) ^ 2 := by
      intro e
      have hc : (x.1.coeff e : ℝ) / x.1.U ≤ x.1.U := by
        rw [div_le_iff₀ x.2.shape.net.U_pos]
        have := x.2.shape.coeff_le e
        exact_mod_cast (show x.1.coeff e ≤ x.1.U * x.1.U by simpa [sq] using this)
      have hlo : -(x.1.U : ℝ) ≤ x.1.val (x.1.lower e) := by
        unfold NetData.val
        rw [le_div_iff₀ x.2.shape.net.U_pos]
        have := x.2.shape.net.lower_small e
        have h1 : (-(x.1.U ^ 2 : ℕ) : ℤ) ≤ x.1.lower e := by
          unfold NetData.Small at this; omega
        have h2 : (-((x.1.U : ℝ) ^ 2)) ≤ (x.1.lower e : ℝ) := by exact_mod_cast h1
        nlinarith only [h2]
      have hhi : interiorFlow x.1 y.flow e ≤ x.1.U := by
        have h1 := (hfeas_int.1 e).2
        have h2 : x.1.val (x.1.upper e) ≤ x.1.U := by
          unfold NetData.val
          rw [div_le_iff₀ x.2.shape.net.U_pos]
          have := x.2.shape.net.upper_small e
          have h3 : x.1.upper e ≤ (x.1.U ^ 2 : ℕ) := by
            unfold NetData.Small at this; omega
          have h4 : (x.1.upper e : ℝ) ≤ (x.1.U : ℝ) ^ 2 := by exact_mod_cast h3
          nlinarith only [h4]
        linarith only [h1, h2]
      have hdiff_nn : 0 ≤ interiorFlow x.1 y.flow e - x.1.val (x.1.lower e) :=
        sub_nonneg.mpr (hfeas_int.1 e).1
      have hdiff_le : interiorFlow x.1 y.flow e - x.1.val (x.1.lower e) ≤ 2 * (x.1.U : ℝ) := by
        linarith only [hlo, hhi]
      have hmul := mul_le_mul hc hdiff_le hdiff_nn (by positivity)
      nlinarith only [hmul]
    calc ∑ e ∈ Finset.univ.filter (fun e : Fin x.1.m => x.1.group e = j),
            (x.1.coeff e : ℝ) / x.1.U * (interiorFlow x.1 y.flow e - x.1.val (x.1.lower e))
        ≤ ∑ _e ∈ Finset.univ.filter (fun e : Fin x.1.m => x.1.group e = j), (2 * (x.1.U : ℝ) ^ 2) :=
          Finset.sum_le_sum fun e _ => hterm e
      _ = ((Finset.univ.filter (fun e : Fin x.1.m => x.1.group e = j)).card : ℝ) * (2 * (x.1.U : ℝ) ^ 2) := by
          simp
      _ ≤ (x.1.m : ℝ) * (2 * (x.1.U : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      _ = 2 * (x.1.m : ℝ) * (x.1.U : ℝ) ^ 2 := by ring
  have hDload_eq_nat : D_load = interiorDenom x.1 * y.2.1 * x.1.U ^ 2 := by
    dsimp only [D_load, D_out, D_low]; rw [hDint, hDy, hU_eq]; ring
  constructor
  · have hmag : (FixedGrid.magnitude (FixedGrid.normalize (rawL.getD j.val (0, 0))) : ℝ) ≤ (2 ^ W_eval : ℝ) := by
      rw [magnitude_normalize_eq_abs, hraw_j, abs_of_nonneg (mul_nonneg (by positivity) hload_nn)]
      have h1 : (D_load : ℝ) * x.1.load (interiorFlow x.1 y.flow) j ≤
          (D_load : ℝ) * (2 * (x.1.m : ℝ) * (x.1.U : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hload_le (by positivity)
      have h2 : (2 * (x.1.m + 1) * x.1.U ^ 2 * D_load : ℝ) ≤ (2 ^ W_eval : ℝ) := by
        rw [hDload_eq_nat]; exact_mod_cast hW_load
      have h3 : (D_load : ℝ) * (2 * (x.1.m : ℝ) * (x.1.U : ℝ) ^ 2) ≤
          (2 * (x.1.m + 1) * x.1.U ^ 2 * D_load : ℝ) := by
        have : (0 : ℝ) ≤ (D_load : ℝ) * (x.1.U : ℝ) ^ 2 := by positivity
        nlinarith only [this]
      exact h1.trans (h3.trans h2)
    exact_mod_cast hmag
  · rw [hDload_eq_nat]
    have h1 : 1 ≤ 2 * (x.1.m + 1) * x.1.U ^ 2 := by
      have : 1 ≤ x.1.U ^ 2 := Nat.one_le_pow 2 x.1.U hU_pos
      nlinarith
    exact (Nat.le_mul_of_pos_left _ h1).trans hW_load

/-- Exactness of Pass 3 (`buildBlockCSR`): ascending-order CSR matching `member`. -/
private theorem buildBlockCSR_exact (d : HighData) :
    let csr := buildBlockCSR (ParsedHigh.ofHighData d)
    csr.2.1.length = d.K ∧
    csr.2.2.length = d.J ∧
    (∀ B : Fin d.K, (csr.2.1.getD B.val (0, 0)).2 = (members d.block B).card) ∧
    (∀ B : Fin d.K, ∀ idx : Fin (members d.block B).card,
      csr.2.2.getD ((csr.2.1.getD B.val (0, 0)).1 + idx.val) 0 = (member d.block B idx).val) := by
  set h := ParsedHigh.ofHighData d
  have hJ : h.J = d.J := rfl
  have hK : h.K = d.K := rfl
  have hbl_get : ∀ j : Fin d.J, h.blocks.getD j.val 0 = (d.block j).val := by
    intro j
    unfold h ParsedHigh.ofHighData ParsedHigh.blocks
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
  -- 3a: counts
  have hcnt : ∀ k (hk : k ≤ d.J),
      let cs := (List.range k).foldl (cntStep h.blocks) (List.replicate d.K 0)
      cs.length = d.K ∧
      ∀ B : Fin d.K, cs.getD B.val 0 =
        (Finset.univ.filter fun j : Fin d.J => j.val < k ∧ d.block j = B).card := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, fun B => ?_⟩
      rw [List.range_zero, List.foldl_nil, List.getD_eq_getElem _ _ (by simp [B.isLt])]
      simp
    | succ k ih =>
      obtain ⟨hlen, hcard⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range k).foldl (cntStep h.blocks) (List.replicate d.K 0)
      have hklt : k < d.J := by omega
      set j0 : Fin d.J := ⟨k, hklt⟩
      refine ⟨by simp [cntStep, hlen], fun B => ?_⟩
      dsimp only [cntStep]
      rw [hbl_get j0]
      have hset : (Finset.univ.filter fun j : Fin d.J => j.val < k + 1 ∧ d.block j = B) =
          (Finset.univ.filter fun j : Fin d.J => j.val < k ∧ d.block j = B) ∪
          (if d.block j0 = B then {j0} else ∅) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hbe
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨hlt, hb⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inl ⟨hlt', hb⟩
            · exact Or.inr (Fin.ext (show j.val = j0.val from heq))
          · rintro (⟨hlt, hb⟩ | rfl)
            · exact ⟨Nat.lt_succ_of_lt hlt, hb⟩
            · exact ⟨Nat.lt_succ_self k, hbe⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨hlt, hb⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact ⟨hlt', hb⟩
            · have hj0 : j = j0 := Fin.ext heq
              exact absurd (hj0 ▸ hb) hbe
          · rintro ⟨hlt, hb⟩; exact ⟨Nat.lt_succ_of_lt hlt, hb⟩
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin d.J => j.val < k ∧ d.block j = B)
          (if d.block j0 = B then {j0} else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton_right]; simp [j0]
        · exact Finset.disjoint_empty_right _
      rw [hset, Finset.card_union_of_disjoint hdisj]
      by_cases hbe : d.block j0 = B
      · rw [if_pos hbe, Finset.card_singleton, hbe, ← hcard B]
        rw [List.getD_eq_getElem _ _ (by simp [hlen, B.isLt]), List.getElem_set_self]
      · rw [if_neg hbe, Finset.card_empty, add_zero]
        have hne : (d.block j0).val ≠ B.val := fun heq => hbe (Fin.ext heq)
        rw [List.getD_eq_getElem _ _ (by simp [hlen, B.isLt]), List.getElem_set_ne hne,
          ← List.getD_eq_getElem prev 0 (by omega : B.val < prev.length)]
        exact hcard B
  obtain ⟨hcs_len, hcs_eq⟩ := hcnt d.J le_rfl
  set cs := (List.range d.J).foldl (cntStep h.blocks) (List.replicate d.K 0)
  have hcs_mem : ∀ B : Fin d.K, cs.getD B.val 0 = (members d.block B).card := by
    intro B; rw [hcs_eq B]; congr 1; ext j; simp [members]
  -- 3b: prefix sums
  let off (B : ℕ) : ℕ := ∑ B' ∈ Finset.univ.filter (fun B' : Fin d.K => B'.val < B),
    (members d.block B').card
  have hpref : ∀ k (hk : k ≤ d.K),
      let pr := (List.range k).foldl (prefStep cs) (List.replicate d.K (0, 0), List.replicate d.K 0, 0)
      pr.1.length = d.K ∧ pr.2.1.length = d.K ∧ pr.2.2 = off k ∧
      ∀ B : Fin d.K, B.val < k →
        pr.1.getD B.val (0, 0) = (off B.val, (members d.block B).card) ∧
        pr.2.1.getD B.val 0 = off B.val := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, by simp, ?_, fun B hB => by omega⟩
      simp [off]
    | succ k ih =>
      obtain ⟨hl1, hl2, hoff, hB⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range k).foldl (prefStep cs) (List.replicate d.K (0, 0), List.replicate d.K 0, 0)
      have hklt : k < d.K := by omega
      set B0 : Fin d.K := ⟨k, hklt⟩
      have hoff_succ : off (k + 1) = off k + (members d.block B0).card := by
        unfold off
        have hset : (Finset.univ.filter fun B' : Fin d.K => B'.val < k + 1) =
            (Finset.univ.filter fun B' : Fin d.K => B'.val < k) ∪ {B0} := by
          ext B'; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inl hlt'
            · exact Or.inr (Fin.ext (show B'.val = B0.val from heq))
          · rintro (hlt | rfl)
            · exact Nat.lt_succ_of_lt hlt
            · exact Nat.lt_succ_self k
        have hdisj : Disjoint (Finset.univ.filter fun B' : Fin d.K => B'.val < k) {B0} := by
          rw [Finset.disjoint_singleton_right]; simp [B0]
        rw [hset, Finset.sum_union hdisj, Finset.sum_singleton]
      refine ⟨by simp [prefStep, hl1], by simp [prefStep, hl2],
        by dsimp only [prefStep]; rw [hoff, hcs_mem B0, hoff_succ], fun B hBlt => ?_⟩
      dsimp only [prefStep]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hBlt with hlt' | heq
      · have hne : k ≠ B.val := by omega
        have h1 : B.val < (prev.1.set k (prev.2.2, cs.getD k 0)).length := by simp [hl1, B.isLt]
        have h2 : B.val < (prev.2.1.set k prev.2.2).length := by simp [hl2, B.isLt]
        rw [List.getD_eq_getElem _ _ h1, List.getElem_set_ne hne,
          ← List.getD_eq_getElem prev.1 (0, 0) (by omega : B.val < prev.1.length),
          List.getD_eq_getElem _ _ h2, List.getElem_set_ne hne,
          ← List.getD_eq_getElem prev.2.1 0 (by omega : B.val < prev.2.1.length)]
        exact hB B hlt'
      · have hBeq : B = B0 := Fin.ext heq
        subst hBeq
        have h1 : B0.val < (prev.1.set k (prev.2.2, cs.getD k 0)).length := by simp [hl1, B0.isLt]
        have h2 : B0.val < (prev.2.1.set k prev.2.2).length := by simp [hl2, B0.isLt]
        rw [List.getD_eq_getElem _ _ h1, List.getElem_set_self,
          List.getD_eq_getElem _ _ h2, List.getElem_set_self,
          hoff, hcs_mem B0]
        exact ⟨rfl, rfl⟩
  obtain ⟨hdir_len, hcur_len, hoff_K, hpr_eq⟩ := hpref d.K le_rfl
  set pr := (List.range d.K).foldl (prefStep cs) (List.replicate d.K (0, 0), List.replicate d.K 0, 0)
  have hsum_cards : off d.K = d.J := by
    unfold off
    have hfilt : (Finset.univ.filter fun B' : Fin d.K => B'.val < d.K) = Finset.univ := by
      ext B'; simp
    rw [hfilt]
    have := Finset.card_eq_sum_card_fiberwise (f := d.block) (s := Finset.univ) (t := Finset.univ)
      (fun j _ => Finset.mem_univ _)
    simpa [members] using this.symm
  have hoff_disj : ∀ B₁ B₂ : Fin d.K, ∀ r₁ r₂ : ℕ,
      r₁ < (members d.block B₁).card → r₂ < (members d.block B₂).card →
      off B₁.val + r₁ = off B₂.val + r₂ → B₁ = B₂ ∧ r₁ = r₂ := by
    have hle_sum : ∀ B₁ B₂ : Fin d.K, B₁.val < B₂.val →
        off B₁.val + (members d.block B₁).card ≤ off B₂.val := by
      intro B₁ B₂ hlt
      have hsub : (Finset.univ.filter fun B' : Fin d.K => B'.val < B₁.val) ∪ {B₁} ⊆
          (Finset.univ.filter fun B' : Fin d.K => B'.val < B₂.val) := by
        intro B' hB'
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hB' ⊢
        rcases hB' with h1 | rfl <;> omega
      have hdisj : Disjoint (Finset.univ.filter fun B' : Fin d.K => B'.val < B₁.val) {B₁} := by
        rw [Finset.disjoint_singleton_right]; simp
      have h1 := Finset.sum_le_sum_of_subset hsub (f := fun B' => (members d.block B').card)
      rw [Finset.sum_union hdisj, Finset.sum_singleton] at h1
      exact h1
    intro B₁ B₂ r₁ r₂ hr₁ hr₂ heq
    rcases Nat.lt_trichotomy B₁.val B₂.val with hlt | hEq | hgt
    · have := hle_sum B₁ B₂ hlt; omega
    · have hB : B₁ = B₂ := Fin.ext hEq; subst hB; exact ⟨rfl, by omega⟩
    · have := hle_sum B₂ B₁ hgt; omega
  have hoff_lt_J : ∀ B : Fin d.K, ∀ r : ℕ, r < (members d.block B).card →
      off B.val + r < d.J := by
    intro B r hr
    have hsub : (Finset.univ.filter fun B' : Fin d.K => B'.val < B.val) ∪ {B} ⊆
        (Finset.univ.filter fun B' : Fin d.K => B'.val < d.K) := by
      intro B' hB'; simp
    have hdisj : Disjoint (Finset.univ.filter fun B' : Fin d.K => B'.val < B.val) {B} := by
      rw [Finset.disjoint_singleton_right]; simp
    have h1 := Finset.sum_le_sum_of_subset hsub (f := fun B' => (members d.block B').card)
    rw [Finset.sum_union hdisj, Finset.sum_singleton] at h1
    change off B.val + (members d.block B).card ≤ off d.K at h1
    omega
  -- 3c: scatter
  have hscat : ∀ k (hk : k ≤ d.J),
      let sc := (List.range k).foldl (scatStep h.blocks) (List.replicate d.J 0, pr.2.1)
      sc.1.length = d.J ∧ sc.2.length = d.K ∧
      (∀ B : Fin d.K, sc.2.getD B.val 0 = off B.val +
        (Finset.univ.filter fun j : Fin d.J => j.val < k ∧ d.block j = B).card) ∧
      (∀ j : Fin d.J, j.val < k →
        sc.1.getD (off (d.block j).val + ascRankVal d.block j) 0 = j.val) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, hcur_len, fun B => ?_, fun j hj => by omega⟩
      simpa using (hpr_eq B B.isLt).2
    | succ k ih =>
      obtain ⟨hl1, hl2, hcur, hmem⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range k).foldl (scatStep h.blocks) (List.replicate d.J 0, pr.2.1)
      have hklt : k < d.J := by omega
      set j0 : Fin d.J := ⟨k, hklt⟩
      have hrank0 : ascRankVal d.block j0 =
          (Finset.univ.filter fun j : Fin d.J => j.val < k ∧ d.block j = d.block j0).card := by
        unfold ascRankVal; rfl
      have hpos0 : prev.2.getD (d.block j0).val 0 = off (d.block j0).val + ascRankVal d.block j0 := by
        rw [hcur (d.block j0), hrank0]
      have hrank0_lt : ascRankVal d.block j0 < (members d.block (d.block j0)).card :=
        (ascRank d.block (d.block j0) j0 rfl).isLt
      have hpos0_lt : off (d.block j0).val + ascRankVal d.block j0 < d.J :=
        hoff_lt_J (d.block j0) (ascRankVal d.block j0) hrank0_lt
      refine ⟨by simp [scatStep, hl1], by simp [scatStep, hl2], fun B => ?_, fun j hjlt => ?_⟩
      · dsimp only [scatStep]
        rw [hbl_get j0]
        have hset : (Finset.univ.filter fun j : Fin d.J => j.val < k + 1 ∧ d.block j = B) =
            (Finset.univ.filter fun j : Fin d.J => j.val < k ∧ d.block j = B) ∪
            (if d.block j0 = B then {j0} else ∅) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hbe
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hlt, hb⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact Or.inl ⟨hlt', hb⟩
              · exact Or.inr (Fin.ext (show j.val = j0.val from heq))
            · rintro (⟨hlt, hb⟩ | rfl)
              · exact ⟨Nat.lt_succ_of_lt hlt, hb⟩
              · exact ⟨Nat.lt_succ_self k, hbe⟩
          · simp only [Finset.notMem_empty, or_false]
            constructor
            · rintro ⟨hlt, hb⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact ⟨hlt', hb⟩
              · have hj0 : j = j0 := Fin.ext heq
                exact absurd (hj0 ▸ hb) hbe
            · rintro ⟨hlt, hb⟩; exact ⟨Nat.lt_succ_of_lt hlt, hb⟩
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin d.J => j.val < k ∧ d.block j = B)
            (if d.block j0 = B then {j0} else ∅) := by
          split_ifs
          · rw [Finset.disjoint_singleton_right]; simp [j0]
          · exact Finset.disjoint_empty_right _
        rw [hset, Finset.card_union_of_disjoint hdisj]
        by_cases hbe : d.block j0 = B
        · rw [if_pos hbe, Finset.card_singleton, hbe]
          rw [List.getD_eq_getElem _ _ (by simp [hl2, B.isLt]), List.getElem_set_self, hcur B]
          omega
        · rw [if_neg hbe, Finset.card_empty, add_zero]
          have hne : (d.block j0).val ≠ B.val := fun heq => hbe (Fin.ext heq)
          rw [List.getD_eq_getElem _ _ (by simp [hl2, B.isLt]), List.getElem_set_ne hne,
            ← List.getD_eq_getElem prev.2 0 (by omega : B.val < prev.2.length)]
          exact hcur B
      · dsimp only [scatStep]
        rw [hbl_get j0, hpos0]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hlt' | heq
        · have hrank_lt : ascRankVal d.block j < (members d.block (d.block j)).card :=
            (ascRank d.block (d.block j) j rfl).isLt
          have hpos_lt : off (d.block j).val + ascRankVal d.block j < d.J :=
            hoff_lt_J (d.block j) (ascRankVal d.block j) hrank_lt
          have hne : off (d.block j0).val + ascRankVal d.block j0 ≠
              off (d.block j).val + ascRankVal d.block j := by
            intro heq'
            obtain ⟨hBeq, hReq⟩ := hoff_disj (d.block j0) (d.block j)
              (ascRankVal d.block j0) (ascRankVal d.block j) hrank0_lt hrank_lt heq'
            have h1 := member_ascRank d.block (d.block j) j0 hBeq
            have h2 := member_ascRank d.block (d.block j) j rfl
            have hj_eq : j0 = j :=
              h1.symm.trans ((congrArg (member d.block (d.block j)) (Fin.ext hReq)).trans h2)
            have : k = j.val := congrArg Fin.val hj_eq
            omega
          rw [List.getD_eq_getElem _ _ (by simp [hl1, hpos_lt]), List.getElem_set_ne hne,
            ← List.getD_eq_getElem prev.1 0 (by omega : off (d.block j).val + ascRankVal d.block j < prev.1.length)]
          exact hmem j hlt'
        · have hj_eq : j = j0 := Fin.ext heq
          subst hj_eq
          rw [List.getD_eq_getElem _ _ (by simp [hl1, hpos0_lt]), List.getElem_set_self]
  obtain ⟨hmem_len, _, _, hmem_eq⟩ := hscat d.J le_rfl
  have hcsr_dir : (buildBlockCSR h).2.1 = pr.1 := by
    dsimp only [buildBlockCSR]; rw [hJ, hK, hcs_len]
  have hcsr_mem : (buildBlockCSR h).2.2 =
      ((List.range d.J).foldl (scatStep h.blocks) (List.replicate d.J 0, pr.2.1)).1 := by
    dsimp only [buildBlockCSR]; rw [hJ, hK, hcs_len]
  refine ⟨by rw [hcsr_dir]; exact hdir_len, by rw [hcsr_mem]; exact hmem_len, fun B => ?_, fun B idx => ?_⟩
  · rw [hcsr_dir, (hpr_eq B B.isLt).1]
  · rw [hcsr_dir, (hpr_eq B B.isLt).1, hcsr_mem]
    set j := member d.block B idx
    have hj_mem : j ∈ members d.block B := Finset.orderEmbOfFin_mem _ rfl idx
    have hBj : d.block j = B := by simpa [members] using hj_mem
    have hrank_eq : ascRankVal d.block j = idx.val := by
      have h1 := ascRank_member d.block B idx
      exact congrArg Fin.val h1
    have h4 := hmem_eq j j.isLt
    rw [hBj, hrank_eq] at h4
    exact h4

private theorem flatAddWork_le (b : ℕ) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    flatAddWork (scale b, a, c) ≤ 10 * b + 36 := by
  have hS : 1 ≤ scale b := Nat.one_le_two_pow
  have ha2 : a.2 < 2 * scale b := by rcases ha with h0 | ⟨_, h2⟩ <;> omega
  have hc2 : c.2 < 2 * scale b := by rcases hc with h0 | ⟨_, h2⟩ <;> omega
  have hlog1 : (2 * scale b).log2 ≤ b + 1 := by
    rw [Nat.log2_eq_log_two]
    have : 2 * scale b = 2 ^ (b + 1) := by unfold scale; rw [pow_succ']
    rw [this, Nat.log_pow (by norm_num)]
  have hcap : dividendCap (scale b, a, c) < 2 ^ (2 * b + 4) := by
    unfold dividendCap
    dsimp only
    have h1 : a.2 + c.2 ≤ 4 * scale b := by omega
    have h2 : 2 * scale b + 1 ≤ 3 * scale b := by omega
    have h3 : (a.2 + c.2) * (2 * scale b + 1) ≤ (4 * scale b) * (3 * scale b) :=
      Nat.mul_le_mul h1 h2
    have h4 : (4 * scale b) * (3 * scale b) = 12 * (2 ^ b * 2 ^ b) := by unfold scale; ring
    have h5 : 2 ^ b * 2 ^ b = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
    have h6 : 2 ^ (2 * b + 4) = 16 * 2 ^ (2 * b) := by rw [pow_add]; ring
    have hpos : 0 < 2 ^ (2 * b) := Nat.pos_of_ne_zero (by positivity)
    rw [h6]; omega
  have hlog2 : (dividendCap (scale b, a, c)).log2 ≤ 2 * b + 3 := by
    rw [Nat.log2_eq_log_two]
    by_cases h0 : dividendCap (scale b, a, c) = 0
    · rw [h0]; simp
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow h0 hcap)
  unfold flatAddWork
  dsimp only
  omega

/-- Combined specification, accuracy, threshold exactness, and cost bound of `evalTotalRegion`. -/
theorem evalTotal_spec (E : Evaluator ClipStore) (x : HighInput) (r_num r_den : ℕ)
    (κ : ℝ) (W₀ : ℕ) (T H : ℕ → ℕ → ℕ) (b_eval W_eval : ℕ) (y : Word.Output)
    (hrn : 0 < r_num) (hrd : 0 < r_den)
    (hr_lo : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / r_den)
    (himpl : Implements E
      (clippedFamily (highCircuitBlocks x.1.toCircData x.2.shape) x.1.p ((r_num : ℝ) / r_den))
      (highCircuitStore x.1.toCircData, (x.1.p, r_num, r_den)) κ W₀ T H)
    (hy_pos : 0 < y.2.1) (hy_feas : x.1.toNetData.Feasible y.flow)
    (hb1 : 1 ≤ b_eval) (hW0 : W₀ ≤ W_eval)
    (hW_load : 2 * (x.1.m + 1) * x.1.U ^ 2 * (interiorDenom x.1 * y.2.1 * x.1.U ^ 2) ≤ 2 ^ W_eval)
    (hb_κ : 32 * κ ≤ (scale b_eval : ℝ))
    (hb_K : 64 * x.1.K ≤ scale b_eval) :
    let inp : EvalTotalIn :=
      (ParsedHigh.ofHighData x.1, (highCircuitStore x.1.toCircData, (x.1.p, r_num, r_den)),
       (b_eval, scale b_eval, W_eval), y)
    let out := evalTotalFn E inp
    Valid b_eval out.2.2.2.1 ∧
    TotalApprox x ((r_num : ℝ) / r_den) (interiorFlow x.1 y.flow) (real b_eval out.2.2.2.1) ∧
    (out.2.2.1 = 1 ↔ real b_eval out.2.2.2.1 ≤ 1 / 2) ∧
    (evalTotalRegion E).plan.cost inp ≤
      10 * x.1.m + 22 * x.1.J + x.1.K * (T W_eval b_eval + 10 * b_eval + 70) + 120 := by
  intro inp out
  set h := ParsedHigh.ofHighData x.1
  set st : ClipStore := (highCircuitStore x.1.toCircData, (x.1.p, r_num, r_den))
  set r : ℝ := (r_num : ℝ) / r_den
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hrn) (by exact_mod_cast hrd)
  set D_int := h.interiorDen
  set D_y := max 1 y.2.1
  set D_low := D_int * D_y
  set D_out := D_low * h.U
  set D_load := h.U * D_out
  set yfs := (interiorizeFlows ((D_int, h.U, D_y), h, y.2.2.1)).2
  set loads := (accumLoads ((D_low, D_load), h, yfs)).2.2
  set csr := buildBlockCSR h
  set env : EvalEnv := (csr.2.1, csr.2.2, loads, (b_eval, scale b_eval, W_eval))
  have hacc := accumLoads_exact x y hy_pos hy_feas W_eval hW_load
  have hcsr := buildBlockCSR_exact x.1
  have hint := interiorize_good x hr_lo hy_feas
  -- Properties of every block query B : Fin x.1.K
  have hblock : ∀ B : Fin x.1.K,
      let req := evalBlockReq env B.val
      let ans := (E.run (st, req)).2
      E.region.plan.cost (st, req) ≤ T W_eval b_eval ∧
      Valid b_eval ans.1 ∧
      |real b_eval ans.1 - SmoothClip.clip x.1.p (x.1.values (interiorFlow x.1 y.flow) B / r)| ≤
        (1 / 32 : ℝ) * SmoothClip.clip x.1.p (x.1.values (interiorFlow x.1 y.flow) B / r) := by
    intro B
    set P := highCircuitBlocks x.1.toCircData x.2.shape
    set z : Fin (P.width B) → ℝ := fun idx =>
      x.1.load (interiorFlow x.1 y.flow) (member x.1.block B idx)
    have hz_pos : z ∈ posOrthant := fun idx => hint.2.1 (member x.1.block B idx)
    have hreq_eq : evalBlockReq env B.val =
        (B.val, b_eval, scale b_eval, W_eval,
         List.ofFn fun idx : Fin (P.width B) => loads.getD (member x.1.block B idx).val default) := by
      unfold evalBlockReq
      dsimp only [env]
      congr 1; congr 1; congr 1; congr 1
      have hcntB : (csr.2.1.getD B.val (0, 0)).2 = P.width B := hcsr.2.2.1 B
      apply List.ext_getElem
      · simp only [List.length_map, List.length_range, List.length_ofFn, hcntB]
      · intro idx h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hidx_lt : idx < (members x.1.block B).card := by
          simpa only [List.length_map, List.length_range, hcntB, P, highCircuitBlocks] using h1
        rw [hcsr.2.2.2 B ⟨idx, hidx_lt⟩]
        rfl
    have hrep : Eval.Represents W_eval
        (List.ofFn fun idx : Fin (P.width B) => loads.getD (member x.1.block B idx).val default) z :=
      ⟨fun idx => loads.getD (member x.1.block B idx).val default, rfl,
       fun idx => (hacc.2 (member x.1.block B idx)).1,
       fun idx => (hacc.2 (member x.1.block B idx)).2⟩
    have hev := himpl.eval B b_eval W_eval z _ hb1 hW0 hz_pos hrep
    rw [← hreq_eq] at hev
    have hκ : κ ≤ (1 / 32 : ℝ) * (2 : ℝ) ^ b_eval := by
      have : (scale b_eval : ℝ) = (2 : ℝ) ^ b_eval := by unfold scale; push_cast; rfl
      linarith only [hb_κ, this]
    have haccB := hev.2.2 (1 / 32) (by norm_num) hκ
    have hcost_eq : (clippedFamily P x.1.p r).cost B z =
        SmoothClip.clip x.1.p (x.1.values (interiorFlow x.1 y.flow) B / r) := by
      have h1 : (clippedFamily P x.1.p r).cost B z =
          SmoothClip.clip x.1.p ((ascLocalCircuit x.1.block B (x.1.cost B)).cost
            (fun idx => x.1.load (interiorFlow x.1 y.flow) (member x.1.block B idx)) / r) := rfl
      rw [h1, ascLocalCircuit_cost]
      rfl
    have haccB1 := haccB.1
    rw [hcost_eq] at haccB1
    exact ⟨hev.1, hev.2.1.1.1, haccB1⟩
  -- Induct the `evalBlocks` loop for `k = 0 .. K`
  let ws : Fin x.1.K → Words := fun B => (E.run (st, evalBlockReq env B.val)).2.1
  let sumAt (k : ℕ) : Words :=
    (List.range k).foldl
      (fun acc i => if h : i < x.1.K then addWords (scale b_eval, acc, ws ⟨i, h⟩) else acc) ((0, 0), 0)
  have hloop : ∀ k (hk : k ≤ x.1.K),
      (evalBlockStep E)^[k] (x.1.K, 0, ((0, 0), 0), st, env) =
      (x.1.K - k, k, sumAt k, st, env) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      dsimp only [evalBlockStep, sumAt]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hklt : k < x.1.K := by omega
      rw [dif_pos hklt, E.keeps]
      have hsub : x.1.K - k - 1 = x.1.K - (k + 1) := by omega
      rw [hsub]
  have hfin_eq : evalBlocks E (x.1.K, 0, ((0, 0), 0), st, env) =
      (0, x.1.K, sumAt x.1.K, st, env) := by
    unfold evalBlocks; dsimp only; rw [hloop x.1.K le_rfl, Nat.sub_self]
  have hv_eq : out.2.2.2.1 = sumAt x.1.K := by
    dsimp only [out, evalTotalFn, inp]
    change (evalBlocks E (x.1.K, 0, ((0, 0), 0), st, env)).2.2.1 = sumAt x.1.K
    rw [hfin_eq]
  have hflag_eq : out.2.2.1 = isLeHalf (scale b_eval) (sumAt x.1.K) := by
    dsimp only [out, evalTotalFn, inp]
    change isLeHalf (evalBlocks E (x.1.K, 0, ((0, 0), 0), st, env)).2.2.2.2.2.2.2.2.1
      (evalBlocks E (x.1.K, 0, ((0, 0), 0), st, env)).2.2.1 = _
    rw [hfin_eq]
  have hclip_nn : ∀ B : Fin x.1.K, 0 ≤ SmoothClip.clip x.1.p (x.1.values (interiorFlow x.1 y.flow) B / r) := by
    intro B
    have hval_nn : 0 ≤ x.1.values (interiorFlow x.1 y.flow) B :=
      high_values_nonneg x hint.1 B
    have ht_nn : 0 ≤ x.1.values (interiorFlow x.1 y.flow) B / r := div_nonneg hval_nn hr_pos.le
    unfold SmoothClip.clip SmoothClip.splice SmoothClip.top SmoothClip.coef
    dsimp only
    split_ifs with h1
    · positivity
    · have hsub : 0 ≤ x.1.values (interiorFlow x.1 y.flow) B / r - 1 := by linarith
      have hmul1 : 0 ≤ (x.1.p : ℝ) * (x.1.values (interiorFlow x.1 y.flow) B / r - 1) :=
        mul_nonneg (by positivity) hsub
      have hmul2 : 0 ≤ (x.1.p : ℝ) * ((x.1.p - 1 : ℕ) : ℝ) / 2 *
          (x.1.values (interiorFlow x.1 y.flow) B / r - 1) ^ 2 := by positivity
      linarith
  have hsum_acc := floatSum_accuracy b_eval x.1.K ws
    (fun B => SmoothClip.clip x.1.p (x.1.values (interiorFlow x.1 y.flow) B / r))
    (fun B => (hblock B).2.1) hclip_nn (fun B => (hblock B).2.2) hb_K
  have htot_eq : ∑ B : Fin x.1.K, SmoothClip.clip x.1.p (x.1.values (interiorFlow x.1 y.flow) B / r) =
      SmoothClip.total x.1.p r (x.1.values (interiorFlow x.1 y.flow)) := rfl
  refine ⟨by rw [hv_eq]; exact hsum_acc.1, ?_, ?_, ?_⟩
  · -- TotalApprox
    rw [hv_eq]
    unfold TotalApprox
    rw [← htot_eq]
    exact hsum_acc.2
  · -- isLeHalf iff
    rw [hflag_eq, hv_eq]
    exact isLeHalf_iff b_eval (sumAt x.1.K) hsum_acc.1
  · -- Cost bound
    have hDy_if : (if y.2.1 = 0 then 1 else y.2.1) = D_y := by
      dsimp only [D_y]; split_ifs <;> omega
    have hval_all : ∀ k ≤ x.1.K, Valid b_eval (sumAt k) := by
      intro k hk
      induction k with
      | zero => exact Or.inl rfl
      | succ k' ih' =>
        dsimp only [sumAt]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          dif_pos (by omega : k' < x.1.K)]
        exact (add_correct b_eval (sumAt k') (ws ⟨k', by omega⟩) (ih' (by omega))
          (hblock ⟨k', by omega⟩).2.1).2
    have hstep_cost : ∀ k (hk : k < x.1.K),
        (evalBlockStepRegion E).plan.cost (x.1.K - k, k, sumAt k, st, env) ≤
          5 * (members x.1.block ⟨k, hk⟩).card + T W_eval b_eval + 10 * b_eval + 52 := by
      intro k hk
      set B : Fin x.1.K := ⟨k, hk⟩
      simp only [evalBlockStepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost, VerifiedRegion.action_cost]
      have hg := gatherLocalRegion_cost_le (env.1.getD k (0, 0), env.2.1, env.2.2.1)
      have hcnt_k : (env.1.getD k (0, 0)).2 = (members x.1.block B).card := hcsr.2.2.1 B
      rw [hcnt_k] at hg
      have hEv : E.region.plan.cost (st, evalBlockReq env k) ≤ T W_eval b_eval := (hblock B).1
      have hadd_c : FloatWords.additionRegion.plan.cost (scale b_eval, sumAt k, ws B) ≤ 10 * b_eval + 36 := by
        change flatAddWork (scale b_eval, sumAt k, ws B) ≤ 10 * b_eval + 36
        exact flatAddWork_le b_eval (sumAt k) (ws B) (hval_all k hk.le) (hblock B).2.1
      change 1 + gatherLocalRegion.plan.cost (env.1.getD k (0, 0), env.2.1, env.2.2.1) + 1 +
          E.region.plan.cost (st, evalBlockReq env k) + 1 +
          FloatWords.additionRegion.plan.cost (scale b_eval, sumAt k, ws B) + 1 ≤ _
      omega
    have hcharge : ∀ rem (hrem : rem ≤ x.1.K),
        Countdown.charge evalNever (evalBlockStep E) (evalBlockStepRegion E).plan.cost rem
          (rem, x.1.K - rem, sumAt (x.1.K - rem), st, env) ≤
        5 * (∑ B ∈ Finset.univ.filter (fun B : Fin x.1.K => x.1.K - rem ≤ B.val),
              (members x.1.block B).card) +
        rem * (T W_eval b_eval + 10 * b_eval + 54) + 1 := by
      intro rem hrem
      induction rem with
      | zero =>
        simp [Countdown.charge]
      | succ rem ih =>
        simp only [Countdown.charge, evalNever, ↓reduceIte]
        set k := x.1.K - (rem + 1)
        have hklt : k < x.1.K := by omega
        set B0 : Fin x.1.K := ⟨k, hklt⟩
        have hnext : evalBlockStep E (rem + 1, k, sumAt k, st, env) =
            (rem, x.1.K - rem, sumAt (x.1.K - rem), st, env) := by
          have h1 := hloop k (by omega)
          have h2 := hloop (k + 1) (by omega)
          have hk1 : k.succ = x.1.K - rem := by omega
          have hsub : x.1.K - k = rem + 1 := by omega
          have hsub2 : x.1.K - (k + 1) = rem := by omega
          rw [hsub] at h1
          rw [hsub2, show k + 1 = x.1.K - rem from hk1] at h2
          rw [← h1, ← Function.iterate_succ_apply' (evalBlockStep E) k, hk1]
          exact h2
        rw [hnext]
        have hih := ih (by omega)
        have hsc := hstep_cost k hklt
        rw [show x.1.K - k = rem + 1 by omega] at hsc
        have hset : (Finset.univ.filter fun B : Fin x.1.K => k ≤ B.val) =
            {B0} ∪ (Finset.univ.filter fun B : Fin x.1.K => x.1.K - rem ≤ B.val) := by
          ext B; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro hle
            rcases Nat.eq_or_lt_of_le hle with heq | hlt
            · exact Or.inl (Fin.ext (show B.val = B0.val from heq.symm))
            · exact Or.inr (by omega)
          · rintro (rfl | hle)
            · exact le_rfl
            · omega
        have hdisj : Disjoint {B0} (Finset.univ.filter fun B : Fin x.1.K => x.1.K - rem ≤ B.val) := by
          rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [B0]; omega
        rw [hset, Finset.sum_union hdisj, Finset.sum_singleton]
        have hmul : (rem + 1) * (T W_eval b_eval + 10 * b_eval + 54) =
            rem * (T W_eval b_eval + 10 * b_eval + 54) + (T W_eval b_eval + 10 * b_eval + 54) := by ring
        dsimp only [B0]
        omega
    have hchK := hcharge x.1.K le_rfl
    rw [Nat.sub_self] at hchK
    have hsum_all : ∑ B ∈ Finset.univ.filter (fun B : Fin x.1.K => 0 ≤ B.val),
        (members x.1.block B).card = x.1.J := by
      have hf : (Finset.univ.filter fun B : Fin x.1.K => 0 ≤ B.val) = Finset.univ := by
        ext B; simp
      rw [hf]
      have := Finset.card_eq_sum_card_fiberwise (f := x.1.block) (s := Finset.univ) (t := Finset.univ)
        (fun j _ => Finset.mem_univ _)
      simpa [members] using this.symm
    rw [hsum_all] at hchK
    have hc1 := interiorizeFlowsRegion_cost_le ((D_int, h.U, D_y), h, y.2.2.1)
    have hc2 := accumLoadsRegion_cost_le ((D_low, D_load), h, yfs)
    have hc3 := buildBlockCSRRegion_cost_le h
    have helen : h.edges.length = x.1.m := by simp [h, ParsedHigh.ofHighData, ParsedHigh.edges]
    rw [helen] at hc1 hc2
    have hJeq : h.J = x.1.J := rfl
    have hKeq : h.K = x.1.K := rfl
    rw [hJeq] at hc2 hc3
    rw [hKeq] at hc3
    simp only [evalTotalRegion, emptyPricesRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost, emptyPricesWork]
    dsimp only [inp]
    rw [hDy_if]
    have hc4 : (evalBlocksRegion E).plan.cost (x.1.K, 0, ((0, 0), 0), st, env) ≤
        5 * x.1.J + x.1.K * (T W_eval b_eval + 10 * b_eval + 54) + 1 := hchK
    have h10K : 10 * x.1.K + x.1.K * (T W_eval b_eval + 10 * b_eval + 54) ≤
        x.1.K * (T W_eval b_eval + 10 * b_eval + 70) := by
      nlinarith
    change 1 + interiorizeFlowsRegion.plan.cost ((D_int, h.U, D_y), h, y.2.2.1) + 1 +
      accumLoadsRegion.plan.cost ((D_low, D_load), h, yfs) + 1 +
      buildBlockCSRRegion.plan.cost h + 1 +
      (evalBlocksRegion E).plan.cost (x.1.K, 0, ((0, 0), 0), st, env) + 1 + 1 ≤ _
    omega

end BlockFlow.Word.Applications.High

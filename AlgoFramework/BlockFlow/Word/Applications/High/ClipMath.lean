import BlockFlow.Word.Program.CircuitCodec
import BlockFlow.Applications.Scaling.SmoothClip.Arithmetic.Chain
import BlockFlow.Applications.Circuit.Precision.Physical.ScalarRegions
import BlockFlow.Word.Applications.High.Curvature

/-!
# Clipped circuit evaluator: mathematical specification, float accuracy, and exponent bounds

Defines the pure word-RAM semantics `clipRun` for the quadratically clipped circuit
evaluator `SmoothClip.cost (P.circuit B).cost p (r_num / r_den)` over
`ClipStore := CircuitStore × (ℕ × ℕ × ℕ)` (storing `(p, r_num, r_den)`), and proves:

1. `powWords`: `O(log p)` binary repeated squaring with `(1 - 2*e/2^b)*t^e ≤ real b ≤ t^e`
   and linear exponent width `e * (H + 1)`.
2. `subOneWords`: cancellation-free `t - 1` for `real b t > 1` using `cappedPower` and
   `sourceConvert`, with relative error `≤ 1 / 2^b`.
3. `clipScalarWords`: value `SmoothClip.clip p (v / r)` and scalar slope
   `SmoothClip.first p (v / r) / r` with relative error `≤ 16 * p / 2^b`.
4. Global sensitivity of `SmoothClip.clip` and `SmoothClip.first` (`t * first ≤ p * clip`,
   `t * second ≤ (p - 1) * first`, MVT relative perturbation across `t = 1`).
5. `clipRun_accurate` and `clipRun_answerFits`: full `Eval.Accurate` and `Eval.AnswerFits`
   for `κ_clip = 65536 * Q^5 * p^2`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.High

open Engine Engine.Library
open BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Circuit.Precision.Physical.Width
open BlockFlow.Applications.Scaling
open BlockFlow.Word BlockFlow.Word.Eval

/-! ## 1. Basic float helpers and width lemmas -/

/-- Store for the clipped circuit evaluator: base `CircuitStore` plus `(p, r_num, r_den)`. -/
abbrev ClipStore := CircuitStore × (ℕ × ℕ × ℕ)

/-- Exact float word for `1` at scale `S = 2 ^ b`. -/
def oneWord (S : ℕ) : Words := ((0, 0), S)

theorem oneWord_real (b : ℕ) : real b (oneWord (scale b)) = 1 := by
  have hS : (scale b : ℝ) ≠ 0 := by unfold scale; positivity
  simp [oneWord, real, decode, FloatWords.model, FixedGrid.integer, hS]

theorem oneWord_width (b : ℕ) : LeafWidth b 0 (oneWord (scale b)) := by
  have hS : 0 < scale b := by unfold scale; positivity
  refine ⟨Or.inr ⟨le_rfl, by dsimp [oneWord]; omega⟩, Or.inl rfl, fun hz => by dsimp [oneWord] at hz; omega, ?_⟩
  simp [oneWord, FixedGrid.magnitude]

theorem leafWidth_mono {b A B : ℕ} {w : Words} (h : LeafWidth b A w) (hAB : A ≤ B) :
    LeafWidth b B w :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hAB⟩

private theorem round_pos_aux (b : ℕ) {x : ℝ} (h : 0 < x) : 0 < floatingRound b x := by
  have hm : 0 < (encode b x).mantissa := Nat.one_le_two_pow.trans (encode_bounds b x h).1
  unfold floatingRound decode
  exact mul_pos (div_pos (Nat.cast_pos.mpr hm) (by unfold scale; positivity)) (by positivity)

private theorem real_pos_of_nz (b : ℕ) {w : Words} (hw : Valid b w) (hz : w.2 ≠ 0) :
    0 < real b w :=
  real_pos b (hw.resolve_left hz)

theorem real_nonneg_of_words (b : ℕ) (w : Words) : 0 ≤ real b w := by
  unfold real decode model scale
  positivity

theorem mul_leafWidth (b A B : ℕ) (a c : Words)
    (ha : LeafWidth b A a) (hc : LeafWidth b B c) :
    LeafWidth b (A + B + 1) (mulWords (scale b, a, c)) := by
  have he := mul_correct b a c ha.1 hc.1
  refine ⟨he.2, mul_exponent_canonical _, ?_, ?_⟩
  · intro hz
    by_cases h : a.2 = 0 ∨ c.2 = 0
    · simp [mulWords, mulRequest, h, finish, zeroRequest]
    · have hpos := mul_pos (real_pos_of_nz b ha.1 (fun h0 => h (.inl h0)))
        (real_pos_of_nz b hc.1 (fun h0 => h (.inr h0)))
      exact False.elim ((round_pos_aux b hpos).ne' (he.1.symm.trans (real_zero b hz)))
  · exact (mul_exp_bound _).trans (Nat.add_le_add_right (Nat.add_le_add ha.2.2.2 hc.2.2.2) 1)

theorem div_leafWidth (b A B : ℕ) (a c : Words)
    (ha : LeafWidth b A a) (hc : LeafWidth b B c) :
    LeafWidth b (A + B + 1) (divWords (scale b, a, c)) := by
  have he := div_correct b a c ha.1 hc.1
  refine ⟨he.2, div_exponent_canonical _, ?_, ?_⟩
  · intro hz
    by_cases h : a.2 = 0 ∨ c.2 = 0
    · simp [divWords, divRequest, h, finish, zeroRequest]
    · have hpos := div_pos (real_pos_of_nz b ha.1 (fun h0 => h (.inl h0)))
        (real_pos_of_nz b hc.1 (fun h0 => h (.inr h0)))
      exact False.elim ((round_pos_aux b hpos).ne' (he.1.symm.trans (real_zero b hz)))
  · exact (div_exp_bound _).trans (Nat.add_le_add_right (Nat.add_le_add ha.2.2.2 hc.2.2.2) 1)

theorem add_leafWidth (b A B : ℕ) (a c : Words)
    (ha : LeafWidth b A a) (hc : LeafWidth b B c) :
    LeafWidth b (max A B + 1) (addWords (scale b, a, c)) := by
  have he := add_correct b a c ha.1 hc.1
  refine ⟨he.2, add_exponent_canonical _ ha.2.1 hc.2.1, ?_, ?_⟩
  · intro hz
    by_cases h : a.2 = 0 ∧ c.2 = 0
    · unfold addWords addRequest
      dsimp only
      rcases (ordered_spec a c).1 with hh | hh
      · rw [hh.1, hh.2]
        simpa [aligned, finish, h.1] using hc.2.2.1 h.2
      · rw [hh.1, hh.2]
        simpa [aligned, finish, h.2] using ha.2.2.1 h.1
    · have hpos : 0 < real b a + real b c := by
        by_cases h0 : a.2 = 0
        · exact add_pos_of_nonneg_of_pos (real_nonneg_of_words b _)
            (real_pos_of_nz b hc.1 (fun ht => h ⟨h0, ht⟩))
        · exact add_pos_of_pos_of_nonneg (real_pos_of_nz b ha.1 h0)
            (real_nonneg_of_words b _)
      exact False.elim ((round_pos_aux b hpos).ne' (he.1.symm.trans (real_zero b hz)))
  · exact (add_exp_max _).trans (Nat.add_le_add_right (max_le_max ha.2.2.2 hc.2.2.2) 1)

theorem floatingRound_bounds (b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 - 1 / (scale b : ℝ)) * x ≤ floatingRound b x ∧ floatingRound b x ≤ x := by
  obtain ⟨_, hle, herr⟩ := floating_error b x hx
  exact ⟨by ring_nf at herr ⊢; linarith, hle⟩

theorem mulWords_bounds (b : ℕ) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    (1 - 1 / (scale b : ℝ)) * (real b a * real b c) ≤ real b (mulWords (scale b, a, c)) ∧
      real b (mulWords (scale b, a, c)) ≤ real b a * real b c := by
  rw [(mul_correct b a c ha hc).1]
  exact floatingRound_bounds b (mul_nonneg (real_nonneg_of_words b a) (real_nonneg_of_words b c))

theorem divWords_bounds (b : ℕ) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    (1 - 1 / (scale b : ℝ)) * (real b a / real b c) ≤ real b (divWords (scale b, a, c)) ∧
      real b (divWords (scale b, a, c)) ≤ real b a / real b c := by
  rw [(div_correct b a c ha hc).1]
  exact floatingRound_bounds b (div_nonneg (real_nonneg_of_words b a) (real_nonneg_of_words b c))

theorem addWords_bounds (b : ℕ) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    (1 - 1 / (scale b : ℝ)) * (real b a + real b c) ≤ real b (addWords (scale b, a, c)) ∧
      real b (addWords (scale b, a, c)) ≤ real b a + real b c := by
  rw [(add_correct b a c ha hc).1]
  exact floatingRound_bounds b (add_nonneg (real_nonneg_of_words b a) (real_nonneg_of_words b c))

/-! ## 2. Exact comparison `real b w ≤ 1` -/

/-- O(1) comparison testing whether a valid float word represents a value `≤ 1`. -/
def isLeOne (S : ℕ) (w : Words) : Bool :=
  decide (w.2 = 0 ∨ w.1.1 < w.1.2 ∨ (w.1.1 = w.1.2 ∧ w.2 ≤ S))

theorem isLeOne_iff (b : ℕ) (w : Words) (hw : Valid b w) :
    isLeOne (scale b) w = true ↔ real b w ≤ 1 := by
  unfold isLeOne
  rw [decide_eq_true_eq]
  rcases hw with hz | hp
  · simp [hz, real_zero b hz]
  · have hS : (0 : ℝ) < scale b := by unfold scale; positivity
    have hlo : (1 : ℝ) ≤ (w.2 : ℝ) / scale b := (one_le_div hS).mpr (by exact_mod_cast hp.1)
    have hhi : (w.2 : ℝ) / scale b < 2 := (div_lt_iff₀ hS).mpr (by exact_mod_cast hp.2)
    have hnz : w.2 ≠ 0 := by
      have hS0 : 0 < scale b := by unfold scale; positivity
      have h1 : scale b ≤ w.2 := hp.1
      omega
    constructor
    · rintro (h0 | hlt | ⟨heq, hle⟩)
      · exact False.elim (hnz h0)
      · have hint : FixedGrid.integer w.1 ≤ -1 := by unfold FixedGrid.integer; omega
        have hpow : (2 : ℝ) ^ FixedGrid.integer w.1 ≤ (2 : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) hint
        have hval : real b w = (w.2 : ℝ) / scale b * (2 : ℝ) ^ FixedGrid.integer w.1 := rfl
        rw [hval]
        have h1 : (w.2 : ℝ) / scale b * (2 : ℝ) ^ FixedGrid.integer w.1 ≤ 2 * (2 : ℝ) ^ (-1 : ℤ) :=
          mul_le_mul hhi.le hpow (by positivity) (by norm_num)
        norm_num at h1
        exact h1
      · have hint : FixedGrid.integer w.1 = 0 := by unfold FixedGrid.integer; omega
        have hval : real b w = (w.2 : ℝ) / scale b * (2 : ℝ) ^ FixedGrid.integer w.1 := rfl
        rw [hval, hint, zpow_zero, mul_one]
        exact (div_le_one hS).mpr (by exact_mod_cast hle)
    · intro hle
      rcases lt_trichotomy w.1.1 w.1.2 with hlt | heq | hgt
      · exact Or.inr (Or.inl hlt)
      · right; right; refine ⟨heq, ?_⟩
        have hint : FixedGrid.integer w.1 = 0 := by unfold FixedGrid.integer; omega
        have hval : real b w = (w.2 : ℝ) / scale b * (2 : ℝ) ^ FixedGrid.integer w.1 := rfl
        rw [hval, hint, zpow_zero, mul_one] at hle
        exact_mod_cast (div_le_one hS).mp hle
      · exfalso
        have hint : (1 : ℤ) ≤ FixedGrid.integer w.1 := by unfold FixedGrid.integer; omega
        have hpow : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ FixedGrid.integer w.1 :=
          zpow_le_zpow_right₀ (by norm_num) hint
        have hval : real b w = (w.2 : ℝ) / scale b * (2 : ℝ) ^ FixedGrid.integer w.1 := rfl
        rw [hval] at hle
        have h2 : (1 : ℝ) * 2 ≤ (w.2 : ℝ) / scale b * (2 : ℝ) ^ FixedGrid.integer w.1 :=
          mul_le_mul hlo (by norm_num at hpow; exact hpow) (by norm_num) (by positivity)
        linarith

/-! ## 3. Binary repeated squaring `powWords` -/

/-- One step of binary exponentiation on `(acc, base, rem)`. Only squares `base` when
`rem / 2 > 0`, keeping intermediate exponent widths bounded by `e * (H + 1)`. -/
def powStep (S : ℕ) (st : Words × Words × ℕ) : Words × Words × ℕ :=
  let acc' := if st.2.2 % 2 = 1 then mulWords (S, st.1, st.2.1) else st.1
  let rem' := st.2.2 / 2
  let base' := if 0 < rem' then mulWords (S, st.2.1, st.2.1) else st.2.1
  (acc', base', rem')

/-- Number of iterations for binary exponentiation by `e`. -/
def powSteps (e : ℕ) : ℕ :=
  if e = 0 then 0 else e.log2 + 1

/-- Binary repeated squaring in floating words. -/
def powWords (S : ℕ) (w : Words) (e : ℕ) : Words :=
  ((powStep S)^[powSteps e] (oneWord S, w, e)).1

private theorem bernoulli_sub {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - δ)
    have hnn : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
    nlinarith only [hmul, hnn]

/-- Loop invariant for `k` steps of `powStep`. -/
private theorem powStep_iter_inv (b H : ℕ) (w : Words) (hw : LeafWidth b H w) (e k : ℕ) :
    let st := (powStep (scale b))^[k] (oneWord (scale b), w, e)
    let m := e % 2 ^ k
    let δ : ℝ := 1 / (scale b : ℝ)
    st.2.2 = e / 2 ^ k ∧
    LeafWidth b (m * (H + 1)) st.1 ∧
    (0 < st.2.2 → LeafWidth b (2 ^ k * (H + 1) - 1) st.2.1) ∧
    (1 - δ) ^ (2 * m) * (real b w) ^ m ≤ real b st.1 ∧
    real b st.1 ≤ (real b w) ^ m ∧
    (0 < st.2.2 →
      (1 - δ) ^ (2 ^ k - 1) * (real b w) ^ (2 ^ k) ≤ real b st.2.1 ∧
      real b st.2.1 ≤ (real b w) ^ (2 ^ k)) ∧
    Valid b st.2.1 := by
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, hw.1⟩
    · simpa [Nat.mod_one] using oneWord_width b
    · intro _; simpa using hw
    · simp [oneWord_real, Nat.mod_one]
    · simp [oneWord_real, Nat.mod_one]
    · intro _; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set st := (powStep (scale b))^[k] (oneWord (scale b), w, e)
    set m := e % 2 ^ k
    set δ : ℝ := 1 / (scale b : ℝ)
    obtain ⟨hrem, haccW, hbaseW, haccLo, haccHi, hbaseB, hbaseV⟩ := ih
    have hδ0 : 0 ≤ δ := by dsimp [δ]; unfold scale; positivity
    have hδ1 : δ ≤ 1 := by
      dsimp [δ]; unfold scale
      have h1 : (1 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact (div_le_one (by positivity)).mpr h1
    have h1δ : 0 ≤ 1 - δ := by linarith
    have hw0 : 0 ≤ real b w := real_nonneg_of_words b w
    have hrem_next : st.2.2 / 2 = e / 2 ^ (k + 1) := by
      rw [hrem, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have hm_next : e % 2 ^ (k + 1) = m + (st.2.2 % 2) * 2 ^ k := by
      have hdiv := Nat.div_add_mod e (2 ^ k)
      have hrem2 := Nat.div_add_mod st.2.2 2
      have hmod_lt : m < 2 ^ k := Nat.mod_lt e (Nat.two_pow_pos k)
      have hbit_lt : st.2.2 % 2 < 2 := Nat.mod_lt _ (by decide)
      have heq : e = (m + (st.2.2 % 2) * 2 ^ k) + (st.2.2 / 2) * 2 ^ (k + 1) := by
        have h1 : 2 ^ k * st.2.2 + m = e := by rw [hrem]; exact hdiv
        calc e = 2 ^ k * st.2.2 + m := h1.symm
          _ = 2 ^ k * (2 * (st.2.2 / 2) + st.2.2 % 2) + m := by rw [hrem2]
          _ = (m + st.2.2 % 2 * 2 ^ k) + st.2.2 / 2 * 2 ^ (k + 1) := by
            rw [Nat.pow_succ]; ring
      have hlt : m + (st.2.2 % 2) * 2 ^ k < 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; nlinarith only [hmod_lt, hbit_lt]
      conv_lhs => rw [heq]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    -- Show acc' bounds and width
    have hacc_next :
        LeafWidth b ((e % 2 ^ (k + 1)) * (H + 1)) (powStep (scale b) st).1 ∧
        (1 - δ) ^ (2 * (e % 2 ^ (k + 1))) * (real b w) ^ (e % 2 ^ (k + 1)) ≤
          real b (powStep (scale b) st).1 ∧
        real b (powStep (scale b) st).1 ≤ (real b w) ^ (e % 2 ^ (k + 1)) := by
      unfold powStep
      dsimp only
      by_cases hbit : st.2.2 % 2 = 1
      · have hpos : 0 < st.2.2 := by omega
        have hbw := hbaseW hpos
        obtain ⟨hblo, hbhi⟩ := hbaseB hpos
        have hm1 : e % 2 ^ (k + 1) = m + 2 ^ k := by rw [hm_next, hbit, one_mul]
        rw [if_pos hbit, hm1]
        refine ⟨?_, ?_, ?_⟩
        · have hw_mul := mul_leafWidth b _ _ _ _ haccW hbw
          have heqW : m * (H + 1) + (2 ^ k * (H + 1) - 1) + 1 = (m + 2 ^ k) * (H + 1) := by
            have hp : 1 ≤ 2 ^ k * (H + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
            rw [Nat.add_mul]; omega
          exact heqW ▸ hw_mul
        · obtain ⟨hmlo, _⟩ := mulWords_bounds b st.1 st.2.1 haccW.1 hbaseV
          have h1 : (1 - δ) * ((1 - δ) ^ (2 * m) * (real b w) ^ m *
              ((1 - δ) ^ (2 ^ k - 1) * (real b w) ^ (2 ^ k))) ≤
              (1 - δ) * (real b st.1 * real b st.2.1) := by
            refine mul_le_mul_of_nonneg_left ?_ h1δ
            exact mul_le_mul haccLo hblo (by positivity) (real_nonneg_of_words b _)
          have hexp : 1 + 2 * m + (2 ^ k - 1) = 2 * m + 2 ^ k := by
            have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega
          have h2 : (1 - δ) ^ (2 * (m + 2 ^ k)) ≤ (1 - δ) ^ (2 * m + 2 ^ k) :=
            pow_le_pow_of_le_one h1δ (by linarith) (by omega)
          have h3 : (1 - δ) * ((1 - δ) ^ (2 * m) * (real b w) ^ m *
              ((1 - δ) ^ (2 ^ k - 1) * (real b w) ^ (2 ^ k))) =
              (1 - δ) ^ (2 * m + 2 ^ k) * (real b w) ^ (m + 2 ^ k) := by
            rw [← hexp, pow_add, pow_add, pow_add, pow_one]
            ring
          calc (1 - δ) ^ (2 * (m + 2 ^ k)) * (real b w) ^ (m + 2 ^ k)
              ≤ (1 - δ) ^ (2 * m + 2 ^ k) * (real b w) ^ (m + 2 ^ k) :=
                mul_le_mul_of_nonneg_right h2 (pow_nonneg hw0 _)
            _ = _ := h3.symm
            _ ≤ (1 - δ) * (real b st.1 * real b st.2.1) := h1
            _ ≤ real b (mulWords (scale b, st.1, st.2.1)) := hmlo
        · obtain ⟨_, hmhi⟩ := mulWords_bounds b st.1 st.2.1 haccW.1 hbaseV
          calc real b (mulWords (scale b, st.1, st.2.1))
              ≤ real b st.1 * real b st.2.1 := hmhi
            _ ≤ (real b w) ^ m * (real b w) ^ (2 ^ k) :=
                mul_le_mul haccHi hbhi (real_nonneg_of_words b _) (pow_nonneg hw0 _)
            _ = (real b w) ^ (m + 2 ^ k) := (pow_add _ _ _).symm
      · have hbit0 : st.2.2 % 2 = 0 := by omega
        have hm0 : e % 2 ^ (k + 1) = m := by rw [hm_next, hbit0]; simp
        rw [if_neg hbit, hm0]
        exact ⟨haccW, haccLo, haccHi⟩
    -- Show base' bounds, width, and validity
    have hbase_next :
        (0 < (powStep (scale b) st).2.2 →
          LeafWidth b (2 ^ (k + 1) * (H + 1) - 1) (powStep (scale b) st).2.1 ∧
          (1 - δ) ^ (2 ^ (k + 1) - 1) * (real b w) ^ (2 ^ (k + 1)) ≤
            real b (powStep (scale b) st).2.1 ∧
          real b (powStep (scale b) st).2.1 ≤ (real b w) ^ (2 ^ (k + 1))) ∧
        Valid b (powStep (scale b) st).2.1 := by
      unfold powStep
      dsimp only
      by_cases hremp : 0 < st.2.2 / 2
      · have hpos : 0 < st.2.2 := by omega
        have hbw := hbaseW hpos
        obtain ⟨hblo, hbhi⟩ := hbaseB hpos
        have hw_sq := mul_leafWidth b _ _ _ _ hbw hbw
        have heqW : (2 ^ k * (H + 1) - 1) + (2 ^ k * (H + 1) - 1) + 1 =
            2 ^ (k + 1) * (H + 1) - 1 := by
          have hp : 1 ≤ 2 ^ k * (H + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
          rw [Nat.pow_succ, Nat.mul_right_comm]; omega
        rw [if_pos hremp]
        refine ⟨fun _ => ⟨heqW ▸ hw_sq, ?_, ?_⟩, hw_sq.1⟩
        · obtain ⟨hmlo, _⟩ := mulWords_bounds b st.2.1 st.2.1 hbaseV hbaseV
          have h1 : (1 - δ) * (((1 - δ) ^ (2 ^ k - 1) * (real b w) ^ (2 ^ k)) *
              ((1 - δ) ^ (2 ^ k - 1) * (real b w) ^ (2 ^ k))) ≤
              (1 - δ) * (real b st.2.1 * real b st.2.1) := by
            refine mul_le_mul_of_nonneg_left ?_ h1δ
            exact mul_le_mul hblo hblo (by positivity) (real_nonneg_of_words b _)
          have hexp : 1 + (2 ^ k - 1) + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
            have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            rw [Nat.pow_succ]; omega
          have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          have h2 : (1 - δ) * (((1 - δ) ^ (2 ^ k - 1) * (real b w) ^ (2 ^ k)) *
              ((1 - δ) ^ (2 ^ k - 1) * (real b w) ^ (2 ^ k))) =
              (1 - δ) ^ (2 ^ (k + 1) - 1) * (real b w) ^ (2 ^ (k + 1)) := by
            rw [← hexp, ← hpow, pow_add, pow_add, pow_add, pow_one]
            ring
          exact (h2 ▸ h1).trans hmlo
        · obtain ⟨_, hmhi⟩ := mulWords_bounds b st.2.1 st.2.1 hbaseV hbaseV
          have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          calc real b (mulWords (scale b, st.2.1, st.2.1))
              ≤ real b st.2.1 * real b st.2.1 := hmhi
            _ ≤ (real b w) ^ (2 ^ k) * (real b w) ^ (2 ^ k) :=
                mul_le_mul hbhi hbhi (real_nonneg_of_words b _) (pow_nonneg hw0 _)
            _ = (real b w) ^ (2 ^ (k + 1)) := by rw [← pow_add, hpow]
      · rw [if_neg hremp]
        exact ⟨fun h => False.elim (hremp h), hbaseV⟩
    exact ⟨hrem_next, hacc_next.1, fun h => (hbase_next.1 h).1,
      hacc_next.2.1, hacc_next.2.2, fun h => ⟨(hbase_next.1 h).2.1, (hbase_next.1 h).2.2⟩,
      hbase_next.2⟩

theorem powSteps_lt_pow (e : ℕ) : e < 2 ^ powSteps e := by
  unfold powSteps
  split
  · next h0 => subst h0; decide
  · next _ =>
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) e

theorem powWords_spec (b H : ℕ) (w : Words) (hw : LeafWidth b H w) (e : ℕ) :
    LeafWidth b (e * (H + 1)) (powWords (scale b) w e) ∧
    (1 - 2 * (e : ℝ) / (scale b : ℝ)) * (real b w) ^ e ≤ real b (powWords (scale b) w e) ∧
    real b (powWords (scale b) w e) ≤ (real b w) ^ e := by
  have hinv := powStep_iter_inv b H w hw e (powSteps e)
  have hmod : e % 2 ^ powSteps e = e := Nat.mod_eq_of_lt (powSteps_lt_pow e)
  dsimp only at hinv
  rw [hmod] at hinv
  obtain ⟨_, hW, _, hlo, hhi, _, _⟩ := hinv
  refine ⟨hW, ?_, hhi⟩
  have hδ0 : 0 ≤ (1 : ℝ) / (scale b : ℝ) := by unfold scale; positivity
  have hδ1 : (1 : ℝ) / (scale b : ℝ) ≤ 1 := by
    unfold scale
    have h1 : (1 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    exact (div_le_one (by positivity)).mpr h1
  have hb := bernoulli_sub hδ0 hδ1 (2 * e)
  have hlin : 1 - 2 * (e : ℝ) / (scale b : ℝ) ≤ (1 - 1 / (scale b : ℝ)) ^ (2 * e) := by
    push_cast at hb
    linarith [show (2 : ℝ) * (e : ℝ) * (1 / (scale b : ℝ)) = 2 * (e : ℝ) / (scale b : ℝ) by ring]
  exact (mul_le_mul_of_nonneg_right hlin (pow_nonneg (real_nonneg_of_words b w) e)).trans hlo

theorem powStep_iter_valid (b H : ℕ) (w : Words) (hw : LeafWidth b H w) (e k : ℕ) :
    let st := (powStep (scale b))^[k] (oneWord (scale b), w, e)
    Valid b st.1 ∧ Valid b st.2.1 := by
  have hinv := powStep_iter_inv b H w hw e k
  exact ⟨hinv.2.1.1, hinv.2.2.2.2.2.2⟩

/-! ## 4. Cancellation-free `subOneWords` for `real b w > 1` -/

/-- Cancellation-free computation of `real b w - 1` when `real b w > 1`. -/
def subOneWords (S : ℕ) (w : Words) : Words :=
  let g := w.1.1 - w.1.2
  let q := cappedPower g (2 * S)
  if q < 2 * S then
    FloatWords.Ratio.sourceConvert (S, ((w.2 * q - S, 0), S))
  else
    w

theorem subOneWords_width (b H : ℕ) (w : Words) (hw : LeafWidth b H w) :
    LeafWidth b (max H (4 * b + 5)) (subOneWords (scale b) w) := by
  unfold subOneWords
  dsimp only
  split
  · next hlt =>
    have hm : w.2 ≤ 2 * scale b := by
      rcases hw.1 with hz | hp
      · omega
      · exact hp.2.le
    have hq : cappedPower (w.1.1 - w.1.2) (2 * scale b) ≤ 2 * scale b := cappedPower_le _ _
    have hprod : w.2 * cappedPower (w.1.1 - w.1.2) (2 * scale b) - scale b ≤ 2 ^ (2 * b + 2) := by
      have h1 : w.2 * cappedPower (w.1.1 - w.1.2) (2 * scale b) ≤ (2 * scale b) * (2 * scale b) :=
        Nat.mul_le_mul hm hq
      have h2 : (2 * scale b) * (2 * scale b) = 2 ^ (2 * b + 2) := by
        unfold scale; rw [Nat.pow_add, Nat.mul_comm 2 b, Nat.pow_mul]; ring
      omega
    have hS : scale b ≤ 2 ^ (2 * b + 2) := by
      unfold scale; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hfit : SignedRatio.Fits ((w.2 * cappedPower (w.1.1 - w.1.2) (2 * scale b) - scale b, 0),
        scale b) (2 * b + 2) :=
      ⟨by simpa [FixedGrid.magnitude] using hprod, hS⟩
    exact leafWidth_mono (FloatWords.Ratio.source_width b (2 * b + 2) _ hfit)
      (le_max_of_le_right (by omega))
  · exact leafWidth_mono hw (le_max_left _ _)

theorem subOneWords_spec (b : ℕ) (hb : 1 ≤ b) (w : Words) (hw : Valid b w)
    (hgt : 1 < real b w) :
    Valid b (subOneWords (scale b) w) ∧
    (1 - 1 / (scale b : ℝ)) * (real b w - 1) ≤ real b (subOneWords (scale b) w) ∧
    real b (subOneWords (scale b) w) ≤ (1 + 1 / (scale b : ℝ)) * (real b w - 1) := by
  have hp : Positive b w := by
    rcases hw with hz | hp
    · rw [real_zero b hz] at hgt; linarith
    · exact hp
  have hS : (0 : ℝ) < scale b := by unfold scale; positivity
  have hge_exp : w.1.2 ≤ w.1.1 := by
    by_contra! hlt
    have hle : isLeOne (scale b) w = true := by
      unfold isLeOne; rw [decide_eq_true_eq]; exact Or.inr (Or.inl hlt)
    linarith [(isLeOne_iff b w hw).mp hle]
  set g := w.1.1 - w.1.2
  have hg_int : FixedGrid.integer w.1 = (g : ℤ) := by unfold FixedGrid.integer; omega
  have hreal_w : real b w = (w.2 : ℝ) / (scale b : ℝ) * (2 : ℝ) ^ g := by
    unfold real decode FloatWords.model
    rw [hg_int, zpow_natCast]
  unfold subOneWords
  dsimp only
  split
  · next hlt =>
    have hpow_lt : 2 ^ g < 2 * scale b := by
      unfold cappedPower at hlt
      by_contra! hge
      rw [min_eq_left hge] at hlt
      exact lt_irrefl _ hlt
    have hq_eq : cappedPower g (2 * scale b) = 2 ^ g := cappedPower_of_le hpow_lt.le
    have hprod_ge : scale b ≤ w.2 * 2 ^ g := by
      have h1 : (1 : ℝ) < (w.2 : ℝ) / (scale b : ℝ) * (2 : ℝ) ^ g := hreal_w ▸ hgt
      have h1' : (1 : ℝ) < ((w.2 : ℝ) * (2 : ℝ) ^ g) / (scale b : ℝ) := by
        have heq : (w.2 : ℝ) / (scale b : ℝ) * (2 : ℝ) ^ g =
            ((w.2 : ℝ) * (2 : ℝ) ^ g) / (scale b : ℝ) := by ring
        linarith
      have h2 : (scale b : ℝ) < (w.2 : ℝ) * (2 : ℝ) ^ g := by
        have := (lt_div_iff₀ hS).mp h1'
        linarith
      exact_mod_cast h2.le
    have hmodel : SignedRatio.model ((w.2 * cappedPower g (2 * scale b) - scale b, 0), scale b) =
        real b w - 1 := by
      rw [hq_eq, hreal_w]
      unfold SignedRatio.model FixedGrid.raw
      simp only [Nat.cast_zero, sub_zero, Nat.cast_sub hprod_ge, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      field_simp [hS.ne']
    have hrep := FloatWords.Ratio.source_rep b _ (by rw [hmodel]; linarith)
    rw [hmodel] at hrep
    obtain ⟨hlo, hhi⟩ := floatingRound_bounds b (show 0 ≤ real b w - 1 by linarith)
    refine ⟨hrep.1, hrep.2.symm ▸ hlo, ?_⟩
    rw [hrep.2]
    have hnn : 0 ≤ (1 / (scale b : ℝ)) * (real b w - 1) := by positivity
    linarith
  · next hge =>
    have hge' : 2 * scale b ≤ cappedPower g (2 * scale b) := Nat.le_of_not_lt hge
    have hpow_ge : 2 * scale b ≤ 2 ^ g := by
      unfold cappedPower at hge'
      exact (le_min_iff.mp hge').2
    have hreal_ge : (2 : ℝ) * (scale b : ℝ) ≤ real b w := by
      rw [hreal_w]
      have h1 : (1 : ℝ) ≤ (w.2 : ℝ) / (scale b : ℝ) :=
        (one_le_div hS).mpr (by exact_mod_cast hp.1)
      have h2 : (2 : ℝ) * (scale b : ℝ) ≤ (2 : ℝ) ^ g := by exact_mod_cast hpow_ge
      calc (2 : ℝ) * (scale b : ℝ) = 1 * (2 * (scale b : ℝ)) := (one_mul _).symm
        _ ≤ (w.2 : ℝ) / (scale b : ℝ) * (2 : ℝ) ^ g :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
    have hS2 : (2 : ℝ) ≤ scale b := by
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
      exact_mod_cast (show 2 ≤ scale b by simpa [scale] using this)
    have hdiff_ge : (scale b : ℝ) ≤ real b w - 1 := by linarith
    have h1_le : (1 : ℝ) ≤ (1 / (scale b : ℝ)) * (real b w - 1) := by
      rw [one_div, inv_mul_eq_div, one_le_div hS]
      exact hdiff_ge
    refine ⟨hw, ?_, ?_⟩
    · have hnn : 0 ≤ (1 / (scale b : ℝ)) * (real b w - 1) := by positivity
      linarith
    · linarith

/-! ## 5. Scalar clipped value & slope `clipScalarWords` -/

/-- Compute `(val, slope)` approximating `(SmoothClip.clip p (v / r), SmoothClip.first p (v / r) / r)`
from normalized float `v_w` and positive integer parameters `(p, r_num, r_den)`. -/
def clipScalarWords (S p r_num r_den : ℕ) (v_w : Words) : Words × Words :=
  let r_w := FloatWords.Ratio.sourceConvert (S, ((r_num, 0), r_den))
  let p_w := FloatWords.Ratio.sourceConvert (S, ((p, 0), 1))
  let t_w := divWords (S, v_w, r_w)
  if isLeOne S t_w then
    let pm1 := powWords S t_w (p - 1)
    let val := mulWords (S, pm1, t_w)
    let num_s := mulWords (S, p_w, pm1)
    let slope := divWords (S, num_s, r_w)
    (val, slope)
  else
    let d_w := subOneWords S t_w
    let coef_w := FloatWords.Ratio.sourceConvert (S, ((p * (p - 1), 0), 2))
    let lin := mulWords (S, p_w, d_w)
    let qlin := mulWords (S, coef_w, d_w)
    let quad := mulWords (S, qlin, d_w)
    let v1 := addWords (S, oneWord S, lin)
    let val := addWords (S, v1, quad)
    let g1 := addWords (S, p_w, qlin)
    let num_s := addWords (S, g1, qlin)
    let slope := divWords (S, num_s, r_w)
    (val, slope)

/-- Exponent bound for `clipScalarWords` outputs given `LeafWidth b E v_w` and
`r_num, r_den, p^2` fitting width `W`. -/
def clipScalarExp (p E W b : ℕ) : ℕ :=
  (p + 3) * (E + 2 * W + 4 * b + 10) + 20

theorem clipScalarWords_width (b E W p r_num r_den : ℕ) (v_w : Words)
    (hv : LeafWidth b E v_w)
    (hr : SignedRatio.Fits ((r_num, 0), r_den) W)
    (hp : SignedRatio.Fits ((p * p, 0), 2) W) :
    let out := clipScalarWords (scale b) p r_num r_den v_w
    LeafWidth b (clipScalarExp p E W b) out.1 ∧
    LeafWidth b (clipScalarExp p E W b) out.2 := by
  have hp_fit : SignedRatio.Fits ((p, 0), 1) W := by
    refine ⟨?_, Nat.one_le_two_pow⟩
    have h1 : p ≤ p * p := Nat.le_mul_self p
    have h2 : p * p ≤ 2 ^ W := by simpa [FixedGrid.magnitude] using hp.num
    simpa [FixedGrid.magnitude] using h1.trans h2
  have hcoef_fit : SignedRatio.Fits ((p * (p - 1), 0), 2) W := by
    refine ⟨?_, hp.den⟩
    have h1 : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
    have h2 : p * p ≤ 2 ^ W := by simpa [FixedGrid.magnitude] using hp.num
    simpa [FixedGrid.magnitude] using h1.trans h2
  set r_w := FloatWords.Ratio.sourceConvert (scale b, ((r_num, 0), r_den))
  set p_w := FloatWords.Ratio.sourceConvert (scale b, ((p, 0), 1))
  set t_w := divWords (scale b, v_w, r_w)
  have hrW : LeafWidth b (2 * W + 1) r_w := FloatWords.Ratio.source_width b W _ hr
  have hpW : LeafWidth b (2 * W + 1) p_w := FloatWords.Ratio.source_width b W _ hp_fit
  have htW : LeafWidth b (E + (2 * W + 1) + 1) t_w := div_leafWidth b _ _ _ _ hv hrW
  unfold clipScalarWords
  dsimp only
  split
  · set pm1 := powWords (scale b) t_w (p - 1)
    have hpm1W : LeafWidth b ((p - 1) * (E + (2 * W + 1) + 1 + 1)) pm1 :=
      (powWords_spec b _ t_w htW (p - 1)).1
    have hvalW := mul_leafWidth b _ _ _ _ hpm1W htW
    have hnumsW := mul_leafWidth b _ _ _ _ hpW hpm1W
    have hslpW := div_leafWidth b _ _ _ _ hnumsW hrW
    have hle1 : (p - 1) * (E + (2 * W + 1) + 1 + 1) + (E + (2 * W + 1) + 1) + 1 ≤
        clipScalarExp p E W b := by
      unfold clipScalarExp
      have hpm : (p - 1) * (E + 2 * W + 3) ≤ p * (E + 2 * W + 4 * b + 10) :=
        Nat.mul_le_mul (Nat.sub_le p 1) (by omega)
      nlinarith only [hpm]
    have hle2 : 2 * W + 1 + (p - 1) * (E + (2 * W + 1) + 1 + 1) + 1 + (2 * W + 1) + 1 ≤
        clipScalarExp p E W b := by
      unfold clipScalarExp
      have hpm : (p - 1) * (E + 2 * W + 3) ≤ p * (E + 2 * W + 4 * b + 10) :=
        Nat.mul_le_mul (Nat.sub_le p 1) (by omega)
      nlinarith only [hpm]
    exact ⟨leafWidth_mono hvalW hle1, leafWidth_mono hslpW hle2⟩
  · set d_w := subOneWords (scale b) t_w
    set coef_w := FloatWords.Ratio.sourceConvert (scale b, ((p * (p - 1), 0), 2))
    have hdW : LeafWidth b (max (E + (2 * W + 1) + 1) (4 * b + 5)) d_w :=
      subOneWords_width b _ t_w htW
    have hcW : LeafWidth b (2 * W + 1) coef_w := FloatWords.Ratio.source_width b W _ hcoef_fit
    set D := max (E + (2 * W + 1) + 1) (4 * b + 5)
    have hD_le : D ≤ E + 2 * W + 4 * b + 7 := by dsimp [D]; omega
    have hlinW := mul_leafWidth b _ _ _ _ hpW hdW
    have hqlinW := mul_leafWidth b _ _ _ _ hcW hdW
    have hquadW := mul_leafWidth b _ _ _ _ hqlinW hdW
    have hv1W := add_leafWidth b _ _ _ _ (oneWord_width b) hlinW
    have hvalW := add_leafWidth b _ _ _ _ hv1W hquadW
    have hg1W := add_leafWidth b _ _ _ _ hpW hqlinW
    have hnumsW := add_leafWidth b _ _ _ _ hg1W hqlinW
    have hslpW := div_leafWidth b _ _ _ _ hnumsW hrW
    have hle1 : max (max 0 (2 * W + 1 + D + 1) + 1) (2 * W + 1 + D + 1 + D + 1) + 1 ≤
        clipScalarExp p E W b := by
      unfold clipScalarExp
      have : 2 * W + 1 + D + 1 + D + 1 + 1 ≤ 3 * (E + 2 * W + 4 * b + 10) + 20 := by omega
      have h0 : 3 * (E + 2 * W + 4 * b + 10) + 20 ≤
          (p + 3) * (E + 2 * W + 4 * b + 10) + 20 := by nlinarith
      omega
    have hle2 : max (max (2 * W + 1) (2 * W + 1 + D + 1) + 1) (2 * W + 1 + D + 1) + 1 +
        (2 * W + 1) + 1 ≤ clipScalarExp p E W b := by
      unfold clipScalarExp
      have : 4 * W + D + 6 ≤ 3 * (E + 2 * W + 4 * b + 10) + 20 := by omega
      have h0 : 3 * (E + 2 * W + 4 * b + 10) + 20 ≤
          (p + 3) * (E + 2 * W + 4 * b + 10) + 20 := by nlinarith
      omega
    exact ⟨leafWidth_mono hvalW hle1, leafWidth_mono hslpW hle2⟩

theorem clipScalarWords_valid (b E p r_num r_den : ℕ) (v_w : Words)
    (hv : LeafWidth b E v_w) :
    Valid b (clipScalarWords (scale b) p r_num r_den v_w).1 ∧
    Valid b (clipScalarWords (scale b) p r_num r_den v_w).2 := by
  set W' := max (max r_num r_den) (p * p + 2) + 1
  have hW' : W' ≤ 2 ^ W' := Nat.lt_two_pow_self.le
  have hrW : SignedRatio.Fits ((r_num, 0), r_den) W' := by
    refine ⟨?_, ?_⟩
    · have : r_num ≤ 2 ^ W' := (show r_num ≤ W' by dsimp [W']; omega).trans hW'
      simpa [FixedGrid.magnitude] using this
    · exact (show r_den ≤ W' by dsimp [W']; omega).trans hW'
  have hpW : SignedRatio.Fits ((p * p, 0), 2) W' := by
    refine ⟨?_, ?_⟩
    · have : p * p ≤ 2 ^ W' := (show p * p ≤ W' by dsimp [W']; omega).trans hW'
      simpa [FixedGrid.magnitude] using this
    · exact (show 2 ≤ W' by dsimp [W']; omega).trans hW'
  have hw := clipScalarWords_width b E W' p r_num r_den v_w hv hrW hpW
  exact ⟨hw.1.1, hw.2.1⟩

private theorem clipScalarWords_rel_high (b p r_num r_den : ℕ) (hb : 1 ≤ b) (hp : 1 ≤ p)
    (hrn : 0 < r_num) (hrd : 0 < r_den) (t_w : Words) (ht_valid : Valid b t_w)
    (ht_gt : 1 < real b t_w) (hsmall : (p : ℝ) / (scale b : ℝ) ≤ 1 / 16) :
    let S := scale b
    let r : ℝ := (r_num : ℝ) / r_den
    let r_w := FloatWords.Ratio.sourceConvert (S, ((r_num, 0), r_den))
    let p_w := FloatWords.Ratio.sourceConvert (S, ((p, 0), 1))
    let d_w := subOneWords S t_w
    let coef_w := FloatWords.Ratio.sourceConvert (S, ((p * (p - 1), 0), 2))
    let lin := mulWords (S, p_w, d_w)
    let qlin := mulWords (S, coef_w, d_w)
    let quad := mulWords (S, qlin, d_w)
    let v1 := addWords (S, oneWord S, lin)
    let val := addWords (S, v1, quad)
    let g1 := addWords (S, p_w, qlin)
    let num_s := addWords (S, g1, qlin)
    let slope := divWords (S, num_s, r_w)
    |real b val - SmoothClip.clip p (real b t_w)| ≤
      16 * (p : ℝ) / (scale b : ℝ) * SmoothClip.clip p (real b t_w) ∧
    |real b slope - SmoothClip.first p (real b t_w) / r| ≤
      16 * (p : ℝ) / (scale b : ℝ) * (SmoothClip.first p (real b t_w) / r) := by
  set S := scale b
  set δ : ℝ := 1 / (scale b : ℝ)
  set r : ℝ := (r_num : ℝ) / r_den
  set r_w := FloatWords.Ratio.sourceConvert (S, ((r_num, 0), r_den))
  set p_w := FloatWords.Ratio.sourceConvert (S, ((p, 0), 1))
  set t_tilde := real b t_w
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hrn) (by exact_mod_cast hrd)
  have hp_real : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hδ0 : 0 ≤ δ := by dsimp [δ]; unfold scale; positivity
  have hδ_le : δ ≤ 1 / 16 := by
    have h2 : δ ≤ (p : ℝ) * δ := by nlinarith only [hp_real, hδ0]
    have h3 : (p : ℝ) * δ = (p : ℝ) / (scale b : ℝ) := by dsimp [δ]; ring
    linarith only [h2, h3, hsmall]
  have hr_model : SignedRatio.model ((r_num, 0), r_den) = r := by
    unfold SignedRatio.model FixedGrid.raw r; simp
  have hr_rep := FloatWords.Ratio.source_rep b ((r_num, 0), r_den) (by rw [hr_model]; exact hr_pos.le)
  rw [hr_model] at hr_rep
  obtain ⟨hr_lo, hr_hi⟩ := floatingRound_bounds b hr_pos.le
  rw [← hr_rep.2] at hr_lo hr_hi
  have hr_w_pos : 0 < real b r_w := by nlinarith only [hr_pos, hδ_le, hr_lo]
  have hp_model : SignedRatio.model ((p, 0), 1) = (p : ℝ) := by
    unfold SignedRatio.model FixedGrid.raw; simp
  have hp_rep := FloatWords.Ratio.source_rep b ((p, 0), 1) (by rw [hp_model]; positivity)
  rw [hp_model] at hp_rep
  obtain ⟨hp_lo, hp_hi⟩ := floatingRound_bounds b (show (0 : ℝ) ≤ p by positivity)
  rw [← hp_rep.2] at hp_lo hp_hi
  have ht_nn : 0 ≤ t_tilde := real_nonneg_of_words b t_w
  have ht_not_le : ¬ t_tilde ≤ 1 := not_le.mpr ht_gt
  have hclip_eq : SmoothClip.clip p t_tilde =
      1 + (p : ℝ) * (t_tilde - 1) + SmoothClip.coef p / 2 * (t_tilde - 1) ^ 2 := by
    simp [SmoothClip.clip, SmoothClip.splice, SmoothClip.top, ht_not_le]
  have hfirst_eq : SmoothClip.first p t_tilde =
      (p : ℝ) + SmoothClip.coef p * (t_tilde - 1) := by
    simp [SmoothClip.first, SmoothClip.splice, ht_not_le]
  set d_ex : ℝ := t_tilde - 1
  have hd_pos : 0 < d_ex := sub_pos.mpr ht_gt
  set d_w := subOneWords S t_w
  obtain ⟨hdV, hdLo, hdHi⟩ := subOneWords_spec b hb t_w ht_valid ht_gt
  set coef_w := FloatWords.Ratio.sourceConvert (S, ((p * (p - 1), 0), 2))
  have hc_model : SignedRatio.model ((p * (p - 1), 0), 2) = SmoothClip.coef p / 2 := by
    unfold SignedRatio.model FixedGrid.raw SmoothClip.coef; simp
  have hc_rep := FloatWords.Ratio.source_rep b ((p * (p - 1), 0), 2)
    (by rw [hc_model]; exact div_nonneg (SmoothClip.coef_nonneg p) (by norm_num))
  rw [hc_model] at hc_rep
  obtain ⟨hcLo, hcHi⟩ := floatingRound_bounds b
    (div_nonneg (SmoothClip.coef_nonneg p) (by norm_num : (0 : ℝ) ≤ 2))
  rw [← hc_rep.2] at hcLo hcHi
  set lin := mulWords (S, p_w, d_w)
  set qlin := mulWords (S, coef_w, d_w)
  set quad := mulWords (S, qlin, d_w)
  set v1 := addWords (S, oneWord S, lin)
  set val := addWords (S, v1, quad)
  set g1 := addWords (S, p_w, qlin)
  set num_s := addWords (S, g1, qlin)
  have hlinV : Valid b lin := (mul_correct b p_w d_w hp_rep.1 hdV).2
  have hqlinV : Valid b qlin := (mul_correct b coef_w d_w hc_rep.1 hdV).2
  have hquadV : Valid b quad := (mul_correct b qlin d_w hqlinV hdV).2
  have hv1V : Valid b v1 := (add_correct b (oneWord S) lin (oneWord_width b).1 hlinV).2
  have hg1V : Valid b g1 := (add_correct b p_w qlin hp_rep.1 hqlinV).2
  have hnsV : Valid b num_s := (add_correct b g1 qlin hg1V hqlinV).2
  have h1δ : 0 ≤ 1 - δ := by linarith only [hδ_le]
  have hlinB : (1 - 3 * δ) * ((p : ℝ) * d_ex) ≤ real b lin ∧
      real b lin ≤ (1 + δ) * ((p : ℝ) * d_ex) := by
    obtain ⟨ml, mh⟩ := mulWords_bounds b p_w d_w hp_rep.1 hdV
    have hlo1 : (1 - δ) * (p : ℝ) * ((1 - δ) * d_ex) ≤ real b p_w * real b d_w :=
      mul_le_mul hp_lo hdLo (mul_nonneg h1δ hd_pos.le) (real_nonneg_of_words b _)
    have hlo2 : (1 - 3 * δ) ≤ (1 - δ) ^ 3 := by
      have h1 : (1 - δ) ^ 3 - (1 - 3 * δ) = δ ^ 2 * (3 - δ) := by ring
      have h2 : 0 ≤ δ ^ 2 * (3 - δ) := mul_nonneg (sq_nonneg δ) (by linarith only [hδ_le])
      linarith only [h1, h2]
    have hhi1 : real b p_w * real b d_w ≤ (p : ℝ) * ((1 + δ) * d_ex) :=
      mul_le_mul hp_hi hdHi (real_nonneg_of_words b _) (by positivity)
    refine ⟨?_, ?_⟩
    · have hstep := (mul_le_mul_of_nonneg_left hlo1 h1δ).trans ml
      have hmul := mul_le_mul_of_nonneg_right hlo2 (show 0 ≤ (p : ℝ) * d_ex by positivity)
      have heq : (1 - δ) * ((1 - δ) * (p : ℝ) * ((1 - δ) * d_ex)) =
          (1 - δ) ^ 3 * ((p : ℝ) * d_ex) := by ring
      linarith only [hstep, hmul, heq]
    · have heq : (p : ℝ) * ((1 + δ) * d_ex) = (1 + δ) * ((p : ℝ) * d_ex) := by ring
      linarith only [mh, hhi1, heq]
  have hqlinB : (1 - 3 * δ) * (SmoothClip.coef p / 2 * d_ex) ≤ real b qlin ∧
      real b qlin ≤ (1 + δ) * (SmoothClip.coef p / 2 * d_ex) := by
    obtain ⟨ml, mh⟩ := mulWords_bounds b coef_w d_w hc_rep.1 hdV
    have hcd : 0 ≤ SmoothClip.coef p / 2 * d_ex :=
      mul_nonneg (div_nonneg (SmoothClip.coef_nonneg p) (by norm_num)) hd_pos.le
    have hlo1 : (1 - δ) * (SmoothClip.coef p / 2) * ((1 - δ) * d_ex) ≤
        real b coef_w * real b d_w :=
      mul_le_mul hcLo hdLo (mul_nonneg h1δ hd_pos.le) (real_nonneg_of_words b _)
    have hlo2 : (1 - 3 * δ) ≤ (1 - δ) ^ 3 := by
      have h1 : (1 - δ) ^ 3 - (1 - 3 * δ) = δ ^ 2 * (3 - δ) := by ring
      have h2 : 0 ≤ δ ^ 2 * (3 - δ) := mul_nonneg (sq_nonneg δ) (by linarith only [hδ_le])
      linarith only [h1, h2]
    have hhi1 : real b coef_w * real b d_w ≤ (SmoothClip.coef p / 2) * ((1 + δ) * d_ex) :=
      mul_le_mul hcHi hdHi (real_nonneg_of_words b _)
        (div_nonneg (SmoothClip.coef_nonneg p) (by norm_num))
    refine ⟨?_, ?_⟩
    · have hstep := (mul_le_mul_of_nonneg_left hlo1 h1δ).trans ml
      have hmul := mul_le_mul_of_nonneg_right hlo2 hcd
      have heq : (1 - δ) * ((1 - δ) * (SmoothClip.coef p / 2) * ((1 - δ) * d_ex)) =
          (1 - δ) ^ 3 * (SmoothClip.coef p / 2 * d_ex) := by ring
      linarith only [hstep, hmul, heq]
    · have heq : SmoothClip.coef p / 2 * ((1 + δ) * d_ex) =
          (1 + δ) * (SmoothClip.coef p / 2 * d_ex) := by ring
      linarith only [mh, hhi1, heq]
  have hquadB : (1 - 5 * δ) * (SmoothClip.coef p / 2 * d_ex ^ 2) ≤ real b quad ∧
      real b quad ≤ (1 + 3 * δ) * (SmoothClip.coef p / 2 * d_ex ^ 2) := by
    obtain ⟨ml, mh⟩ := mulWords_bounds b qlin d_w hqlinV hdV
    have hcd2 : 0 ≤ SmoothClip.coef p / 2 * d_ex ^ 2 :=
      mul_nonneg (div_nonneg (SmoothClip.coef_nonneg p) (by norm_num)) (sq_nonneg _)
    have hlo1 : (1 - 3 * δ) * (SmoothClip.coef p / 2 * d_ex) * ((1 - δ) * d_ex) ≤
        real b qlin * real b d_w :=
      mul_le_mul hqlinB.1 hdLo (mul_nonneg h1δ hd_pos.le) (real_nonneg_of_words b _)
    have hlo2 : (1 - 5 * δ) ≤ (1 - δ) * ((1 - 3 * δ) * (1 - δ)) := by
      have h1 : (1 - δ) * ((1 - 3 * δ) * (1 - δ)) - (1 - 5 * δ) =
          δ ^ 2 * (7 - 3 * δ) := by ring
      have h2 : 0 ≤ δ ^ 2 * (7 - 3 * δ) := mul_nonneg (sq_nonneg δ) (by linarith only [hδ_le])
      linarith only [h1, h2]
    have hhi1 : real b qlin * real b d_w ≤
        ((1 + δ) * (SmoothClip.coef p / 2 * d_ex)) * ((1 + δ) * d_ex) :=
      mul_le_mul hqlinB.2 hdHi (real_nonneg_of_words b _)
        (mul_nonneg (by linarith only [hδ0])
          (mul_nonneg (div_nonneg (SmoothClip.coef_nonneg p) (by norm_num)) hd_pos.le))
    have hhi2 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by
      have h1 : (1 + 3 * δ) - (1 + δ) ^ 2 = δ * (1 - δ) := by ring
      have h2 : 0 ≤ δ * (1 - δ) := mul_nonneg hδ0 h1δ
      linarith only [h1, h2]
    refine ⟨?_, ?_⟩
    · have hstep := (mul_le_mul_of_nonneg_left hlo1 h1δ).trans ml
      have hmul := mul_le_mul_of_nonneg_right hlo2 hcd2
      have heq : (1 - δ) * ((1 - 3 * δ) * (SmoothClip.coef p / 2 * d_ex) * ((1 - δ) * d_ex)) =
          (1 - δ) * ((1 - 3 * δ) * (1 - δ)) * (SmoothClip.coef p / 2 * d_ex ^ 2) := by ring
      linarith only [hstep, hmul, heq]
    · have hmul := mul_le_mul_of_nonneg_right hhi2 hcd2
      have heq : ((1 + δ) * (SmoothClip.coef p / 2 * d_ex)) * ((1 + δ) * d_ex) =
          (1 + δ) ^ 2 * (SmoothClip.coef p / 2 * d_ex ^ 2) := by ring
      linarith only [mh, hhi1, hmul, heq]
  have h16_6 : 6 * δ ≤ 16 * (p : ℝ) / (scale b : ℝ) := by
    have hpd : 16 * (p : ℝ) / (scale b : ℝ) = 16 * ((p : ℝ) * δ) := by dsimp [δ]; ring
    have h1 : δ ≤ (p : ℝ) * δ := by nlinarith only [hp_real, hδ0]
    linarith only [hpd, h1, hδ0]
  have h16_9 : 9 * δ ≤ 16 * (p : ℝ) / (scale b : ℝ) := by
    have hpd : 16 * (p : ℝ) / (scale b : ℝ) = 16 * ((p : ℝ) * δ) := by dsimp [δ]; ring
    have h1 : δ ≤ (p : ℝ) * δ := by nlinarith only [hp_real, hδ0]
    linarith only [hpd, h1, hδ0]
  -- Value accuracy
  have hval_acc : |real b val - SmoothClip.clip p t_tilde| ≤
      16 * (p : ℝ) / (scale b : ℝ) * SmoothClip.clip p t_tilde := by
    obtain ⟨v1l, v1h⟩ := addWords_bounds b (oneWord S) lin (oneWord_width b).1 hlinV
    obtain ⟨vl, vh⟩ := addWords_bounds b v1 quad hv1V hquadV
    rw [oneWord_real] at v1l v1h
    have h1l : (1 - 4 * δ) * (1 + (p : ℝ) * d_ex) ≤ real b v1 := by
      have hsum : (1 - 3 * δ) * (1 + (p : ℝ) * d_ex) ≤ 1 + real b lin := by
        linarith only [hlinB.1, hδ0]
      have hmul := (mul_le_mul_of_nonneg_left hsum h1δ).trans v1l
      have hc : (1 - 4 * δ) ≤ (1 - δ) * (1 - 3 * δ) := by
        have h1 : (1 - δ) * (1 - 3 * δ) - (1 - 4 * δ) = 3 * δ ^ 2 := by ring
        linarith only [h1, sq_nonneg δ]
      have hmul2 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 + (p : ℝ) * d_ex by positivity)
      have heq : (1 - δ) * ((1 - 3 * δ) * (1 + (p : ℝ) * d_ex)) =
          (1 - δ) * (1 - 3 * δ) * (1 + (p : ℝ) * d_ex) := by ring
      linarith only [hmul, hmul2, heq]
    have h1h : real b v1 ≤ (1 + δ) * (1 + (p : ℝ) * d_ex) := by
      linarith only [v1h, hlinB.2, hδ0]
    have hcl : (1 - 6 * δ) * SmoothClip.clip p t_tilde ≤ real b val := by
      rw [hclip_eq]
      have hnn1 : 0 ≤ 1 + (p : ℝ) * d_ex := by positivity
      have hsum : (1 - 5 * δ) * (1 + (p : ℝ) * d_ex + SmoothClip.coef p / 2 * d_ex ^ 2) ≤
          real b v1 + real b quad := by
        have hdrop : (1 - 5 * δ) * (1 + (p : ℝ) * d_ex) ≤ (1 - 4 * δ) * (1 + (p : ℝ) * d_ex) :=
          mul_le_mul_of_nonneg_right (by linarith only [hδ0]) hnn1
        linarith only [h1l, hquadB.1, hdrop]
      have hmul := (mul_le_mul_of_nonneg_left hsum h1δ).trans vl
      have hc : (1 - 6 * δ) ≤ (1 - δ) * (1 - 5 * δ) := by
        have h1 : (1 - δ) * (1 - 5 * δ) - (1 - 6 * δ) = 5 * δ ^ 2 := by ring
        linarith only [h1, sq_nonneg δ]
      have hnn : 0 ≤ 1 + (p : ℝ) * d_ex + SmoothClip.coef p / 2 * d_ex ^ 2 := by
        have := SmoothClip.coef_nonneg p; positivity
      have hmul2 := mul_le_mul_of_nonneg_right hc hnn
      have heq : (1 - δ) * ((1 - 5 * δ) * (1 + (p : ℝ) * d_ex + SmoothClip.coef p / 2 * d_ex ^ 2)) =
          (1 - δ) * (1 - 5 * δ) * (1 + (p : ℝ) * d_ex + SmoothClip.coef p / 2 * d_ex ^ 2) := by ring
      linarith only [hmul, hmul2, heq]
    have hch : real b val ≤ (1 + 3 * δ) * SmoothClip.clip p t_tilde := by
      rw [hclip_eq]
      have hnn1 : 0 ≤ 1 + (p : ℝ) * d_ex := by positivity
      have hup : (1 + δ) * (1 + (p : ℝ) * d_ex) ≤ (1 + 3 * δ) * (1 + (p : ℝ) * d_ex) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ0]) hnn1
      linarith only [vh, h1h, hquadB.2, hup]
    have hcn : 0 ≤ SmoothClip.clip p t_tilde := SmoothClip.nonneg p ht_nn
    rw [abs_le]
    constructor <;> nlinarith only [hcl, hch, hcn, h16_6, hδ0]
  -- Slope accuracy
  have hslp_acc : |real b (divWords (S, num_s, r_w)) - SmoothClip.first p t_tilde / r| ≤
      16 * (p : ℝ) / (scale b : ℝ) * (SmoothClip.first p t_tilde / r) := by
    obtain ⟨g1l, g1h⟩ := addWords_bounds b p_w qlin hp_rep.1 hqlinV
    obtain ⟨nsl, nsh⟩ := addWords_bounds b g1 qlin hg1V hqlinV
    have hcd : 0 ≤ SmoothClip.coef p / 2 * d_ex :=
      mul_nonneg (div_nonneg (SmoothClip.coef_nonneg p) (by norm_num)) hd_pos.le
    have hg1_lo : (1 - 4 * δ) * ((p : ℝ) + SmoothClip.coef p / 2 * d_ex) ≤ real b g1 := by
      have hdrop : (1 - 3 * δ) * (p : ℝ) ≤ (1 - δ) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ0]) (by positivity)
      have hsum : (1 - 3 * δ) * ((p : ℝ) + SmoothClip.coef p / 2 * d_ex) ≤
          real b p_w + real b qlin := by linarith only [hp_lo, hqlinB.1, hdrop]
      have hmul := (mul_le_mul_of_nonneg_left hsum h1δ).trans g1l
      have hc : (1 - 4 * δ) ≤ (1 - δ) * (1 - 3 * δ) := by
        have h1 : (1 - δ) * (1 - 3 * δ) - (1 - 4 * δ) = 3 * δ ^ 2 := by ring
        linarith only [h1, sq_nonneg δ]
      have hnn : 0 ≤ (p : ℝ) + SmoothClip.coef p / 2 * d_ex := by linarith only [hp_real, hcd]
      have hmul2 := mul_le_mul_of_nonneg_right hc hnn
      have heq : (1 - δ) * ((1 - 3 * δ) * ((p : ℝ) + SmoothClip.coef p / 2 * d_ex)) =
          (1 - δ) * (1 - 3 * δ) * ((p : ℝ) + SmoothClip.coef p / 2 * d_ex) := by ring
      linarith only [hmul, hmul2, heq]
    have hg1_hi : real b g1 ≤ (1 + δ) * ((p : ℝ) + SmoothClip.coef p / 2 * d_ex) := by
      have hup : (p : ℝ) ≤ (1 + δ) * (p : ℝ) := by nlinarith only [hp_real, hδ0]
      linarith only [g1h, hp_hi, hqlinB.2, hup]
    have hns_lo : (1 - 5 * δ) * SmoothClip.first p t_tilde ≤ real b num_s := by
      rw [hfirst_eq]
      have hdrop : (1 - 4 * δ) * (SmoothClip.coef p / 2 * d_ex) ≤
          (1 - 3 * δ) * (SmoothClip.coef p / 2 * d_ex) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ0]) hcd
      have hsum : (1 - 4 * δ) * ((p : ℝ) + SmoothClip.coef p * d_ex) ≤
          real b g1 + real b qlin := by linarith only [hg1_lo, hqlinB.1, hdrop]
      have hmul := (mul_le_mul_of_nonneg_left hsum h1δ).trans nsl
      have hc : (1 - 5 * δ) ≤ (1 - δ) * (1 - 4 * δ) := by
        have h1 : (1 - δ) * (1 - 4 * δ) - (1 - 5 * δ) = 4 * δ ^ 2 := by ring
        linarith only [h1, sq_nonneg δ]
      have hnn : 0 ≤ (p : ℝ) + SmoothClip.coef p * d_ex := by linarith only [hp_real, hcd]
      have hmul2 := mul_le_mul_of_nonneg_right hc hnn
      have heq : (1 - δ) * ((1 - 4 * δ) * ((p : ℝ) + SmoothClip.coef p * d_ex)) =
          (1 - δ) * (1 - 4 * δ) * ((p : ℝ) + SmoothClip.coef p * d_ex) := by ring
      linarith only [hmul, hmul2, heq]
    have hns_hi : real b num_s ≤ (1 + 5 * δ) * SmoothClip.first p t_tilde := by
      rw [hfirst_eq]
      have hnn : 0 ≤ (p : ℝ) + SmoothClip.coef p * d_ex := by linarith only [hp_real, hcd]
      have hup : (1 + δ) * ((p : ℝ) + SmoothClip.coef p * d_ex) ≤
          (1 + 5 * δ) * ((p : ℝ) + SmoothClip.coef p * d_ex) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ0]) hnn
      linarith only [nsh, hg1_hi, hqlinB.2, hup]
    obtain ⟨hdlo, hdhi⟩ := divWords_bounds b num_s r_w hnsV hr_rep.1
    set ex := SmoothClip.first p t_tilde
    have hex : 0 ≤ ex := SmoothClip.first_nonneg p ht_nn
    have hlow : (1 - 5 * δ - δ) * (ex / r) ≤ real b (divWords (S, num_s, r_w)) := by
      have h1 : (1 - 5 * δ) * ex / r ≤ real b num_s / real b r_w := by
        calc (1 - 5 * δ) * ex / r ≤ real b num_s / r := div_le_div_of_nonneg_right hns_lo hr_pos.le
          _ ≤ real b num_s / real b r_w :=
            div_le_div_of_nonneg_left (real_nonneg_of_words b _) hr_w_pos hr_hi
      have h2 := (mul_le_mul_of_nonneg_left h1 h1δ).trans hdlo
      have h3 : (1 - 5 * δ - δ) * (ex / r) ≤ (1 - δ) * ((1 - 5 * δ) * ex / r) := by
        have hid : (1 - δ) * ((1 - 5 * δ) * ex / r) - (1 - 5 * δ - δ) * (ex / r) =
            5 * δ ^ 2 * (ex / r) := by ring
        have hnn : 0 ≤ 5 * δ ^ 2 * (ex / r) := mul_nonneg (by positivity) (div_nonneg hex hr_pos.le)
        linarith only [hid, hnn]
      exact h3.trans h2
    have hup : real b (divWords (S, num_s, r_w)) ≤ (1 + 9 * δ) * (ex / r) := by
      have h1 : real b num_s / real b r_w ≤ (1 + 5 * δ) * ex / ((1 - δ) * r) := by
        calc real b num_s / real b r_w ≤ (1 + 5 * δ) * ex / real b r_w :=
              div_le_div_of_nonneg_right hns_hi hr_w_pos.le
          _ ≤ (1 + 5 * δ) * ex / ((1 - δ) * r) :=
            div_le_div_of_nonneg_left (mul_nonneg (by linarith only [hδ0]) hex)
              (mul_pos (by linarith only [hδ_le]) hr_pos) hr_lo
      have h2 : (1 + 5 * δ) / (1 - δ) ≤ 1 + 9 * δ := by
        rw [div_le_iff₀ (by linarith only [hδ_le])]
        have hid : (1 + 9 * δ) * (1 - δ) - (1 + 5 * δ) = δ * (3 - 9 * δ) := by ring
        have hnn : 0 ≤ δ * (3 - 9 * δ) := mul_nonneg hδ0 (by linarith only [hδ_le])
        linarith only [hid, hnn]
      have h3 : (1 + 5 * δ) * ex / ((1 - δ) * r) = ((1 + 5 * δ) / (1 - δ)) * (ex / r) :=
        mul_div_mul_comm _ _ _ _
      exact hdhi.trans ((h3 ▸ h1).trans (mul_le_mul_of_nonneg_right h2 (div_nonneg hex hr_pos.le)))
    have hnn : 0 ≤ ex / r := div_nonneg hex hr_pos.le
    rw [abs_le]
    constructor <;> nlinarith only [hlow, hup, hnn, h16_9, hδ0]
  exact ⟨hval_acc, hslp_acc⟩

/-- Relative accuracy of `clipScalarWords` relative to `SmoothClip.clip p t_tilde` and
`SmoothClip.first p t_tilde / r`, where `t_tilde = real b (divWords (scale b, v_w, r_w))`. -/
theorem clipScalarWords_rel (b E p r_num r_den : ℕ) (hb : 1 ≤ b) (hp : 1 ≤ p)
    (hrn : 0 < r_num) (hrd : 0 < r_den) (v_w : Words) (hv : LeafWidth b E v_w)
    (hsmall : (p : ℝ) / (scale b : ℝ) ≤ 1 / 16) :
    let S := scale b
    let r : ℝ := (r_num : ℝ) / r_den
    let r_w := FloatWords.Ratio.sourceConvert (S, ((r_num, 0), r_den))
    let t_w := divWords (S, v_w, r_w)
    let t_tilde := real b t_w
    let out := clipScalarWords S p r_num r_den v_w
    |real b out.1 - SmoothClip.clip p t_tilde| ≤
      16 * (p : ℝ) / (scale b : ℝ) * SmoothClip.clip p t_tilde ∧
    |real b out.2 - SmoothClip.first p t_tilde / r| ≤
      16 * (p : ℝ) / (scale b : ℝ) * (SmoothClip.first p t_tilde / r) := by
  set S := scale b
  set δ : ℝ := 1 / (scale b : ℝ)
  set r : ℝ := (r_num : ℝ) / r_den
  set r_w := FloatWords.Ratio.sourceConvert (S, ((r_num, 0), r_den))
  set p_w := FloatWords.Ratio.sourceConvert (S, ((p, 0), 1))
  set t_w := divWords (S, v_w, r_w)
  set t_tilde := real b t_w
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hrn) (by exact_mod_cast hrd)
  have hp_real : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hδ0 : 0 ≤ δ := by dsimp [δ]; unfold scale; positivity
  have hδ_le : δ ≤ 1 / 16 := by
    have : δ = 1 * δ := (one_mul _).symm
    have h2 : 1 * δ ≤ (p : ℝ) * δ := mul_le_mul_of_nonneg_right hp_real hδ0
    have h3 : (p : ℝ) * δ = (p : ℝ) / (scale b : ℝ) := by dsimp [δ]; ring
    linarith
  have hpδ : (p : ℝ) * δ ≤ 1 / 16 := by
    have : (p : ℝ) * δ = (p : ℝ) / (scale b : ℝ) := by dsimp [δ]; ring
    linarith
  have hr_model : SignedRatio.model ((r_num, 0), r_den) = r := by
    unfold SignedRatio.model FixedGrid.raw r; simp
  have hr_rep := FloatWords.Ratio.source_rep b ((r_num, 0), r_den) (by rw [hr_model]; exact hr_pos.le)
  rw [hr_model] at hr_rep
  obtain ⟨hr_lo, hr_hi⟩ := floatingRound_bounds b hr_pos.le
  rw [← hr_rep.2] at hr_lo hr_hi
  have hr_w_pos : 0 < real b r_w := by nlinarith only [hr_pos, hδ_le, hr_lo]
  have hp_model : SignedRatio.model ((p, 0), 1) = (p : ℝ) := by
    unfold SignedRatio.model FixedGrid.raw; simp
  have hp_rep := FloatWords.Ratio.source_rep b ((p, 0), 1) (by rw [hp_model]; positivity)
  rw [hp_model] at hp_rep
  obtain ⟨hp_lo, hp_hi⟩ := floatingRound_bounds b (show (0 : ℝ) ≤ p by positivity)
  rw [← hp_rep.2] at hp_lo hp_hi
  have ht_valid : Valid b t_w := (div_correct b v_w r_w hv.1 hr_rep.1).2
  have ht_nn : 0 ≤ t_tilde := real_nonneg_of_words b t_w
  -- Helper: dividing a nonnegative float `num_w` by `r_w`
  have hdiv_r : ∀ (num_w : Words) (exact_num η_n : ℝ),
      Valid b num_w → 0 ≤ exact_num → 0 ≤ η_n → η_n ≤ 1 / 2 →
      (1 - η_n) * exact_num ≤ real b num_w →
      real b num_w ≤ (1 + η_n) * exact_num →
      |real b (divWords (S, num_w, r_w)) - exact_num / r| ≤
        (η_n + 4 * δ) * (exact_num / r) := by
    intro num_w ex η_n hnv hex hη0 hη1 hlo hhi
    obtain ⟨hdlo, hdhi⟩ := divWords_bounds b num_w r_w hnv hr_rep.1
    have hlow : (1 - η_n - δ) * (ex / r) ≤ real b (divWords (S, num_w, r_w)) := by
      have h1 : (1 - η_n) * ex / r ≤ real b num_w / real b r_w := by
        calc (1 - η_n) * ex / r ≤ real b num_w / r := div_le_div_of_nonneg_right hlo hr_pos.le
          _ ≤ real b num_w / real b r_w :=
            div_le_div_of_nonneg_left (real_nonneg_of_words b _) hr_w_pos hr_hi
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - δ)
      have h3 : (1 - η_n - δ) * (ex / r) ≤ (1 - δ) * ((1 - η_n) * ex / r) := by
        have : (1 - δ) * ((1 - η_n) * ex / r) - (1 - η_n - δ) * (ex / r) =
            δ * η_n * (ex / r) := by ring
        have hnn : 0 ≤ δ * η_n * (ex / r) := by positivity
        linarith
      exact (h3.trans h2).trans hdlo
    have hup : real b (divWords (S, num_w, r_w)) ≤ (1 + η_n + 4 * δ) * (ex / r) := by
      have h1 : real b num_w / real b r_w ≤ (1 + η_n) * ex / ((1 - δ) * r) := by
        calc real b num_w / real b r_w ≤ (1 + η_n) * ex / real b r_w :=
              div_le_div_of_nonneg_right hhi hr_w_pos.le
          _ ≤ (1 + η_n) * ex / ((1 - δ) * r) :=
            div_le_div_of_nonneg_left (by positivity) (by nlinarith) hr_lo
      have h2 : (1 + η_n) / (1 - δ) ≤ 1 + η_n + 4 * δ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith only [hδ0, hδ_le, hη0, hη1]
      have h3 : (1 + η_n) * ex / ((1 - δ) * r) = ((1 + η_n) / (1 - δ)) * (ex / r) :=
        mul_div_mul_comm _ _ _ _
      calc real b (divWords (S, num_w, r_w))
          ≤ real b num_w / real b r_w := hdhi
        _ ≤ ((1 + η_n) / (1 - δ)) * (ex / r) := h3 ▸ h1
        _ ≤ (1 + η_n + 4 * δ) * (ex / r) :=
          mul_le_mul_of_nonneg_right h2 (div_nonneg hex hr_pos.le)
    rw [abs_le]
    have hnn : 0 ≤ ex / r := div_nonneg hex hr_pos.le
    constructor <;> nlinarith only [hlow, hup, hnn, hδ0]
  -- Now split on `isLeOne S t_w`
  dsimp only [clipScalarWords]
  by_cases hle : isLeOne S t_w = true
  · rw [if_pos hle]
    have ht_le : t_tilde ≤ 1 := (isLeOne_iff b t_w ht_valid).mp hle
    have hclip_eq : SmoothClip.clip p t_tilde = t_tilde ^ p := by
      simp [SmoothClip.clip, SmoothClip.splice, ht_le]
    have hfirst_eq : SmoothClip.first p t_tilde = (p : ℝ) * t_tilde ^ (p - 1) := by
      simp [SmoothClip.first, SmoothClip.splice, ht_le]
    -- Need LeafWidth for t_w to call powWords_spec
    have htW : LeafWidth b (E + (FixedGrid.magnitude r_w.1) + 1) t_w := by
      have hrFit : SignedRatio.Fits ((r_num, 0), r_den) (max r_num r_den + 1) := by
        refine ⟨?_, ?_⟩
        · have : r_num ≤ 2 ^ (max r_num r_den + 1) :=
            (le_max_left r_num r_den).trans (Nat.lt_two_pow_self.le.trans
              (Nat.pow_le_pow_right (by decide) (by omega)))
          simpa [FixedGrid.magnitude] using this
        · exact (le_max_right r_num r_den).trans (Nat.lt_two_pow_self.le.trans
            (Nat.pow_le_pow_right (by decide) (by omega)))
      have hrW0 := FloatWords.Ratio.source_width b (max r_num r_den + 1) _ hrFit
      have hrW' : LeafWidth b (FixedGrid.magnitude r_w.1) r_w :=
        ⟨hr_rep.1, hrW0.2.1, hrW0.2.2.1, le_rfl⟩
      exact div_leafWidth b _ _ _ _ hv hrW'
    obtain ⟨hpm1W, hpm1Lo, hpm1Hi⟩ := powWords_spec b _ t_w htW (p - 1)
    set pm1 := powWords S t_w (p - 1)
    obtain ⟨hvalLo, hvalHi⟩ := mulWords_bounds b pm1 t_w hpm1W.1 ht_valid
    obtain ⟨hnsLo, hnsHi⟩ := mulWords_bounds b p_w pm1 hp_rep.1 hpm1W.1
    have hpm1_lo' : (1 - 2 * (p : ℝ) * δ) * t_tilde ^ (p - 1) ≤ real b pm1 := by
      have h1 : (p - 1 : ℕ) ≤ p := Nat.sub_le p 1
      have h2 : (1 - 2 * (p : ℝ) * δ) ≤ 1 - 2 * ((p - 1 : ℕ) : ℝ) / (scale b : ℝ) := by
        have h3 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
        have h4 : 2 * ((p - 1 : ℕ) : ℝ) / (scale b : ℝ) = 2 * ((p - 1 : ℕ) : ℝ) * δ := by
          dsimp [δ]; ring
        nlinarith only [h3, h4, hδ0]
      exact (mul_le_mul_of_nonneg_right h2 (pow_nonneg ht_nn _)).trans hpm1Lo
    have hpow_eq : t_tilde ^ (p - 1) * t_tilde = t_tilde ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    -- Value accuracy
    have hval_acc : |real b (mulWords (S, pm1, t_w)) - SmoothClip.clip p t_tilde| ≤
        16 * (p : ℝ) / (scale b : ℝ) * SmoothClip.clip p t_tilde := by
      rw [hclip_eq, abs_le]
      have h1 : (1 - 3 * (p : ℝ) * δ) * t_tilde ^ p ≤ real b (mulWords (S, pm1, t_w)) := by
        have ha : (1 - 2 * (p : ℝ) * δ) * t_tilde ^ p ≤ real b pm1 * t_tilde := by
          rw [← hpow_eq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpm1_lo' ht_nn
        have hb' := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1 - δ)
        have hc : (1 - 3 * (p : ℝ) * δ) * t_tilde ^ p ≤
            (1 - δ) * ((1 - 2 * (p : ℝ) * δ) * t_tilde ^ p) := by
          have : (1 - δ) * ((1 - 2 * (p : ℝ) * δ) * t_tilde ^ p) -
              (1 - 3 * (p : ℝ) * δ) * t_tilde ^ p =
              ((p : ℝ) * δ - δ + 2 * (p : ℝ) * δ ^ 2) * t_tilde ^ p := by ring
          have hnn : 0 ≤ ((p : ℝ) * δ - δ + 2 * (p : ℝ) * δ ^ 2) * t_tilde ^ p := by
            have : δ ≤ (p : ℝ) * δ := by nlinarith only [hp_real, hδ0]
            have : 0 ≤ 2 * (p : ℝ) * δ ^ 2 := by positivity
            exact mul_nonneg (by linarith) (pow_nonneg ht_nn p)
          linarith
        exact (hc.trans hb').trans hvalLo
      have h2 : real b (mulWords (S, pm1, t_w)) ≤ t_tilde ^ p := by
        calc real b (mulWords (S, pm1, t_w)) ≤ real b pm1 * t_tilde := hvalHi
          _ ≤ t_tilde ^ (p - 1) * t_tilde := mul_le_mul_of_nonneg_right hpm1Hi ht_nn
          _ = t_tilde ^ p := hpow_eq
      have htp : 0 ≤ t_tilde ^ p := pow_nonneg ht_nn p
      have h16 : 3 * (p : ℝ) * δ ≤ 16 * (p : ℝ) / (scale b : ℝ) := by
        have hpd : 16 * (p : ℝ) / (scale b : ℝ) = 16 * ((p : ℝ) * δ) := by dsimp [δ]; ring
        have hnn : 0 ≤ (p : ℝ) * δ := by positivity
        linarith
      have h16_nn : 0 ≤ 16 * (p : ℝ) / (scale b : ℝ) := by positivity
      constructor
      · nlinarith only [h1, htp, h16]
      · nlinarith only [h2, htp, h16_nn]
    -- Slope accuracy
    have hslp_acc : |real b (divWords (S, mulWords (S, p_w, pm1), r_w)) -
        SmoothClip.first p t_tilde / r| ≤
        16 * (p : ℝ) / (scale b : ℝ) * (SmoothClip.first p t_tilde / r) := by
      rw [hfirst_eq]
      have hns_lo' : (1 - 4 * (p : ℝ) * δ) * ((p : ℝ) * t_tilde ^ (p - 1)) ≤
          real b (mulWords (S, p_w, pm1)) := by
        have ha : (1 - δ) * (p : ℝ) * ((1 - 2 * (p : ℝ) * δ) * t_tilde ^ (p - 1)) ≤
            real b p_w * real b pm1 :=
          mul_le_mul hp_lo hpm1_lo'
            (mul_nonneg (by linarith) (pow_nonneg ht_nn (p - 1)))
            (real_nonneg_of_words b _)
        have hb' := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1 - δ)
        have hc : (1 - 4 * (p : ℝ) * δ) ≤ (1 - δ) * ((1 - δ) * (1 - 2 * (p : ℝ) * δ)) := by
          have hid : (1 - δ) * ((1 - δ) * (1 - 2 * (p : ℝ) * δ)) - (1 - 4 * (p : ℝ) * δ) =
              2 * ((p : ℝ) - 1) * δ + δ ^ 2 + 4 * (p : ℝ) * δ ^ 2 - 2 * (p : ℝ) * δ ^ 3 := by ring
          have h1 : 0 ≤ 2 * ((p : ℝ) - 1) * δ := mul_nonneg (by linarith) hδ0
          have h2 : 2 * (p : ℝ) * δ ^ 3 ≤ 4 * (p : ℝ) * δ ^ 2 := by
            have hstep : 2 * (p : ℝ) * δ ^ 2 * δ ≤ 2 * (p : ℝ) * δ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h3 : 2 * (p : ℝ) * δ ^ 3 = 2 * (p : ℝ) * δ ^ 2 * δ := by ring
            have h4 : 0 ≤ 2 * (p : ℝ) * δ ^ 2 := by positivity
            linarith
          have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
          linarith
        have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ (p : ℝ) * t_tilde ^ (p - 1) by positivity)
        calc (1 - 4 * (p : ℝ) * δ) * ((p : ℝ) * t_tilde ^ (p - 1))
            ≤ (1 - δ) * ((1 - δ) * (1 - 2 * (p : ℝ) * δ)) * ((p : ℝ) * t_tilde ^ (p - 1)) := hmul
          _ = (1 - δ) * ((1 - δ) * (p : ℝ) * ((1 - 2 * (p : ℝ) * δ) * t_tilde ^ (p - 1))) := by ring
          _ ≤ (1 - δ) * (real b p_w * real b pm1) := hb'
          _ ≤ real b (mulWords (S, p_w, pm1)) := hnsLo
      have hns_hi' : real b (mulWords (S, p_w, pm1)) ≤
          (1 + 4 * (p : ℝ) * δ) * ((p : ℝ) * t_tilde ^ (p - 1)) := by
        have h1 : real b p_w * real b pm1 ≤ (p : ℝ) * t_tilde ^ (p - 1) :=
          mul_le_mul hp_hi hpm1Hi (real_nonneg_of_words b _) (by positivity)
        have hnn : 0 ≤ 4 * (p : ℝ) * δ * ((p : ℝ) * t_tilde ^ (p - 1)) := by positivity
        linarith
      have hdiv := hdiv_r (mulWords (S, p_w, pm1)) ((p : ℝ) * t_tilde ^ (p - 1))
        (4 * (p : ℝ) * δ) (mul_correct b p_w pm1 hp_rep.1 hpm1W.1).2 (by positivity)
        (by positivity) (by linarith) hns_lo' hns_hi'
      have hcoef : 4 * (p : ℝ) * δ + 4 * δ ≤ 16 * (p : ℝ) / (scale b : ℝ) := by
        have hpd : 16 * (p : ℝ) / (scale b : ℝ) = 16 * ((p : ℝ) * δ) := by dsimp [δ]; ring
        have h1 : δ ≤ (p : ℝ) * δ := by nlinarith only [hp_real, hδ0]
        have hnn : 0 ≤ (p : ℝ) * δ := by positivity
        linarith
      exact hdiv.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
    exact ⟨hval_acc, hslp_acc⟩
  · -- Upper branch: `1 < t_tilde`
    rw [if_neg hle]
    have ht_gt : 1 < t_tilde := by
      by_contra! h
      exact hle ((isLeOne_iff b t_w ht_valid).mpr h)
    exact clipScalarWords_rel_high b p r_num r_den hb hp hrn hrd t_w ht_valid ht_gt hsmall

/-! ## 6. Global sensitivity of `SmoothClip.clip` and `SmoothClip.first` -/

theorem mul_first_le_mul_clip (p : ℕ) (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    t * SmoothClip.first p t ≤ (p : ℝ) * SmoothClip.clip p t := by
  unfold SmoothClip.first SmoothClip.clip SmoothClip.splice
  split
  · have hpow : t * t ^ (p - 1) = t ^ p := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp]
    dsimp only
    calc t * ((p : ℝ) * t ^ (p - 1)) = (p : ℝ) * (t * t ^ (p - 1)) := by ring
      _ = (p : ℝ) * t ^ p := by rw [hpow]
      _ ≤ (p : ℝ) * t ^ p := le_rfl
  · next hgt =>
    have hs : 0 ≤ t - 1 := by linarith [not_le.mp hgt]
    unfold SmoothClip.top
    have hdiff : (p : ℝ) * (1 + (p : ℝ) * (t - 1) + SmoothClip.coef p / 2 * (t - 1) ^ 2) -
        t * ((p : ℝ) + SmoothClip.coef p * (t - 1)) =
        SmoothClip.coef p * ((p : ℝ) / 2 - 1) * (t - 1) ^ 2 := by
      rw [SmoothClip.coef_eq]; ring
    have hnn : 0 ≤ SmoothClip.coef p * ((p : ℝ) / 2 - 1) * (t - 1) ^ 2 := by
      rcases eq_or_lt_of_le hp with rfl | h2
      · simp [SmoothClip.coef]
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast h2
        exact mul_nonneg (mul_nonneg (SmoothClip.coef_nonneg p) (by linarith)) (sq_nonneg _)
    linarith

theorem mul_second_le_mul_first (p : ℕ) (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    t * SmoothClip.second p t ≤ ((p - 1 : ℕ) : ℝ) * SmoothClip.first p t := by
  unfold SmoothClip.second SmoothClip.first SmoothClip.splice
  split
  · rcases eq_or_lt_of_le hp with rfl | h2
    · simp [SmoothClip.coef]
    · have hpow : t * t ^ (p - 2) = t ^ (p - 1) := by
        rw [mul_comm, ← pow_succ]; congr 1; omega
      unfold SmoothClip.coef
      dsimp only
      calc t * ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * t ^ (p - 2))
          = ((p - 1 : ℕ) : ℝ) * ((p : ℝ) * (t * t ^ (p - 2))) := by ring
        _ = ((p - 1 : ℕ) : ℝ) * ((p : ℝ) * t ^ (p - 1)) := by rw [hpow]
        _ ≤ ((p - 1 : ℕ) : ℝ) * ((p : ℝ) * t ^ (p - 1)) := le_rfl
  · next hgt =>
    have hs : 0 ≤ t - 1 := by linarith [not_le.mp hgt]
    rcases eq_or_lt_of_le hp with rfl | h2
    · simp [SmoothClip.coef]
    · have hp1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        have : 1 ≤ p - 1 := by omega
        exact_mod_cast this
      have hdiff : ((p - 1 : ℕ) : ℝ) * ((p : ℝ) + SmoothClip.coef p * (t - 1)) -
          t * SmoothClip.coef p =
          SmoothClip.coef p * (((p - 1 : ℕ) : ℝ) - 1) * (t - 1) := by
        unfold SmoothClip.coef; ring
      have hnn : 0 ≤ SmoothClip.coef p * (((p - 1 : ℕ) : ℝ) - 1) * (t - 1) :=
        mul_nonneg (mul_nonneg (SmoothClip.coef_nonneg p) (by linarith)) hs
      linarith

theorem clip_ratio_le (p : ℕ) (hp : 1 ≤ p) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    SmoothClip.clip p v ≤ (v / u) ^ p * SmoothClip.clip p u := by
  let g : ℝ → ℝ := fun x => SmoothClip.clip p x / x ^ p
  have hg_antitone : AntitoneOn g (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact ((SmoothClip.contDiff_clip p).continuous.continuousOn).div
        (continuous_pow p).continuousOn (fun x hx => pow_ne_zero p (Set.mem_Ioi.mp hx).ne')
    · intro x hx
      have hxp : 0 < x := by simpa using hx
      exact ((SmoothClip.hasDerivAt_clip p x).div (hasDerivAt_pow p x)
        (pow_ne_zero p hxp.ne')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxp : 0 < x := by simpa using hx
      have hd := (SmoothClip.hasDerivAt_clip p x).div (hasDerivAt_pow p x)
        (pow_ne_zero p hxp.ne')
      change deriv (SmoothClip.clip p / fun x => x ^ p) x ≤ 0
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hpow : x ^ p = x * x ^ (p - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp]
      have hnum : SmoothClip.first p x * x ^ p -
          SmoothClip.clip p x * ((p : ℝ) * x ^ (p - 1)) =
          (x * SmoothClip.first p x - (p : ℝ) * SmoothClip.clip p x) * x ^ (p - 1) := by
        rw [hpow]; ring
      rw [hnum]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_first_le_mul_clip p hp hxp.le])
        (pow_nonneg hxp.le _)
  have hle : g v ≤ g u := hg_antitone (Set.mem_Ioi.mpr hu) (Set.mem_Ioi.mpr (hu.trans_le huv)) huv
  have hv_pos : 0 < v := hu.trans_le huv
  have h1 := (div_le_iff₀ (pow_pos hv_pos p)).mp hle
  calc SmoothClip.clip p v ≤ SmoothClip.clip p u / u ^ p * v ^ p := h1
    _ = (v / u) ^ p * SmoothClip.clip p u := by rw [div_pow]; ring

theorem first_ratio_le (p : ℕ) (hp : 1 ≤ p) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    SmoothClip.first p v ≤ (v / u) ^ (p - 1) * SmoothClip.first p u := by
  let g : ℝ → ℝ := fun x => SmoothClip.first p x / x ^ (p - 1)
  have hg_antitone : AntitoneOn g (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · have hcont : Continuous (SmoothClip.first p) :=
        (SmoothClip.hasDerivAt_first p · |>.continuousAt) |> continuous_iff_continuousAt.mpr
      exact hcont.continuousOn.div (continuous_pow (p - 1)).continuousOn
        (fun x hx => pow_ne_zero (p - 1) (Set.mem_Ioi.mp hx).ne')
    · intro x hx
      have hxp : 0 < x := by simpa using hx
      exact ((SmoothClip.hasDerivAt_first p x).div (hasDerivAt_pow (p - 1) x)
        (pow_ne_zero (p - 1) hxp.ne')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxp : 0 < x := by simpa using hx
      have hd := (SmoothClip.hasDerivAt_first p x).div (hasDerivAt_pow (p - 1) x)
        (pow_ne_zero (p - 1) hxp.ne')
      change deriv (SmoothClip.first p / fun x => x ^ (p - 1)) x ≤ 0
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      rcases eq_or_lt_of_le hp with rfl | h2
      · simp [SmoothClip.second, SmoothClip.coef, SmoothClip.splice]
      · have hpow : x ^ (p - 1) = x * x ^ (p - 2) := by
          rw [mul_comm, ← pow_succ]; congr 1; omega
        have hnum : SmoothClip.second p x * x ^ (p - 1) -
            SmoothClip.first p x * (((p - 1 : ℕ) : ℝ) * x ^ (p - 1 - 1)) =
            (x * SmoothClip.second p x - ((p - 1 : ℕ) : ℝ) * SmoothClip.first p x) *
              x ^ (p - 2) := by
          rw [show p - 1 - 1 = p - 2 by omega, hpow]; ring
        rw [hnum]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_second_le_mul_first p hp hxp.le])
          (pow_nonneg hxp.le _)
  have hle : g v ≤ g u := hg_antitone (Set.mem_Ioi.mpr hu) (Set.mem_Ioi.mpr (hu.trans_le huv)) huv
  have hv_pos : 0 < v := hu.trans_le huv
  have h1 := (div_le_iff₀ (pow_pos hv_pos (p - 1))).mp hle
  calc SmoothClip.first p v ≤ SmoothClip.first p u / u ^ (p - 1) * v ^ (p - 1) := h1
    _ = (v / u) ^ (p - 1) * SmoothClip.first p u := by rw [div_pow]; ring

private theorem one_add_pow_le_two {η : ℝ} {n : ℕ} (hη : 0 ≤ η) (h : (n : ℝ) * η ≤ 1 / 4) :
    (1 + η) ^ n ≤ 2 := by
  have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have h2 : (1 + η) ^ n ≤ (Real.exp η) ^ n := pow_le_pow_left₀ (by linarith) h1 n
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp ((n : ℝ) * η) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr h
  -- exp(1/4) ≤ 2 since (1 - 1/4)⁻¹ = 4/3 ≤ 2 and exp(x) ≤ (1 - x)⁻¹ for x < 1
  have h4 : Real.exp (1 / 4) ≤ 2 := by
    have ha : -(1 / 4 : ℝ) + 1 ≤ Real.exp (-(1 / 4 : ℝ)) := Real.add_one_le_exp _
    rw [Real.exp_neg] at ha
    have hpos : (0 : ℝ) < Real.exp (1 / 4) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right ha hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  exact h2.trans (h3.trans h4)

theorem clip_rel_perturb (p : ℕ) (hp : 1 ≤ p) {t t' η : ℝ} (ht : 0 < t)
    (hη0 : 0 ≤ η) (herr : |t' - t| ≤ η * t) (hsmall : (p : ℝ) * η ≤ 1 / 4) :
    |SmoothClip.clip p t' - SmoothClip.clip p t| ≤
      3 * (p : ℝ) * η * SmoothClip.clip p t := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hη14 : η ≤ 1 / 4 := by nlinarith only [hp1, hη0, hsmall]
  set u := min t t'
  set v := max t t'
  have hu_ge : (3 / 4 : ℝ) * t ≤ u := by
    have := (abs_le.mp herr).1
    exact le_min (by linarith) (by nlinarith only [this, hη14, ht])
  have hv_le : v ≤ (1 + η) * t := by
    have := (abs_le.mp herr).2
    exact max_le (by nlinarith) (by linarith)
  have hu_pos : 0 < u := by linarith
  by_cases heq : t' = t
  · subst heq; simp; exact mul_nonneg (by positivity) (SmoothClip.nonneg p ht.le)
  · have hlt : u < v := by
      rcases lt_or_gt_of_ne heq with h | h
      · simp [u, v, min_eq_right h.le, max_eq_left h.le, h]
      · simp [u, v, min_eq_left h.le, max_eq_right h.le, h]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (SmoothClip.clip p)
      (SmoothClip.first p) hlt (SmoothClip.contDiff_clip p).continuous.continuousOn
      (fun x _ => SmoothClip.hasDerivAt_clip p x)
    have hξ_pos : 0 < ξ := hu_pos.trans hξ_mem.1
    have hdiff_abs : |SmoothClip.clip p t' - SmoothClip.clip p t| =
        SmoothClip.first p ξ * |t' - t| := by
      have h1 : SmoothClip.clip p v - SmoothClip.clip p u =
          SmoothClip.first p ξ * (v - u) := by
        have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
        exact (div_eq_iff hne).mp hξ_eq.symm
      have habs : |SmoothClip.clip p t' - SmoothClip.clip p t| =
          SmoothClip.clip p v - SmoothClip.clip p u := by
        rcases le_total t' t with h | h
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (SmoothClip.monotone p
            (hu_pos.le.trans (min_le_right _ _)) ht.le h))]
          simp [u, v, min_eq_right h, max_eq_left h]
        · rw [abs_of_nonneg (sub_nonneg.mpr (SmoothClip.monotone p ht.le
            (hu_pos.le.trans (min_le_right _ _)) h))]
          simp [u, v, min_eq_left h, max_eq_right h]
      have hvu : v - u = |t' - t| := by
        rcases le_total t' t with h | h
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
          simp [u, v, min_eq_right h, max_eq_left h]
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          simp [u, v, min_eq_left h, max_eq_right h]
      rw [habs, h1, hvu]
    rw [hdiff_abs]
    have hfξ : SmoothClip.first p ξ ≤ (p : ℝ) / ξ * SmoothClip.clip p ξ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hξ_pos, mul_comm]
      exact mul_first_le_mul_clip p hp hξ_pos.le
    have hcξ : SmoothClip.clip p ξ ≤ SmoothClip.clip p ((1 + η) * t) :=
      SmoothClip.monotone p hξ_pos.le (mul_nonneg (by linarith) ht.le) (hξ_mem.2.le.trans hv_le)
    have hcv : SmoothClip.clip p ((1 + η) * t) ≤ 2 * SmoothClip.clip p t := by
      have hr := clip_ratio_le p hp ht (show t ≤ (1 + η) * t by nlinarith)
      have hdiv : (1 + η) * t / t = 1 + η := mul_div_cancel_right₀ _ ht.ne'
      rw [hdiv] at hr
      exact hr.trans (mul_le_mul_of_nonneg_right (one_add_pow_le_two hη0 hsmall)
        (SmoothClip.nonneg p ht.le))
    have hinvξ : (p : ℝ) / ξ ≤ (4 / 3 : ℝ) * (p : ℝ) / t := by
      have h1 : (p : ℝ) / ξ ≤ (p : ℝ) / ((3 / 4 : ℝ) * t) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hu_ge.trans hξ_mem.1.le)
      calc (p : ℝ) / ξ ≤ (p : ℝ) / ((3 / 4 : ℝ) * t) := h1
        _ = (4 / 3 : ℝ) * (p : ℝ) / t := by ring
    have hf_bd : SmoothClip.first p ξ ≤ (8 / 3 : ℝ) * (p : ℝ) / t * SmoothClip.clip p t := by
      calc SmoothClip.first p ξ ≤ (p : ℝ) / ξ * SmoothClip.clip p ξ := hfξ
        _ ≤ ((4 / 3 : ℝ) * (p : ℝ) / t) * (2 * SmoothClip.clip p t) :=
          mul_le_mul hinvξ (hcξ.trans hcv) (SmoothClip.nonneg p hξ_pos.le) (by positivity)
        _ = (8 / 3 : ℝ) * (p : ℝ) / t * SmoothClip.clip p t := by ring
    calc SmoothClip.first p ξ * |t' - t|
        ≤ ((8 / 3 : ℝ) * (p : ℝ) / t * SmoothClip.clip p t) * (η * t) :=
          mul_le_mul hf_bd herr (abs_nonneg _) (by
            exact mul_nonneg (by positivity) (SmoothClip.nonneg p ht.le))
      _ = (8 / 3 : ℝ) * (p : ℝ) * η * SmoothClip.clip p t := by field_simp [ht.ne']
      _ ≤ 3 * (p : ℝ) * η * SmoothClip.clip p t := by
        have hnn : 0 ≤ (p : ℝ) * η * SmoothClip.clip p t :=
          mul_nonneg (by positivity) (SmoothClip.nonneg p ht.le)
        nlinarith only [hnn]

theorem first_rel_perturb (p : ℕ) (hp : 1 ≤ p) {t t' η : ℝ} (ht : 0 < t)
    (hη0 : 0 ≤ η) (herr : |t' - t| ≤ η * t) (hsmall : (p : ℝ) * η ≤ 1 / 4) :
    |SmoothClip.first p t' - SmoothClip.first p t| ≤
      3 * (p : ℝ) * η * SmoothClip.first p t := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hη14 : η ≤ 1 / 4 := by nlinarith only [hp1, hη0, hsmall]
  set u := min t t'
  set v := max t t'
  have hu_ge : (3 / 4 : ℝ) * t ≤ u := by
    have := (abs_le.mp herr).1
    exact le_min (by linarith) (by nlinarith only [this, hη14, ht])
  have hv_le : v ≤ (1 + η) * t := by
    have := (abs_le.mp herr).2
    exact max_le (by nlinarith) (by linarith)
  have hu_pos : 0 < u := by linarith
  have hfirst_mono : MonotoneOn (SmoothClip.first p) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr
        fun x => (SmoothClip.hasDerivAt_first p x).continuousAt).continuousOn
    · exact fun x _ => (SmoothClip.hasDerivAt_first p x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [SmoothClip.deriv_first]
      exact SmoothClip.second_nonneg p (interior_subset hx)
  by_cases heq : t' = t
  · subst heq; simp; exact mul_nonneg (by positivity) (SmoothClip.first_nonneg p ht.le)
  · have hlt : u < v := by
      rcases lt_or_gt_of_ne heq with h | h
      · simp [u, v, min_eq_right h.le, max_eq_left h.le, h]
      · simp [u, v, min_eq_left h.le, max_eq_right h.le, h]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (SmoothClip.first p)
      (SmoothClip.second p) hlt
      (continuous_iff_continuousAt.mpr
        fun x => (SmoothClip.hasDerivAt_first p x).continuousAt).continuousOn
      (fun x _ => SmoothClip.hasDerivAt_first p x)
    have hξ_pos : 0 < ξ := hu_pos.trans hξ_mem.1
    have hdiff_abs : |SmoothClip.first p t' - SmoothClip.first p t| =
        SmoothClip.second p ξ * |t' - t| := by
      have h1 : SmoothClip.first p v - SmoothClip.first p u =
          SmoothClip.second p ξ * (v - u) := by
        have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
        exact (div_eq_iff hne).mp hξ_eq.symm
      have habs : |SmoothClip.first p t' - SmoothClip.first p t| =
          SmoothClip.first p v - SmoothClip.first p u := by
        rcases le_total t' t with h | h
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hfirst_mono
            (hu_pos.le.trans (min_le_right _ _)) ht.le h))]
          simp [u, v, min_eq_right h, max_eq_left h]
        · rw [abs_of_nonneg (sub_nonneg.mpr (hfirst_mono ht.le
            (hu_pos.le.trans (min_le_right _ _)) h))]
          simp [u, v, min_eq_left h, max_eq_right h]
      have hvu : v - u = |t' - t| := by
        rcases le_total t' t with h | h
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
          simp [u, v, min_eq_right h, max_eq_left h]
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          simp [u, v, min_eq_left h, max_eq_right h]
      rw [habs, h1, hvu]
    rw [hdiff_abs]
    have hsξ : SmoothClip.second p ξ ≤ (p : ℝ) / ξ * SmoothClip.first p ξ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hξ_pos, mul_comm]
      have h1 := mul_second_le_mul_first p hp hξ_pos.le
      have h2 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (SmoothClip.first_nonneg p hξ_pos.le))
    have hfξ : SmoothClip.first p ξ ≤ SmoothClip.first p ((1 + η) * t) :=
      hfirst_mono hξ_pos.le (mul_nonneg (by linarith) ht.le) (hξ_mem.2.le.trans hv_le)
    have hfv : SmoothClip.first p ((1 + η) * t) ≤ 2 * SmoothClip.first p t := by
      have hr := first_ratio_le p hp ht (show t ≤ (1 + η) * t by nlinarith)
      have hdiv : (1 + η) * t / t = 1 + η := mul_div_cancel_right₀ _ ht.ne'
      rw [hdiv] at hr
      have hpm : ((p - 1 : ℕ) : ℝ) * η ≤ 1 / 4 := by
        have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
        nlinarith only [this, hη0, hsmall]
      exact hr.trans (mul_le_mul_of_nonneg_right (one_add_pow_le_two hη0 hpm)
        (SmoothClip.first_nonneg p ht.le))
    have hinvξ : (p : ℝ) / ξ ≤ (4 / 3 : ℝ) * (p : ℝ) / t := by
      have h1 : (p : ℝ) / ξ ≤ (p : ℝ) / ((3 / 4 : ℝ) * t) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hu_ge.trans hξ_mem.1.le)
      calc (p : ℝ) / ξ ≤ (p : ℝ) / ((3 / 4 : ℝ) * t) := h1
        _ = (4 / 3 : ℝ) * (p : ℝ) / t := by ring
    have hs_bd : SmoothClip.second p ξ ≤ (8 / 3 : ℝ) * (p : ℝ) / t * SmoothClip.first p t := by
      calc SmoothClip.second p ξ ≤ (p : ℝ) / ξ * SmoothClip.first p ξ := hsξ
        _ ≤ ((4 / 3 : ℝ) * (p : ℝ) / t) * (2 * SmoothClip.first p t) :=
          mul_le_mul hinvξ (hfξ.trans hfv) (SmoothClip.first_nonneg p hξ_pos.le) (by positivity)
        _ = (8 / 3 : ℝ) * (p : ℝ) / t * SmoothClip.first p t := by ring
    calc SmoothClip.second p ξ * |t' - t|
        ≤ ((8 / 3 : ℝ) * (p : ℝ) / t * SmoothClip.first p t) * (η * t) :=
          mul_le_mul hs_bd herr (abs_nonneg _) (by
            exact mul_nonneg (by positivity) (SmoothClip.first_nonneg p ht.le))
      _ = (8 / 3 : ℝ) * (p : ℝ) * η * SmoothClip.first p t := by field_simp [ht.ne']
      _ ≤ 3 * (p : ℝ) * η * SmoothClip.first p t := by
        have hnn : 0 ≤ (p : ℝ) * η * SmoothClip.first p t :=
          mul_nonneg (by positivity) (SmoothClip.first_nonneg p ht.le)
        nlinarith only [hnn]

/-! ## 7. First-derivative bound for safe circuits and `clipRun` specification -/

theorem circuit_grad_mul_le {J : ℕ} (c : Circuit J) (hs : c.SafeAtZero)
    {z : Fin J → ℝ} (hz : z ∈ posOrthant) (j : Fin J) :
    |costGrad c.cost z j| * z j ≤ (c.formalDegree : ℝ) * c.cost z := by
  let h : Fin J → ℝ := Pi.single j (z j)
  have hh : ∀ i, |h i| ≤ z i := by
    intro i
    by_cases hi : i = j
    · subst hi; simp [h, abs_of_pos (hz i)]
    · simp [h, hi, (hz i).le]
  have hjet := (c.dag.jet_bounds z h hs hz hh c.out).first_le
  change |deriv (fun s : ℝ => c.cost (z + s • h)) 0| ≤
    (c.formalDegree : ℝ) * c.cost (z + (0 : ℝ) • h) at hjet
  simp only [zero_smul, add_zero] at hjet
  have hcont : ContDiffAt ℝ 2 c.cost z :=
    ((c.contDiffOn_cost hs).mono posOrthant_subset_nonneg).contDiffAt
      (posOrthant_isOpen.mem_nhds hz)
  have hd1 : HasDerivAt (fun s : ℝ => c.cost (z + s • Pi.single j (1 : ℝ)))
      (costGrad c.cost z j) 0 := by
    simpa [costGrad] using hasDerivAt_line c.cost z (Pi.single j (1 : ℝ)) 0 (by simpa using hcont)
  have hline : (fun s : ℝ => c.cost (z + s • h)) =
      (fun s : ℝ => c.cost (z + (s * z j) • Pi.single j (1 : ℝ))) := by
    funext s; congr 1; ext i
    by_cases hi : i = j
    · subst hi; simp [h]
    · simp [h, hi]
  have hd2 : HasDerivAt (fun s : ℝ => c.cost (z + s • h)) (costGrad c.cost z j * z j) 0 := by
    rw [hline]
    have hmul : HasDerivAt (fun s : ℝ => s * z j) (z j) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (z j)
    have hd1' : HasDerivAt (fun s : ℝ => c.cost (z + s • Pi.single j (1 : ℝ)))
        (costGrad c.cost z j) ((0 : ℝ) * z j) := by simpa using hd1
    exact hd1'.comp (0 : ℝ) hmul
  rw [hd2.deriv, abs_mul, abs_of_pos (hz j)] at hjet
  exact hjet

/-- Scale a signed float gradient entry by a nonnegative float slope. -/
def scaleGradWord (S : ℕ) (slope : Words) (g : SignedWords) : SignedWords :=
  (g.1, mulWords (S, g.2, slope))

/-- Pure word-RAM semantics of the clipped circuit evaluator. -/
def clipRun (x : ClipStore × Request) : ClipStore × Eval.Answer :=
  let base := circuitRun (x.1.1, x.2)
  let S := x.2.2.2.1
  let p := x.1.2.1
  let r_num := x.1.2.2.1
  let r_den := x.1.2.2.2
  let sc := clipScalarWords S p r_num r_den base.2.1
  (x.1, (sc.1, base.2.2.map (scaleGradWord S sc.2)))

/-- Clipped block cost family for `P : CircuitBlocks`. -/
noncomputable def clippedFamily (P : CircuitBlocks) (p : ℕ) (r : ℝ) : Family :=
  ⟨P.K, P.width, fun B => SmoothClip.cost (P.circuit B).cost p r⟩

/-- Output exponent bound for `clipRun`. -/
def clipExponent (Q p W b : ℕ) : ℕ :=
  circuitExponent Q W b + clipScalarExp p (circuitExponent Q W b) W b + 1

theorem clipRun_answerFits (P : CircuitBlocks) (s : CircuitStore) (W₀ k sMax : ℕ)
    (henc : s.Encodes P W₀) (hk : ∀ B, P.width B ≤ k) (hsMax : ∀ B, (P.circuit B).size ≤ sMax)
    (p r_num r_den W_ext : ℕ)
    (hr : SignedRatio.Fits ((r_num, 0), r_den) W_ext)
    (hp : SignedRatio.Fits ((p * p, 0), 2) W_ext)
    (B : Fin P.K) (b W : ℕ) (z : Fin (P.width B) → ℝ) (xs : List SignedRatio.Ratio)
    (hb : 1 ≤ b) (hW0 : W₀ ≤ W) (hWe : W_ext ≤ W) (hz : z ∈ posOrthant)
    (hxs : Represents W xs z) :
    AnswerFits b (clipExponent P.Q p W b) (P.width B)
      (clipRun ((s, (p, r_num, r_den)), (B.val, b, scale b, W, xs))).2 := by
  obtain ⟨E_c, A_c, hE_run, hE_impl⟩ := BlockFlow.Word.Program.circuit_implements_tight
  have himpl := hE_impl P s W₀ k sMax henc hk hsMax
  have hbase := (himpl.eval B b W z xs hb hW0 hz hxs).2.1
  rw [hE_run] at hbase
  obtain ⟨hvW, hlen, hgW⟩ := hbase
  have hrW : SignedRatio.Fits ((r_num, 0), r_den) W :=
    ⟨hr.num.trans (Nat.pow_le_pow_right (by decide) hWe),
     hr.den.trans (Nat.pow_le_pow_right (by decide) hWe)⟩
  have hpW : SignedRatio.Fits ((p * p, 0), 2) W :=
    ⟨hp.num.trans (Nat.pow_le_pow_right (by decide) hWe),
     hp.den.trans (Nat.pow_le_pow_right (by decide) hWe)⟩
  obtain ⟨hvalW, hslpW⟩ := clipScalarWords_width b (circuitExponent P.Q W b) W p r_num r_den
    (circuitRun (s, (B.val, b, scale b, W, xs))).2.1 hvW hrW hpW
  refine ⟨?_, ?_, ?_⟩
  · change LeafWidth b (clipExponent P.Q p W b) _
    exact leafWidth_mono hvalW (by unfold clipExponent; omega)
  · simp only [clipRun, List.length_map]; exact hlen
  · intro w hw
    simp only [clipRun, List.mem_map] at hw
    obtain ⟨g, hg_mem, rfl⟩ := hw
    obtain ⟨hsgn, hgw⟩ := hgW g hg_mem
    refine ⟨hsgn, mul_leafWidth b _ _ _ _ hgw hslpW⟩

private theorem signedReal_scaleGradWord (b : ℕ) (slope : Words) (g : SignedWords)
    (hg : Valid b g.2) (hs : Valid b slope) :
    |signedReal b (scaleGradWord (scale b) slope g) - signedReal b g * real b slope| ≤
      (1 / (scale b : ℝ)) * (|signedReal b g| * real b slope) := by
  obtain ⟨hlo, hhi⟩ := mulWords_bounds b g.2 slope hg hs
  have hmul_nn : 0 ≤ real b g.2 * real b slope :=
    mul_nonneg (real_nonneg_of_words b _) (real_nonneg_of_words b _)
  have hdiff : |real b (mulWords (scale b, g.2, slope)) - real b g.2 * real b slope| ≤
      (1 / (scale b : ℝ)) * (real b g.2 * real b slope) := by
    rw [abs_le]; constructor <;> linarith
  unfold signedReal scaleGradWord
  dsimp only
  split
  · rw [abs_of_nonneg (real_nonneg_of_words b g.2)]
    exact hdiff
  · rw [abs_neg, abs_of_nonneg (real_nonneg_of_words b g.2)]
    have : -real b (mulWords (scale b, g.2, slope)) - -real b g.2 * real b slope =
        -(real b (mulWords (scale b, g.2, slope)) - real b g.2 * real b slope) := by ring
    rw [this, abs_neg]
    exact hdiff

set_option maxHeartbeats 800000 in
theorem clipRun_accurate (P : CircuitBlocks) (s : CircuitStore) (W₀ k sMax : ℕ)
    (henc : s.Encodes P W₀) (hk : ∀ B, P.width B ≤ k) (hsMax : ∀ B, (P.circuit B).size ≤ sMax)
    (p r_num r_den : ℕ) (hp : 1 ≤ p) (hrn : 0 < r_num) (hrd : 0 < r_den)
    (B : Fin P.K) (b W : ℕ) (z : Fin (P.width B) → ℝ) (xs : List SignedRatio.Ratio)
    (hb : 1 ≤ b) (hW0 : W₀ ≤ W) (hz : z ∈ posOrthant) (hxs : Represents W xs z)
    (ε : ℝ) (hε : ε ≤ 1)
    (hbits : 65536 * (P.Q : ℝ) ^ 5 * (p : ℝ) ^ 2 ≤ ε * (2 : ℝ) ^ b) :
    Accurate b ε (SmoothClip.cost (P.circuit B).cost p ((r_num : ℝ) / r_den)) z
      (clipRun ((s, (p, r_num, r_den)), (B.val, b, scale b, W, xs))).2 := by
  obtain ⟨E_c, A_c, hE_run, hE_impl⟩ := BlockFlow.Word.Program.circuit_implements_tight
  have himpl := hE_impl P s W₀ k sMax henc hk hsMax
  have heval2 := (himpl.eval B b W z xs hb hW0 hz hxs).2
  rw [hE_run] at heval2
  unfold clipRun
  dsimp only
  generalize hbase_eq : circuitRun (s, (B.val, b, scale b, W, xs)) = base at heval2 ⊢
  set c := P.circuit B
  set r : ℝ := (r_num : ℝ) / r_den
  set S := scale b
  set δ : ℝ := 1 / (scale b : ℝ)
  have hQ1 : (1 : ℝ) ≤ P.Q := by exact_mod_cast P.one_le
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hrn) (by exact_mod_cast hrd)
  have hS_eq : (scale b : ℝ) = (2 : ℝ) ^ b := by unfold scale; norm_cast
  have hS_pos : (0 : ℝ) < scale b := by unfold scale; positivity
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  -- Base accuracy at `η₀ = 512 * Q^4 / 2^b`
  set η₀ : ℝ := 512 * (P.Q : ℝ) ^ 4 / (scale b : ℝ)
  have hη₀_le : η₀ ≤ ε / (128 * (P.Q : ℝ) * (p : ℝ) ^ 2) := by
    dsimp [η₀]
    rw [div_le_div_iff₀ hS_pos (by positivity), hS_eq]
    have : 512 * (P.Q : ℝ) ^ 4 * (128 * (P.Q : ℝ) * (p : ℝ) ^ 2) =
        65536 * (P.Q : ℝ) ^ 5 * (p : ℝ) ^ 2 := by ring
    linarith
  have hη₀_one : η₀ ≤ 1 := by
    have hdenom : (1 : ℝ) ≤ 128 * (P.Q : ℝ) * (p : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1
      nlinarith only [hQ1, h1]
    exact hη₀_le.trans ((div_le_one (by positivity)).mpr (hε.trans hdenom))
  have hη₀_bits : 512 * (P.Q : ℝ) ^ 4 ≤ η₀ * (2 : ℝ) ^ b := by
    dsimp [η₀]; rw [hS_eq, div_mul_cancel₀ _ (by positivity)]
  have hbase_acc : Accurate b η₀ c.cost z base.2 := heval2.2 η₀ hη₀_one hη₀_bits
  obtain ⟨hvW, hlen, hgW⟩ := heval2.1
  have hc_nn : 0 ≤ c.cost z := c.nonneg (P.safe B) (posOrthant_subset_nonneg hz)
  have hcont_c : ContDiffAt ℝ 2 c.cost z :=
    ((c.contDiffOn_cost (P.safe B)).mono posOrthant_subset_nonneg).contDiffAt
      (posOrthant_isOpen.mem_nhds hz)
  -- Separate `c.cost z = 0` from `0 < c.cost z`
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · -- Zero cost case: everything vanishes identically
    have hcz : c.cost z = 0 := hc0.symm
    have hval0 : real b base.2.1 = 0 := by
      have h := hbase_acc.1
      rw [hcz, sub_zero, mul_zero] at h
      exact abs_nonpos_iff.mp h
    have hv_nz0 : base.2.1.2 = 0 := by
      rcases hvW.1 with h0 | hp'
      · exact h0
      · exact False.elim ((real_pos b hp').ne' hval0)
    have ht0 : divWords (S, base.2.1, FloatWords.Ratio.sourceConvert (S, ((r_num, 0), r_den))) =
        finish zeroRequest := by
      simp [divWords, divRequest, hv_nz0]
    have htle : isLeOne S (finish zeroRequest) = true := by
      simp [isLeOne, finish, zeroRequest]
    have hclip_val0 : (clipScalarWords S p r_num r_den base.2.1).1 = finish zeroRequest := by
      unfold clipScalarWords
      dsimp only
      rw [ht0, htle, if_pos rfl]
      simp [mulWords, mulRequest, finish, zeroRequest]
    have hcost0 : SmoothClip.cost c.cost p r z = 0 := by
      simp [SmoothClip.cost, SmoothClip.normalized, hcz, SmoothClip.clip, SmoothClip.splice,
        zero_pow (by omega : p ≠ 0)]
    refine ⟨?_, ?_⟩
    · change |real b (clipScalarWords S p r_num r_den base.2.1).1 - SmoothClip.cost c.cost p r z| ≤ _
      rw [hclip_val0, finish_zero, hcost0, sub_self, abs_zero, mul_zero]
    · intro j
      have hgj0 : costGrad c.cost z j = 0 := by
        have h := circuit_grad_mul_le c (P.safe B) hz j
        rw [hcz, mul_zero] at h
        have habs : |costGrad c.cost z j| = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_left h (hz j)) (abs_nonneg _)
        exact abs_eq_zero.mp habs
      have hgrad_clip0 : costGrad (SmoothClip.cost c.cost p r) z j = 0 := by
        rw [SmoothClip.Arithmetic.costGrad_chain hcont_c p r j, hgj0, mul_zero]
      have hbg0 : gradientAt b base.2 j.val = 0 := by
        have h := hbase_acc.2 j
        rw [hgj0, sub_zero, hcz, mul_zero] at h
        exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left h (hz j)) (abs_nonneg _))
      have hj_lt : j.val < base.2.2.length := by rw [hlen]; exact j.isLt
      have hg_entry0 : (base.2.2[j.val]'hj_lt).2.2 = 0 := by
        have hget : base.2.2.getD j.val default = base.2.2[j.val]'hj_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
        unfold gradientAt at hbg0
        rw [hget] at hbg0
        have hreal0 : real b (base.2.2[j.val]'hj_lt).2 = 0 := by
          unfold signedReal at hbg0
          split at hbg0 <;> linarith
        rcases (hgW _ (List.getElem_mem hj_lt)).2.1 with h0 | hp'
        · exact h0
        · exact False.elim ((real_pos b hp').ne' hreal0)
      have hout0 : gradientAt b
          ((clipScalarWords S p r_num r_den base.2.1).1,
            base.2.2.map (scaleGradWord S (clipScalarWords S p r_num r_den base.2.1).2)) j.val = 0 := by
        unfold gradientAt
        dsimp only
        have hj_lt' : j.val < (base.2.2.map (scaleGradWord S
            (clipScalarWords S p r_num r_den base.2.1).2)).length := by
          simp [hj_lt]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt', Option.getD_some,
          List.getElem_map]
        have hm0 : (scaleGradWord S (clipScalarWords S p r_num r_den base.2.1).2
            (base.2.2[j.val]'hj_lt)).2 = finish zeroRequest := by
          simp [scaleGradWord, mulWords, mulRequest, hg_entry0]
        unfold signedReal
        rw [hm0, finish_zero]
        split <;> simp
      rw [hout0, hgrad_clip0, hcost0, sub_self, abs_zero, zero_mul, mul_zero]
  · -- Strictly positive cost case: `0 < c.cost z`
    have hδ_le_ε : δ ≤ ε / (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ) ^ 2) := by
      dsimp [δ]
      rw [div_le_div_iff₀ hS_pos (by positivity), one_mul, hS_eq]
      exact hbits
    have hpδ_le : (p : ℝ) * δ ≤ ε / (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hδ_le_ε (by positivity : (0 : ℝ) ≤ p)
      have hsimp : (p : ℝ) * (ε / (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ) ^ 2)) =
          ε / (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ)) := by
        field_simp [show (p : ℝ) ≠ 0 by positivity]
      linarith
    have hpδ_16 : (p : ℝ) / (scale b : ℝ) ≤ 1 / 16 := by
      have h1 : (p : ℝ) / (scale b : ℝ) = (p : ℝ) * δ := by dsimp [δ]; ring
      have h2 : (1 : ℝ) ≤ (P.Q : ℝ) ^ 5 * (p : ℝ) := by
        have := one_le_pow₀ hQ1 (n := 5)
        nlinarith only [this, hp1]
      have h3 : ε / (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ)) ≤ 1 / 65536 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hε, h2]
      linarith
    have hδ_16 : δ ≤ 1 / 16 := by
      have : δ ≤ (p : ℝ) / (scale b : ℝ) := by
        dsimp [δ]; rw [div_le_div_iff_of_pos_right hS_pos]; exact hp1
      linarith
    -- Relative error of `t_tilde` vs `t = c.cost z / r`
    set r_w := FloatWords.Ratio.sourceConvert (S, ((r_num, 0), r_den))
    set t_w := divWords (S, base.2.1, r_w)
    set t_tilde := real b t_w
    set t : ℝ := c.cost z / r
    have ht_pos : 0 < t := div_pos hc_pos hr_pos
    have hr_model : SignedRatio.model ((r_num, 0), r_den) = r := by
      unfold SignedRatio.model FixedGrid.raw r; simp
    have hr_rep := FloatWords.Ratio.source_rep b ((r_num, 0), r_den)
      (by rw [hr_model]; exact hr_pos.le)
    rw [hr_model] at hr_rep
    obtain ⟨hr_lo, hr_hi⟩ := floatingRound_bounds b hr_pos.le
    rw [← hr_rep.2] at hr_lo hr_hi
    have hr_w_pos : 0 < real b r_w := by nlinarith only [hr_pos, hδ_16, hr_lo]
    obtain ⟨ht_lo_d, ht_hi_d⟩ := divWords_bounds b base.2.1 r_w hvW.1 hr_rep.1
    have hη₀_16 : η₀ ≤ 1 / 128 := by
      have h1 : (1 : ℝ) ≤ (P.Q : ℝ) * (p : ℝ) ^ 2 := by
        have := one_le_pow₀ hp1 (n := 2); nlinarith only [hQ1, this]
      have h2 : ε / (128 * (P.Q : ℝ) * (p : ℝ) ^ 2) ≤ 1 / 128 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hε, h1]
      exact hη₀_le.trans h2
    set η_t : ℝ := η₀ + 4 * δ
    have hηt_nn : 0 ≤ η_t := by dsimp [η_t, η₀]; positivity
    have ht_err : |t_tilde - t| ≤ η_t * t := by
      have hv_lo : (1 - η₀) * c.cost z ≤ real b base.2.1 := by
        linarith [(abs_le.mp hbase_acc.1).1]
      have hv_hi : real b base.2.1 ≤ (1 + η₀) * c.cost z := by
        linarith [(abs_le.mp hbase_acc.1).2]
      have hlo : (1 - η_t) * t ≤ t_tilde := by
        have h1 : (1 - η₀) * t ≤ real b base.2.1 / real b r_w := by
          calc (1 - η₀) * t = (1 - η₀) * c.cost z / r := by dsimp [t]; ring
            _ ≤ real b base.2.1 / r := div_le_div_of_nonneg_right hv_lo hr_pos.le
            _ ≤ real b base.2.1 / real b r_w :=
              div_le_div_of_nonneg_left (real_nonneg_of_words b _) hr_w_pos hr_hi
        have h2 := (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - δ)).trans ht_lo_d
        have h3 : (1 - η_t) * t ≤ (1 - δ) * ((1 - η₀) * t) := by
          dsimp [η_t]
          have hnn : 0 ≤ (3 * δ + δ * η₀) * t := by dsimp [η₀]; positivity
          nlinarith only [hnn]
        exact h3.trans h2
      have hhi : t_tilde ≤ (1 + η_t) * t := by
        have h1 : real b base.2.1 / real b r_w ≤ (1 + η₀) * c.cost z / ((1 - δ) * r) := by
          calc real b base.2.1 / real b r_w ≤ (1 + η₀) * c.cost z / real b r_w :=
                div_le_div_of_nonneg_right hv_hi hr_w_pos.le
            _ ≤ (1 + η₀) * c.cost z / ((1 - δ) * r) :=
              div_le_div_of_nonneg_left (by dsimp [η₀]; positivity) (by nlinarith) hr_lo
        have h2 : (1 + η₀) / (1 - δ) ≤ 1 + η_t := by
          rw [div_le_iff₀ (by linarith)]
          dsimp [η_t]
          nlinarith only [hδ0, hδ_16, hη₀_16, show 0 ≤ η₀ by dsimp [η₀]; positivity]
        have h3 : (1 + η₀) * c.cost z / ((1 - δ) * r) = ((1 + η₀) / (1 - δ)) * t := by
          dsimp [t]; exact mul_div_mul_comm _ _ _ _
        exact ht_hi_d.trans ((h3 ▸ h1).trans (mul_le_mul_of_nonneg_right h2 ht_pos.le))
      rw [abs_le]; constructor <;> linarith
    have hpηt_le : (p : ℝ) * η_t ≤ ε / (64 * (P.Q : ℝ) * (p : ℝ)) := by
      have h1 : (p : ℝ) * η₀ ≤ ε / (128 * (P.Q : ℝ) * (p : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hη₀_le (by positivity : (0 : ℝ) ≤ p)
        have hsimp : (p : ℝ) * (ε / (128 * (P.Q : ℝ) * (p : ℝ) ^ 2)) =
            ε / (128 * (P.Q : ℝ) * (p : ℝ)) := by
          field_simp [show (p : ℝ) ≠ 0 by positivity]
        linarith only [this, hsimp]
      have h2 : 4 * ((p : ℝ) * δ) ≤ ε / (128 * (P.Q : ℝ) * (p : ℝ)) := by
        have hQ5 : (P.Q : ℝ) ≤ (P.Q : ℝ) ^ 5 := by
          have := one_le_pow₀ hQ1 (n := 4)
          have hpow : (P.Q : ℝ) ^ 5 = (P.Q : ℝ) * (P.Q : ℝ) ^ 4 := by ring
          nlinarith only [hQ1, this, hpow]
        have h3 : 4 * (ε / (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ))) ≤
            ε / (128 * (P.Q : ℝ) * (p : ℝ)) := by
          have hε0 : 0 ≤ ε := by
            have : (0 : ℝ) < 65536 * (P.Q : ℝ) ^ 5 * (p : ℝ) ^ 2 := by positivity
            have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
            nlinarith only [hbits, this, h2b]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hQ5 (show 0 ≤ 512 * ε * (p : ℝ) by positivity)
          have hnn : 0 ≤ ε * (P.Q : ℝ) ^ 5 * (p : ℝ) := by positivity
          linarith only [hmul, hnn]
        linarith only [hpδ_le, h3]
      have heq1 : (p : ℝ) * η_t = (p : ℝ) * η₀ + 4 * ((p : ℝ) * δ) := by dsimp [η_t]; ring
      have heq2 : ε / (128 * (P.Q : ℝ) * (p : ℝ)) + ε / (128 * (P.Q : ℝ) * (p : ℝ)) =
          ε / (64 * (P.Q : ℝ) * (p : ℝ)) := by ring
      linarith only [h1, h2, heq1, heq2]
    have hpηt_14 : (p : ℝ) * η_t ≤ 1 / 4 := by
      have h1 : (1 : ℝ) ≤ (P.Q : ℝ) * (p : ℝ) := by nlinarith only [hQ1, hp1]
      have h2 : ε / (64 * (P.Q : ℝ) * (p : ℝ)) ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hε, h1]
      linarith
    -- Combine scalar rounding with MVT perturbation
    obtain ⟨hval_sc, hslp_sc⟩ :=
      clipScalarWords_rel b (circuitExponent P.Q W b) p r_num r_den hb hp hrn hrd
        base.2.1 hvW hpδ_16
    have hsc2_valid : Valid b (clipScalarWords S p r_num r_den base.2.1).2 :=
      (clipScalarWords_valid b (circuitExponent P.Q W b) p r_num r_den base.2.1 hvW).2
    have hclip_pert := clip_rel_perturb p hp ht_pos hηt_nn ht_err hpηt_14
    have hfirst_pert := first_rel_perturb p hp ht_pos hηt_nn ht_err hpηt_14
    generalize clipScalarWords S p r_num r_den base.2.1 = sc at hval_sc hslp_sc hsc2_valid ⊢
    have hε_pos : 0 ≤ ε := by
      have : (0 : ℝ) < 65536 * (P.Q : ℝ) ^ 5 * (p : ℝ) ^ 2 := by positivity
      nlinarith only [hbits, this, show (0 : ℝ) < (2 : ℝ) ^ b by positivity]
    have hpδ_ε : 16 * (p : ℝ) / (scale b : ℝ) ≤ ε / (4096 * (P.Q : ℝ) * (p : ℝ)) := by
      have h1 : 16 * (p : ℝ) / (scale b : ℝ) = 16 * ((p : ℝ) * δ) := by dsimp [δ]; ring
      have hQ5 : (P.Q : ℝ) ≤ (P.Q : ℝ) ^ 5 := by
        have := one_le_pow₀ hQ1 (n := 4)
        have hpow : (P.Q : ℝ) ^ 5 = (P.Q : ℝ) * (P.Q : ℝ) ^ 4 := by ring
        nlinarith only [hQ1, this, hpow]
      have h2 : 16 * (ε / (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ))) ≤
          ε / (4096 * (P.Q : ℝ) * (p : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hQ5 (show 0 ≤ 65536 * ε * (p : ℝ) by positivity)
        linarith only [hmul]
      linarith only [h1, hpδ_le, h2]
    have h1_ge_Qp : (1 : ℝ) ≤ (P.Q : ℝ) * (p : ℝ) := by nlinarith only [hQ1, hp1]
    -- Value accuracy
    have hval_final : |real b sc.1 - SmoothClip.cost c.cost p r z| ≤
        ε * SmoothClip.cost c.cost p r z := by
      change |real b sc.1 - SmoothClip.clip p t| ≤ ε * SmoothClip.clip p t
      have hcn : 0 ≤ SmoothClip.clip p t := SmoothClip.nonneg p ht_pos.le
      have hct_le : SmoothClip.clip p t_tilde ≤ 2 * SmoothClip.clip p t := by
        have := (abs_le.mp hclip_pert).2
        nlinarith only [this, hpηt_14, hcn]
      have htri := abs_sub_le (real b sc.1) (SmoothClip.clip p t_tilde) (SmoothClip.clip p t)
      have h1 : 16 * (p : ℝ) / (scale b : ℝ) * SmoothClip.clip p t_tilde ≤
          32 * (p : ℝ) / (scale b : ℝ) * SmoothClip.clip p t := by
        have := mul_le_mul_of_nonneg_left hct_le (show 0 ≤ 16 * (p : ℝ) / (scale b : ℝ) by positivity)
        have heq : 16 * (p : ℝ) / (scale b : ℝ) * (2 * SmoothClip.clip p t) =
            32 * (p : ℝ) / (scale b : ℝ) * SmoothClip.clip p t := by ring
        linarith only [this, heq]
      have hsum_c : 32 * (p : ℝ) / (scale b : ℝ) + 3 * (p : ℝ) * η_t ≤ ε := by
        have h32 : 32 * (p : ℝ) / (scale b : ℝ) = 2 * (16 * (p : ℝ) / (scale b : ℝ)) := by ring
        have ha : ε / (4096 * (P.Q : ℝ) * (p : ℝ)) ≤ ε / 4096 :=
          div_le_div_of_nonneg_left hε_pos (by norm_num) (by nlinarith only [h1_ge_Qp])
        have hb' : ε / (64 * (P.Q : ℝ) * (p : ℝ)) ≤ ε / 64 :=
          div_le_div_of_nonneg_left hε_pos (by norm_num) (by nlinarith only [h1_ge_Qp])
        linarith only [h32, hpδ_ε, ha, hpηt_le, hb', hε_pos]
      have hval_sc' : |real b sc.1 - SmoothClip.clip p t_tilde| ≤
          16 * (p : ℝ) / (scale b : ℝ) * SmoothClip.clip p t_tilde := hval_sc
      calc |real b sc.1 - SmoothClip.clip p t|
          ≤ |real b sc.1 - SmoothClip.clip p t_tilde| +
              |SmoothClip.clip p t_tilde - SmoothClip.clip p t| := htri
        _ ≤ 16 * (p : ℝ) / (scale b : ℝ) * SmoothClip.clip p t_tilde +
              3 * (p : ℝ) * η_t * SmoothClip.clip p t := add_le_add hval_sc' hclip_pert
        _ ≤ (32 * (p : ℝ) / (scale b : ℝ) + 3 * (p : ℝ) * η_t) * SmoothClip.clip p t := by
          have heq : (32 * (p : ℝ) / (scale b : ℝ) + 3 * (p : ℝ) * η_t) * SmoothClip.clip p t =
              32 * (p : ℝ) / (scale b : ℝ) * SmoothClip.clip p t +
              3 * (p : ℝ) * η_t * SmoothClip.clip p t := by ring
          linarith only [h1, heq]
        _ ≤ ε * SmoothClip.clip p t := mul_le_mul_of_nonneg_right hsum_c hcn
    -- Slope relative error `η_s`
    set s_ex : ℝ := SmoothClip.first p t / r
    have hs_nn : 0 ≤ s_ex := div_nonneg (SmoothClip.first_nonneg p ht_pos.le) hr_pos.le
    set η_s : ℝ := 32 * (p : ℝ) / (scale b : ℝ) + 3 * (p : ℝ) * η_t
    have hηs_le : η_s ≤ ε / (16 * (P.Q : ℝ) * (p : ℝ)) := by
      dsimp [η_s]
      have h32 : 32 * (p : ℝ) / (scale b : ℝ) = 2 * (16 * (p : ℝ) / (scale b : ℝ)) := by ring
      have h1 : 2 * (ε / (4096 * (P.Q : ℝ) * (p : ℝ))) +
          3 * (ε / (64 * (P.Q : ℝ) * (p : ℝ))) ≤ ε / (16 * (P.Q : ℝ) * (p : ℝ)) := by
        rw [show (2 : ℝ) * (ε / (4096 * (P.Q : ℝ) * (p : ℝ))) +
            3 * (ε / (64 * (P.Q : ℝ) * (p : ℝ))) =
            (2 / 4096 + 3 / 64) * (ε / ((P.Q : ℝ) * (p : ℝ))) by ring]
        rw [show ε / (16 * (P.Q : ℝ) * (p : ℝ)) =
            (1 / 16 : ℝ) * (ε / ((P.Q : ℝ) * (p : ℝ))) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hε_pos (by positivity))
      linarith only [h32, hpδ_ε, hpηt_le, h1]
    have hηs_1 : η_s ≤ 1 := by
      have : ε / (16 * (P.Q : ℝ) * (p : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hε, h1_ge_Qp]
      exact hηs_le.trans this
    have hslp_final : |real b sc.2 - s_ex| ≤ η_s * s_ex := by
      have hft_le : SmoothClip.first p t_tilde / r ≤ 2 * s_ex := by
        have := (abs_le.mp hfirst_pert).2
        have h1 : SmoothClip.first p t_tilde ≤ 2 * SmoothClip.first p t := by
          nlinarith only [this, hpηt_14, SmoothClip.first_nonneg p ht_pos.le]
        dsimp [s_ex]; rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right h1 hr_pos.le
      have hfp_div : |SmoothClip.first p t_tilde / r - s_ex| ≤ 3 * (p : ℝ) * η_t * s_ex := by
        dsimp [s_ex]
        rw [← sub_div, abs_div, abs_of_pos hr_pos, mul_div_assoc']
        exact div_le_div_of_nonneg_right hfirst_pert hr_pos.le
      have htri := abs_sub_le (real b sc.2) (SmoothClip.first p t_tilde / r) s_ex
      have h1 : 16 * (p : ℝ) / (scale b : ℝ) * (SmoothClip.first p t_tilde / r) ≤
          32 * (p : ℝ) / (scale b : ℝ) * s_ex := by
        have := mul_le_mul_of_nonneg_left hft_le (show 0 ≤ 16 * (p : ℝ) / (scale b : ℝ) by positivity)
        have heq : 16 * (p : ℝ) / (scale b : ℝ) * (2 * s_ex) =
            32 * (p : ℝ) / (scale b : ℝ) * s_ex := by ring
        linarith only [this, heq]
      have hslp_sc' : |real b sc.2 - SmoothClip.first p t_tilde / r| ≤
          16 * (p : ℝ) / (scale b : ℝ) * (SmoothClip.first p t_tilde / r) := hslp_sc
      have heq_η : η_s * s_ex =
          32 * (p : ℝ) / (scale b : ℝ) * s_ex + 3 * (p : ℝ) * η_t * s_ex := by dsimp [η_s]; ring
      linarith only [htri, hslp_sc', hfp_div, h1, heq_η]
    -- Gradient accuracy for every coordinate `j`
    refine ⟨hval_final, fun j => ?_⟩
    have hj_lt : j.val < base.2.2.length := by rw [hlen]; exact j.isLt
    set g_w := base.2.2[j.val]'hj_lt
    have hgw_val : gradientAt b base.2 j.val = signedReal b g_w := by
      unfold gradientAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
    have hout_val : gradientAt b (sc.1, base.2.2.map (scaleGradWord S sc.2)) j.val =
        signedReal b (scaleGradWord S sc.2 g_w) := by
      unfold gradientAt
      dsimp only
      have hj_lt' : j.val < (base.2.2.map (scaleGradWord S sc.2)).length := by simp [hj_lt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt', Option.getD_some,
        List.getElem_map]
    rw [hout_val, SmoothClip.Arithmetic.costGrad_chain hcont_c p r j]
    change |signedReal b (scaleGradWord S sc.2 g_w) - s_ex * costGrad c.cost z j| * z j ≤
      ε * SmoothClip.clip p t
    have hgw_v : Valid b g_w.2 := (hgW g_w (List.getElem_mem hj_lt)).2.1
    have hterm1 : |signedReal b (scaleGradWord S sc.2 g_w) - signedReal b g_w * real b sc.2| ≤
        δ * (|signedReal b g_w| * real b sc.2) :=
      signedReal_scaleGradWord b sc.2 g_w hgw_v hsc2_valid
    have hsc2_le : real b sc.2 ≤ 2 * s_ex := by
      have := (abs_le.mp hslp_final).2
      nlinarith only [this, hηs_1, hs_nn]
    have hdeg_le : (c.formalDegree : ℝ) ≤ P.Q := by
      have h1 : c.formalDegree ≤ P.Q := P.degree_le B c.out
      exact_mod_cast h1
    have hgw_z : |signedReal b g_w| * z j ≤ 2 * (P.Q : ℝ) * c.cost z := by
      have h1 : |costGrad c.cost z j| * z j ≤ (P.Q : ℝ) * c.cost z :=
        (circuit_grad_mul_le c (P.safe B) hz j).trans
          (mul_le_mul_of_nonneg_right hdeg_le hc_pos.le)
      have h2 : |signedReal b g_w - costGrad c.cost z j| * z j ≤ η₀ * c.cost z := by
        rw [← hgw_val]; exact hbase_acc.2 j
      have htri : |signedReal b g_w| ≤
          |signedReal b g_w - costGrad c.cost z j| + |costGrad c.cost z j| := by
        have := abs_add_le (signedReal b g_w - costGrad c.cost z j) (costGrad c.cost z j)
        simpa using this
      have hmul := mul_le_mul_of_nonneg_right htri (hz j).le
      nlinarith only [hmul, h1, h2, hη₀_16, hQ1, hc_pos]
    have hs_cost : s_ex * c.cost z ≤ (p : ℝ) * SmoothClip.clip p t := by
      have heq : s_ex * c.cost z = t * SmoothClip.first p t := by
        dsimp [s_ex, t]; ring
      rw [heq]
      exact mul_first_le_mul_clip p hp ht_pos.le
    -- Split `|out - s_ex * g| ≤ |out - g_w * sc.2| + |g_w| * |sc.2 - s_ex| + s_ex * |g_w - g|`
    have htri : |signedReal b (scaleGradWord S sc.2 g_w) - s_ex * costGrad c.cost z j| ≤
        |signedReal b (scaleGradWord S sc.2 g_w) - signedReal b g_w * real b sc.2| +
        |signedReal b g_w| * |real b sc.2 - s_ex| +
        s_ex * |signedReal b g_w - costGrad c.cost z j| := by
      have h1 := abs_sub_le (signedReal b (scaleGradWord S sc.2 g_w))
        (signedReal b g_w * real b sc.2) (s_ex * costGrad c.cost z j)
      have h2 := abs_sub_le (signedReal b g_w * real b sc.2)
        (signedReal b g_w * s_ex) (s_ex * costGrad c.cost z j)
      have ha : |signedReal b g_w * real b sc.2 - signedReal b g_w * s_ex| =
          |signedReal b g_w| * |real b sc.2 - s_ex| := by
        rw [← mul_sub, abs_mul]
      have hb' : |signedReal b g_w * s_ex - s_ex * costGrad c.cost z j| =
          s_ex * |signedReal b g_w - costGrad c.cost z j| := by
        rw [show signedReal b g_w * s_ex - s_ex * costGrad c.cost z j =
            s_ex * (signedReal b g_w - costGrad c.cost z j) by ring, abs_mul, abs_of_nonneg hs_nn]
      linarith only [h1, h2, ha, hb']
    have hmul_z := mul_le_mul_of_nonneg_right htri (hz j).le
    have hcoeff_sum : 4 * (P.Q : ℝ) * (p : ℝ) * δ + 2 * (P.Q : ℝ) * (p : ℝ) * η_s +
        (p : ℝ) * η₀ ≤ ε := by
      have h1 : 4 * (P.Q : ℝ) * (p : ℝ) * δ ≤ ε / 8 := by
        have hm := mul_le_mul_of_nonneg_left hδ_le_ε (show 0 ≤ 4 * (P.Q : ℝ) * (p : ℝ) by positivity)
        have h2 : 4 * (P.Q : ℝ) * (p : ℝ) * (ε / (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ) ^ 2)) ≤ ε / 8 := by
          have hQp : (1 : ℝ) ≤ (P.Q : ℝ) ^ 4 * (p : ℝ) := by
            have := one_le_pow₀ hQ1 (n := 4); nlinarith only [this, hp1]
          have hsimp : 4 * (P.Q : ℝ) * (p : ℝ) * (ε / (65536 * (P.Q : ℝ) ^ 5 * (p : ℝ) ^ 2)) =
              ε / (16384 * (P.Q : ℝ) ^ 4 * (p : ℝ)) := by
            field_simp [show (P.Q : ℝ) ≠ 0 by positivity, show (p : ℝ) ≠ 0 by positivity]
            ring
          rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hε_pos, hQp]
        exact hm.trans h2
      have h2 : 2 * (P.Q : ℝ) * (p : ℝ) * η_s ≤ ε / 8 := by
        have hm := mul_le_mul_of_nonneg_left hηs_le (show 0 ≤ 2 * (P.Q : ℝ) * (p : ℝ) by positivity)
        have hsimp : 2 * (P.Q : ℝ) * (p : ℝ) * (ε / (16 * (P.Q : ℝ) * (p : ℝ))) = ε / 8 := by
          field_simp [show (P.Q : ℝ) ≠ 0 by positivity, show (p : ℝ) ≠ 0 by positivity]
          ring
        exact hm.trans_eq hsimp
      have h3 : (p : ℝ) * η₀ ≤ ε / 8 := by
        have hm := mul_le_mul_of_nonneg_left hη₀_le (show (0 : ℝ) ≤ p by positivity)
        have hsimp : (p : ℝ) * (ε / (128 * (P.Q : ℝ) * (p : ℝ) ^ 2)) =
            ε / (128 * (P.Q : ℝ) * (p : ℝ)) := by
          field_simp [show (p : ℝ) ≠ 0 by positivity]
        have hle : ε / (128 * (P.Q : ℝ) * (p : ℝ)) ≤ ε / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hε_pos, h1_ge_Qp]
        exact (hm.trans_eq hsimp).trans hle
      linarith only [h1, h2, h3, hε_pos]
    have hηs_nn : 0 ≤ η_s := by dsimp [η_s]; positivity
    have hη₀_nn : 0 ≤ η₀ := by dsimp [η₀]; positivity
    have hQ_nn : 0 ≤ (P.Q : ℝ) := by linarith only [hQ1]
    have hp_nn : 0 ≤ (p : ℝ) := by linarith only [hp1]
    have hp1_bd : |signedReal b (scaleGradWord S sc.2 g_w) - signedReal b g_w * real b sc.2| * z j ≤
        4 * (P.Q : ℝ) * (p : ℝ) * δ * SmoothClip.clip p t := by
      have ha := mul_le_mul_of_nonneg_right hterm1 (hz j).le
      have hb1 := mul_le_mul (mul_le_mul_of_nonneg_left hsc2_le hδ0) hgw_z
        (mul_nonneg (abs_nonneg _) (hz j).le) (mul_nonneg hδ0 (mul_nonneg (by norm_num) hs_nn))
      have hc1 := mul_le_mul_of_nonneg_left hs_cost
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hQ_nn) hδ0)
      have he1 : δ * (|signedReal b g_w| * real b sc.2) * z j =
          δ * real b sc.2 * (|signedReal b g_w| * z j) := by ring
      have he2 : δ * (2 * s_ex) * (2 * (P.Q : ℝ) * c.cost z) =
          4 * (P.Q : ℝ) * δ * (s_ex * c.cost z) := by ring
      have he3 : 4 * (P.Q : ℝ) * δ * ((p : ℝ) * SmoothClip.clip p t) =
          4 * (P.Q : ℝ) * (p : ℝ) * δ * SmoothClip.clip p t := by ring
      linarith only [ha, hb1, hc1, he1, he2, he3]
    have hp2_bd : |signedReal b g_w| * |real b sc.2 - s_ex| * z j ≤
        2 * (P.Q : ℝ) * (p : ℝ) * η_s * SmoothClip.clip p t := by
      have hb1 := mul_le_mul hslp_final hgw_z
        (mul_nonneg (abs_nonneg _) (hz j).le) (mul_nonneg hηs_nn hs_nn)
      have hc1 := mul_le_mul_of_nonneg_left hs_cost
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hQ_nn) hηs_nn)
      have he1 : |signedReal b g_w| * |real b sc.2 - s_ex| * z j =
          |real b sc.2 - s_ex| * (|signedReal b g_w| * z j) := by ring
      have he2 : η_s * s_ex * (2 * (P.Q : ℝ) * c.cost z) =
          2 * (P.Q : ℝ) * η_s * (s_ex * c.cost z) := by ring
      have he3 : 2 * (P.Q : ℝ) * η_s * ((p : ℝ) * SmoothClip.clip p t) =
          2 * (P.Q : ℝ) * (p : ℝ) * η_s * SmoothClip.clip p t := by ring
      linarith only [hb1, hc1, he1, he2, he3]
    have hp3_bd : s_ex * |signedReal b g_w - costGrad c.cost z j| * z j ≤
        (p : ℝ) * η₀ * SmoothClip.clip p t := by
      have hbg : |signedReal b g_w - costGrad c.cost z j| * z j ≤ η₀ * c.cost z := by
        rw [← hgw_val]; exact hbase_acc.2 j
      have hb1 := mul_le_mul_of_nonneg_left hbg hs_nn
      have hc1 := mul_le_mul_of_nonneg_left hs_cost hη₀_nn
      have he1 : s_ex * |signedReal b g_w - costGrad c.cost z j| * z j =
          s_ex * (|signedReal b g_w - costGrad c.cost z j| * z j) := by ring
      have he2 : s_ex * (η₀ * c.cost z) = η₀ * (s_ex * c.cost z) := by ring
      have he3 : η₀ * ((p : ℝ) * SmoothClip.clip p t) = (p : ℝ) * η₀ * SmoothClip.clip p t := by ring
      linarith only [hb1, hc1, he1, he2, he3]
    have hcn : 0 ≤ SmoothClip.clip p t := SmoothClip.nonneg p ht_pos.le
    calc |signedReal b (scaleGradWord S sc.2 g_w) - s_ex * costGrad c.cost z j| * z j
        ≤ (|signedReal b (scaleGradWord S sc.2 g_w) - signedReal b g_w * real b sc.2| +
            |signedReal b g_w| * |real b sc.2 - s_ex| +
            s_ex * |signedReal b g_w - costGrad c.cost z j|) * z j := hmul_z
      _ = |signedReal b (scaleGradWord S sc.2 g_w) - signedReal b g_w * real b sc.2| * z j +
          |signedReal b g_w| * |real b sc.2 - s_ex| * z j +
          s_ex * |signedReal b g_w - costGrad c.cost z j| * z j := by ring
      _ ≤ (4 * (P.Q : ℝ) * (p : ℝ) * δ + 2 * (P.Q : ℝ) * (p : ℝ) * η_s + (p : ℝ) * η₀) *
            SmoothClip.clip p t := by
          have heq : (4 * (P.Q : ℝ) * (p : ℝ) * δ + 2 * (P.Q : ℝ) * (p : ℝ) * η_s + (p : ℝ) * η₀) *
              SmoothClip.clip p t =
              4 * (P.Q : ℝ) * (p : ℝ) * δ * SmoothClip.clip p t +
              2 * (P.Q : ℝ) * (p : ℝ) * η_s * SmoothClip.clip p t +
              (p : ℝ) * η₀ * SmoothClip.clip p t := by ring
          linarith only [hp1_bd, hp2_bd, hp3_bd, heq]
      _ ≤ ε * SmoothClip.clip p t := mul_le_mul_of_nonneg_right hcoeff_sum hcn

end BlockFlow.Word.Applications.High

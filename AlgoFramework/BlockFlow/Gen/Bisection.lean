import Mathlib
import BlockFlow.Core.Scale

/-!
# Bisection, integer ceilings and ceiling logarithms (PLAN G8)

The block-convex-flow algorithm needs three scalar search primitives, all of
which run in logarithmic time in the scale `R`:

1. **Monotone bisection** on a linearly ordered field (§3 Lemma 3.1): find the
   boundary of a downward-closed predicate to any tolerance in
   `O(log(range/tol))` steps.
2. **Integer ceiling** by binary search over a polynomial range (§4 Lemma 4.1,
   §5.2 "compute integer ceilings by binary search over polynomial ranges").
3. **Ceiling logarithm** `⌈log₂ n⌉` by doubling powers of two and comparing
   (§5.2 "integer logarithm ceilings by comparing powers of two").

Every cost is stated in the `BlockFlow.Core.Scale` language (`PolylogIn R`) so
downstream modules conclude `O(log R)` work uniformly over all instances.

Frozen (task G8, statement stage). Proofs are `sorry` pending the proof stage.
-/

namespace BlockFlow.Gen.Bisection

open Real

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-! ## Monotone bisection -/

/-- The midpoint of an interval. -/
def mid (lo hi : 𝕜) : 𝕜 := (lo + hi) / 2

/-- `P` is downward closed (antitone): once true at `y` it stays true at every
`x ≤ y`. The set `{x | P x}` is an initial segment `(-∞, x*]`; equivalently
`¬P` is upward closed. This is the shape of a threshold predicate. -/
def DownwardClosed (P : 𝕜 → Prop) : Prop :=
  ∀ ⦃x y : 𝕜⦄, x ≤ y → P y → P x

/-- One bisection step on the interval `[lo, hi]` with downward-closed predicate
`P`: if the midpoint satisfies `P` keep the right half, otherwise the left half.
The two endpoint facts `P lo` and `¬P hi` are preserved by the step. -/
def bisectStep (P : 𝕜 → Prop) [DecidablePred P] (I : 𝕜 × 𝕜) : 𝕜 × 𝕜 :=
  let m := mid I.1 I.2
  if P m then (m, I.2) else (I.1, m)

/-- `n` halvings of `[lo, hi]` under `P`, returning the final interval. -/
def bisectInterval (lo hi : 𝕜) (P : 𝕜 → Prop) [DecidablePred P] (n : ℕ) : 𝕜 × 𝕜 :=
  (bisectStep P)^[n] (lo, hi)

/-- Monotone bisection: `n` halvings of `[lo, hi]`, returning the lower endpoint
of the final interval (§3 Lemma 3.1). -/
def bisect (lo hi : 𝕜) (P : 𝕜 → Prop) [DecidablePred P] (n : ℕ) : 𝕜 :=
  (bisectInterval lo hi P n).1

/-- The lower endpoint always satisfies `P`. -/
-- Sketch: Induction on n with `Function.iterate_succ_apply'`; bisectStep keeps the first component or replaces it by m only when P m.
theorem bisectInterval_lower (lo hi : 𝕜) (P : 𝕜 → Prop) [DecidablePred P] (n : ℕ)
    (hlo : P lo) : P (bisectInterval lo hi P n).1 := by
  induction n with
  | zero => simpa [bisectInterval] using hlo
  | succ n ih =>
    rw [bisectInterval, Function.iterate_succ_apply']
    rw [bisectInterval] at ih
    simp only [bisectStep]
    split_ifs with h
    · exact h
    · exact ih

/-- The upper endpoint never satisfies `P`. -/
-- Sketch: Same induction; second component replaced by m only when ¬P m.
theorem bisectInterval_upper (lo hi : 𝕜) (P : 𝕜 → Prop) [DecidablePred P] (n : ℕ)
    (hhi : ¬ P hi) : ¬ P (bisectInterval lo hi P n).2 := by
  induction n with
  | zero => simpa [bisectInterval] using hhi
  | succ n ih =>
    rw [bisectInterval, Function.iterate_succ_apply']
    rw [bisectInterval] at ih
    simp only [bisectStep]
    split_ifs with h
    · exact ih
    · exact h

/-- Bisection stays inside `[lo, hi]`. -/
-- Sketch: Strengthen to lo ≤ I.1 ≤ I.2 ≤ hi; induction; mid between endpoints (`add_halves`, linarith).
theorem bisectInterval_mem (lo hi : 𝕜) (P : 𝕜 → Prop) [DecidablePred P] (n : ℕ)
    (hleh : lo ≤ hi) :
    lo ≤ (bisectInterval lo hi P n).1 ∧ (bisectInterval lo hi P n).2 ≤ hi := by
  have hmain : lo ≤ (bisectInterval lo hi P n).1 ∧
      (bisectInterval lo hi P n).1 ≤ (bisectInterval lo hi P n).2 ∧
      (bisectInterval lo hi P n).2 ≤ hi := by
    induction n with
    | zero => simp only [bisectInterval, Function.iterate_zero, id_eq]; exact ⟨le_rfl, hleh, le_rfl⟩
    | succ n ih =>
      rw [bisectInterval, Function.iterate_succ_apply']
      rw [bisectInterval] at ih
      obtain ⟨h1, h2, h3⟩ := ih
      simp only [bisectStep, mid]
      split_ifs with h
      · refine ⟨?_, ?_, h3⟩ <;> linarith
      · refine ⟨h1, ?_, ?_⟩ <;> linarith
  exact ⟨hmain.1, hmain.2.2⟩

/-- Each halving step halves the width exactly. -/
-- Sketch: Induction; each step width becomes (I.2 - I.1)/2 in both branches (unfold mid; ring); pow_succ; field_simp.
theorem bisectInterval_width (lo hi : 𝕜) (P : 𝕜 → Prop) [DecidablePred P] (n : ℕ) :
    (bisectInterval lo hi P n).2 - (bisectInterval lo hi P n).1 = (hi - lo) / (2 ^ n : 𝕜) := by
  induction n with
  | zero => simp [bisectInterval]
  | succ n ih =>
    rw [bisectInterval, Function.iterate_succ_apply']
    rw [bisectInterval] at ih
    simp only [bisectStep]
    have h2 : (2 : 𝕜) ≠ 0 := by norm_num
    split_ifs with h
    · have hm : ((bisectStep P)^[n] (lo, hi)).2 - mid ((bisectStep P)^[n] (lo, hi)).1
          ((bisectStep P)^[n] (lo, hi)).2 = (((bisectStep P)^[n] (lo, hi)).2 -
          ((bisectStep P)^[n] (lo, hi)).1) / 2 := by rw [mid]; ring
      rw [hm, ih, pow_succ]
      field_simp
    · have hm : mid ((bisectStep P)^[n] (lo, hi)).1 ((bisectStep P)^[n] (lo, hi)).2 -
          ((bisectStep P)^[n] (lo, hi)).1 = (((bisectStep P)^[n] (lo, hi)).2 -
          ((bisectStep P)^[n] (lo, hi)).1) / 2 := by rw [mid]; ring
      rw [hm, ih, pow_succ]
      field_simp

/-- Bisection finds the boundary of a downward-closed predicate `P` to tolerance
`tol` in `n` steps, provided `(hi - lo)/2^n ≤ tol` (§3 Lemma 3.1). The returned
point `bisect lo hi P n` satisfies `P` and no point `tol` to its right does. -/
-- Sketch: lower endpoint satisfies P (bisectInterval_lower). Upper u satisfies ¬P and u - l = (hi-lo)/2^n ≤ tol, so u ≤ l + tol; if P (l + tol) then P u by DownwardClosed, contradiction.
theorem bisect_finds (lo hi tol : 𝕜) (P : 𝕜 → Prop) [DecidablePred P]
    (hP : DownwardClosed P) (hlo : P lo) (hhi : ¬ P hi) (hleh : lo ≤ hi) (htol : 0 < tol)
    (n : ℕ) (hn : (hi - lo) / (2 ^ n : 𝕜) ≤ tol) :
    P (bisect lo hi P n) ∧ ¬ P (bisect lo hi P n + tol) := by
  have hl := bisectInterval_lower lo hi P n hlo
  have hu := bisectInterval_upper lo hi P n hhi
  have hw := bisectInterval_width lo hi P n
  have hb : bisect lo hi P n = (bisectInterval lo hi P n).1 := rfl
  refine ⟨by simpa [bisect] using hl, ?_⟩
  intro hptol
  apply hu
  apply hP _ hptol
  have hdiff : (bisectInterval lo hi P n).2 - (bisectInterval lo hi P n).1 ≤ tol := by
    rw [hw]; exact hn
  linarith

/-! ## Step count and the `O(log R)` guarantee -/

/-- Number of bisection steps needed to reach tolerance `tol` on a range of width
`r`: the ceiling of `log₂(r / tol)`, computed by the ceiling primitives. -/
noncomputable def bisectSteps (r tol : ℝ) : ℕ := Nat.clog 2 (Nat.ceil (r / tol))

/-- `bisectSteps` steps suffice: halving the range `r` that many times reaches
`tol`. -/
-- Sketch: If r = 0 trivial. Else 2^(clog 2 ⌈r/tol⌉) ≥ ⌈r/tol⌉ ≥ r/tol (`Nat.le_pow_clog`, `Nat.le_ceil`), so r / 2^… ≤ tol (`div_le_iff₀`).
theorem bisectSteps_spec (r tol : ℝ) (hr : 0 ≤ r) (htol : 0 < tol) :
    r / (2 ^ bisectSteps r tol : ℝ) ≤ tol := by
  have hpow : r / tol ≤ (2 ^ bisectSteps r tol : ℝ) := by
    have h1 : r / tol ≤ (Nat.ceil (r / tol) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (r / tol) ≤ 2 ^ Nat.clog 2 (Nat.ceil (r / tol)) :=
      Nat.le_pow_clog (by norm_num) _
    have h3 : (Nat.ceil (r / tol) : ℝ) ≤ (2 ^ Nat.clog 2 (Nat.ceil (r / tol)) : ℝ) := by
      exact_mod_cast h2
    exact le_trans h1 h3
  have h2pos : (0 : ℝ) < (2 ^ bisectSteps r tol : ℝ) := by positivity
  have hmul : r ≤ (2 ^ bisectSteps r tol : ℝ) * tol := by
    have h := mul_le_mul_of_nonneg_right hpow (le_of_lt htol)
    rwa [div_mul_cancel₀ r (ne_of_gt htol)] at h
  rw [div_le_iff₀ h2pos]
  linarith

private lemma clog_two_le_log_two_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n).succ := Nat.lt_pow_succ_log_self (by norm_num) n
  have hle : n ≤ 2 ^ (Nat.log 2 n + 1) := by
    simpa [Nat.succ_eq_add_one] using le_of_lt hlt
  exact Nat.clog_le_of_le_pow hle

private lemma clog_two_real_le_logb (n : ℕ) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
  have h := clog_two_le_log_two_add_one n
  have hcast : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast h
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.log2_le_logb n
    rwa [Nat.log2_eq_log_two] at h
  linarith

/-- The number of bisection steps is polylogarithmic in `R` when the range is
polynomial in `R` and the tolerance is inverse polynomial in `R` (§3, §4, §5.2). -/
-- Sketch: r/tol ≤ R^(a+b) (PolyIn r, InvPolyIn tol); clog 2 ⌈x⌉ ≤ log₂ x + 2 for x ≥ 1 and ≤ 1 otherwise; logb 2 (base^c) = c·logb 2 base; take C = a+b+2, exponent 1 (use one_le_logb_base).
theorem bisectSteps_polylog {ι : Type*} {R : ι → ℝ} {r tol : ι → ℝ}
    (hr : PolyIn R r) (hr0 : ∀ i, 0 ≤ r i) (ht : InvPolyIn R tol) :
    PolylogIn R (fun i => (bisectSteps (r i) (tol i) : ℝ)) := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨c, hc⟩ := ht
  refine ⟨a + c + 2, 1, fun i => ?_⟩
  have hbase2 : 2 ≤ base R i := two_le_base R i
  have hbasepos : 0 < base R i := lt_of_lt_of_le (by norm_num) hbase2
  have hL : 1 ≤ logb 2 (base R i) := one_le_logb_base R i
  have hL0 : 0 ≤ logb 2 (base R i) := le_trans (by norm_num) hL
  have hprod := hc i
  have hbpowpos : 0 < base R i ^ c := pow_pos hbasepos c
  have htolpos : 0 < tol i := by
    by_contra h
    have hle : tol i ≤ 0 := le_of_not_gt h
    have : tol i * base R i ^ c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hbpowpos)
    linarith
  have hrle : r i ≤ base R i ^ a := ha i
  have hinv : 1 / tol i ≤ base R i ^ c := by
    rw [div_le_iff₀ htolpos]
    simpa [one_mul, mul_comm] using hprod
  have hratio : r i / tol i ≤ base R i ^ (a + c) := by
    calc r i / tol i = r i * (1 / tol i) := by ring
      _ ≤ base R i ^ a * base R i ^ c :=
          mul_le_mul hrle hinv (by positivity) (pow_nonneg (le_of_lt hbasepos) a)
      _ = base R i ^ (a + c) := by rw [← pow_add]
  have hlog2 : logb 2 (2 * base R i ^ (a + c)) =
      1 + ((a + c : ℕ) : ℝ) * logb 2 (base R i) := by
    rw [Real.logb_mul (by norm_num) (ne_of_gt (pow_pos hbasepos (a + c))),
      Real.logb_self_eq_one (by norm_num), Real.logb_pow]
  by_cases hz : Nat.ceil (r i / tol i) = 0
  · unfold bisectSteps
    dsimp only
    rw [hz]
    simp only [Nat.clog_zero_right, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by simpa using hL0)
  · have hx0 : 0 ≤ r i / tol i := div_nonneg (hr0 i) (le_of_lt htolpos)
    have hceil : (Nat.ceil (r i / tol i) : ℝ) ≤ 2 * base R i ^ (a + c) := by
      have hlt := Nat.ceil_lt_add_one hx0
      have hpow1 : 1 ≤ base R i ^ (a + c) :=
        one_le_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 2) hbase2)
      linarith
    have hceilpos : 0 < (Nat.ceil (r i / tol i) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hz
    have hlogmono : logb 2 (Nat.ceil (r i / tol i) : ℝ) ≤
        logb 2 (2 * base R i ^ (a + c)) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hceilpos hceil
    have hclog := clog_two_real_le_logb (Nat.ceil (r i / tol i))
    unfold bisectSteps
    dsimp only
    calc (Nat.clog 2 (Nat.ceil (r i / tol i)) : ℝ)
        ≤ logb 2 (Nat.ceil (r i / tol i) : ℝ) + 1 := hclog
      _ ≤ logb 2 (2 * base R i ^ (a + c)) + 1 := by linarith
      _ = (1 + ((a + c : ℕ) : ℝ) * logb 2 (base R i)) + 1 := by rw [hlog2]
      _ ≤ ((a + c + 2 : ℕ) : ℝ) * logb 2 (base R i) ^ 1 := by
          rw [pow_one]; push_cast; nlinarith [hL]

/-! ## Integer ceiling by binary search -/

/-- One binary-search step for the least `n ∈ [lo, hi]` with `x ≤ (n : 𝕜)`,
maintaining the invariant `(lo : 𝕜) < x ≤ (hi : 𝕜)` and `lo < hi`. Returns the
upper endpoint once `fuel` is exhausted. -/
def ceilSearch (x : 𝕜) (lo hi : ℕ) (fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => hi
  | fuel + 1 =>
    let m := (lo + hi) / 2
    if (m : 𝕜) < x then ceilSearch x m hi fuel else ceilSearch x lo m fuel

/-- The integer ceiling of `x` within `[0, N]`: the least `n ≤ N` with
`x ≤ (n : 𝕜)`, found by binary search (§4 Lemma 4.1). If `x ≤ 0` the answer is
`0` without any search. -/
def ceilWithin (x : 𝕜) (N : ℕ) : ℕ :=
  if (0 : 𝕜) < x then ceilSearch x 0 N (Nat.clog 2 (N + 1) + 1) else 0

/-- Cost of `ceilWithin`: `⌈log₂(N+1)⌉ + 1` comparisons. -/
def ceilWithinCost (N : ℕ) : ℕ := Nat.clog 2 (N + 1) + 1

private theorem ceilSearch_le (x : 𝕜) (lo hi fuel : ℕ) (hlo : lo ≤ hi) :
    ceilSearch x lo hi fuel ≤ hi := by
  induction fuel generalizing lo hi with
  | zero => simp [ceilSearch]
  | succ fuel ih =>
    simp only [ceilSearch]
    split_ifs with h
    · exact ih ((lo + hi) / 2) hi (by omega)
    · have hlo' : lo ≤ (lo + hi) / 2 := by omega
      have hm : (lo + hi) / 2 ≤ hi := by omega
      exact le_trans (ih lo ((lo + hi) / 2) hlo') hm

/-- `ceilWithin x N` is always at most `N`. -/
-- Sketch: ceilSearch returns hi or recurses with hi' ≤ hi (m ≤ hi since lo ≤ hi... strengthen: result ≤ hi for any lo ≤ hi; m = (lo+hi)/2 ≤ hi). Induction on fuel.
theorem ceilWithin_le (x : 𝕜) (N : ℕ) : ceilWithin x N ≤ N := by
  unfold ceilWithin
  split_ifs with h
  · exact ceilSearch_le x 0 N _ (Nat.zero_le N)
  · exact Nat.zero_le N

private theorem ceilSearch_spec (x : 𝕜) (lo hi fuel : ℕ)
    (hlo : (lo : 𝕜) < x) (hhi : x ≤ (hi : 𝕜)) :
    x ≤ (ceilSearch x lo hi fuel : 𝕜) := by
  induction fuel generalizing lo hi with
  | zero => simpa [ceilSearch] using hhi
  | succ fuel ih =>
    simp only [ceilSearch]
    split_ifs with h
    · exact ih ((lo + hi) / 2) hi h hhi
    · have hm : x ≤ (((lo + hi) / 2 : ℕ) : 𝕜) := le_of_not_gt h
      exact ih lo ((lo + hi) / 2) hlo hm

/-- `ceilWithin` rounds up: its value is at least `x`. -/
-- Sketch: Invariant for ceilSearch: (lo:𝕜) < x ≤ hi ⇒ x ≤ result (induction on fuel; m < x goes right, else x ≤ m goes left). Case x ≤ 0: result 0 ≥ x.
theorem ceilWithin_spec (x : 𝕜) (N : ℕ) (hN : x ≤ (N : 𝕜)) :
    x ≤ (ceilWithin x N : 𝕜) := by
  unfold ceilWithin
  split_ifs with h
  · have h0 : ((0 : ℕ) : 𝕜) < x := by simpa using h
    exact ceilSearch_spec x 0 N _ h0 hN
  · have hle : x ≤ 0 := le_of_not_gt h
    simpa using hle

private theorem clog_two_half_drop (d : ℕ) (hd : 2 ≤ d) :
    Nat.clog 2 ((d + 1) / 2) ≤ Nat.clog 2 d - 1 := by
  have hk : 1 ≤ Nat.clog 2 d := by
    have hd1 : 1 < d := by omega
    exact Nat.clog_pos (by norm_num) hd1
  have hdle : d + 1 ≤ 2 ^ Nat.clog 2 d + 1 :=
    Nat.add_le_add_right (Nat.le_pow_clog (by norm_num) d) 1
  have hhalf : (d + 1) / 2 ≤ 2 ^ (Nat.clog 2 d - 1) := by
    have hexp : Nat.clog 2 d - 1 + 1 = Nat.clog 2 d := Nat.sub_add_cancel hk
    have hpow : 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d - 1) := by
      calc 2 ^ Nat.clog 2 d = 2 ^ (Nat.clog 2 d - 1 + 1) := by rw [hexp]
        _ = 2 ^ (Nat.clog 2 d - 1) * 2 := by
            simpa [Nat.succ_eq_add_one] using Nat.pow_succ 2 (Nat.clog 2 d - 1)
        _ = 2 * 2 ^ (Nat.clog 2 d - 1) := Nat.mul_comm _ _
    omega
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  exact hhalf

private theorem ceilSearch_min (x : 𝕜) (lo hi fuel : ℕ)
    (hfuel : Nat.clog 2 (hi - lo) ≤ fuel)
    (hlo : (lo : 𝕜) < x) (hhi : x ≤ (hi : 𝕜)) :
    x ≤ (ceilSearch x lo hi fuel : 𝕜) ∧
      ((ceilSearch x lo hi fuel - 1 : ℕ) : 𝕜) < x := by
  induction fuel generalizing lo hi with
  | zero =>
    have hlt : lo < hi := by
      by_contra h
      have hge : hi ≤ lo := le_of_not_gt h
      have hcast : (hi : 𝕜) ≤ (lo : 𝕜) := by exact_mod_cast hge
      linarith
    have hd : hi - lo ≤ 1 := by
      have h := hfuel
      rw [Nat.clog_le_iff_le_pow (by norm_num)] at h
      simpa using h
    have hhi_eq : hi = lo + 1 := by omega
    have hres : ceilSearch x lo hi 0 = hi := rfl
    rw [hres]
    refine ⟨hhi, ?_⟩
    have : hi - 1 = lo := by omega
    rw [this]
    exact hlo
  | succ fuel ih =>
    have hlt : lo < hi := by
      by_contra h
      have hge : hi ≤ lo := le_of_not_gt h
      have hcast : (hi : 𝕜) ≤ (lo : 𝕜) := by exact_mod_cast hge
      linarith
    simp only [ceilSearch]
    split_ifs with h
    · have hmlt : (lo + hi) / 2 < hi := by omega
      have hfuel' : Nat.clog 2 (hi - (lo + hi) / 2) ≤ fuel := by
        by_cases hd1 : hi - lo ≤ 1
        · have hdiff : hi - (lo + hi) / 2 ≤ 1 := by omega
          have hz : Nat.clog 2 (hi - (lo + hi) / 2) = 0 :=
            Nat.clog_of_right_le_one hdiff 2
          omega
        · have hd2 : 2 ≤ hi - lo := by omega
          have hdm : hi - (lo + hi) / 2 = (hi - lo + 1) / 2 := by omega
          rw [hdm]
          have hdrop := clog_two_half_drop (hi - lo) hd2
          omega
      exact ih ((lo + hi) / 2) hi hfuel' h hhi
    · have hm : x ≤ (((lo + hi) / 2 : ℕ) : 𝕜) := le_of_not_gt h
      have hfuel' : Nat.clog 2 ((lo + hi) / 2 - lo) ≤ fuel := by
        by_cases hd1 : hi - lo ≤ 1
        · have hdiff : (lo + hi) / 2 - lo ≤ 1 := by omega
          have hz : Nat.clog 2 ((lo + hi) / 2 - lo) = 0 :=
            Nat.clog_of_right_le_one hdiff 2
          omega
        · have hd2 : 2 ≤ hi - lo := by omega
          have hdm : (lo + hi) / 2 - lo = (hi - lo) / 2 := by omega
          rw [hdm]
          have hle : (hi - lo) / 2 ≤ ((hi - lo) + 1) / 2 := by omega
          have hdrop := clog_two_half_drop (hi - lo) hd2
          have hmono := Nat.clog_mono_right 2 hle
          omega
      exact ih lo ((lo + hi) / 2) hfuel' hlo hm

/-- `ceilWithin` is the least integer at least `x` (among `n ≤ N`). -/
-- Sketch: Invariant: lo < x and the result r satisfies (r - 1 : 𝕜) < x when fuel ≥ clog 2 (hi - lo) (interval shrinks to width 1). Prove `ceilSearch x lo hi f` with f ≥ Nat.clog 2 (hi - lo) returns the least n in (lo, hi] with x ≤ n; then k < r ⇒ k < x by minimality.
theorem ceilWithin_minimal (x : 𝕜) (N : ℕ) (hN : x ≤ (N : 𝕜)) {k : ℕ}
    (hk : k < ceilWithin x N) : (k : 𝕜) < x := by
  unfold ceilWithin at hk
  split_ifs at hk with h
  · have h0 : ((0 : ℕ) : 𝕜) < x := by simpa using h
    have hfuel : Nat.clog 2 (N - 0) ≤ Nat.clog 2 (N + 1) + 1 := by
      have hmono := Nat.clog_mono_right 2 (show N - 0 ≤ N + 1 by omega)
      omega
    have hmin := ceilSearch_min x 0 N _ hfuel h0 hN
    have hke : k ≤ ceilSearch x 0 N (Nat.clog 2 (N + 1) + 1) - 1 := by omega
    have hkcast : (k : 𝕜) ≤
        ((ceilSearch x 0 N (Nat.clog 2 (N + 1) + 1) - 1 : ℕ) : 𝕜) := by
      exact_mod_cast hke
    linarith [hmin.2]
  · omega

/-- The ceiling of `x` within `[0, N]` costs `⌈log₂(N+1)⌉ + 1` comparisons
(§4 "least integer at least this ratio by binary search"). -/
-- Sketch: ceilWithinCost N = clog 2 (N+1) + 1 ≤ logb 2 (N+1) + 2 ≤ c·logb 2 base + 3; C = c + 3, exponent 1.
theorem ceilWithin_polylog {ι : Type*} {R : ι → ℝ} {N : ι → ℕ}
    (hN : PolyIn R (fun i => (N i : ℝ))) :
    PolylogIn R (fun i => (ceilWithinCost (N i) : ℝ)) := by
  obtain ⟨a, ha⟩ := hN
  refine ⟨a + 3, 1, fun i => ?_⟩
  have hbasepos : 0 < base R i := lt_of_lt_of_le (by norm_num) (two_le_base R i)
  have hL : 1 ≤ logb 2 (base R i) := one_le_logb_base R i
  have hpow1 : 1 ≤ base R i ^ a :=
    one_le_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 2) (two_le_base R i))
  have hNle : ((N i : ℝ) + 1) ≤ 2 * base R i ^ a := by
    have h2 := ha i
    linarith
  have hcast : ((N i + 1 : ℕ) : ℝ) = (N i : ℝ) + 1 := by push_cast; ring
  have hpos : 0 < ((N i + 1 : ℕ) : ℝ) := by
    rw [hcast]; positivity
  have hlogmono : logb 2 ((N i + 1 : ℕ) : ℝ) ≤ logb 2 (2 * base R i ^ a) := by
    apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos
    rwa [hcast]
  have hlog2 : logb 2 (2 * base R i ^ a) =
      1 + (a : ℝ) * logb 2 (base R i) := by
    rw [Real.logb_mul (by norm_num) (ne_of_gt (pow_pos hbasepos a)),
      Real.logb_self_eq_one (by norm_num), Real.logb_pow]
  have hclog := clog_two_real_le_logb (N i + 1)
  unfold ceilWithinCost
  have hmain : (Nat.clog 2 (N i + 1) : ℝ) + 1 ≤
      ((a + 3 : ℕ) : ℝ) * logb 2 (base R i) ^ 1 := by
    rw [pow_one]
    have ha3 : ((a + 3 : ℕ) : ℝ) = (a : ℝ) + 3 := by push_cast; ring
    rw [ha3]
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith [hclog, hlogmono, hlog2, hL, ha0]
  simpa [Nat.cast_add] using hmain

/-! ## Ceiling logarithm by doubling -/

/-- One step of the doubling search: while the current power of two is below
the target `n`, double it and increment the count. The `fuel` bounds the number
of comparisons. -/
def ceilLog2Search (n p k : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 => if n ≤ p then k else ceilLog2Search n (2 * p) (k + 1) fuel

/-- `⌈log₂ n⌉`: the least `k` with `n ≤ 2^k` (§5.2 "integer logarithm ceilings by
comparing powers of two"). Computed by doubling powers of two from `1` and
comparing with `n`; fuel `n` suffices. -/
def ceilLog2 (n : ℕ) : ℕ := ceilLog2Search n 1 0 n

private theorem ceilLog2Search_spec (n p k fuel : ℕ) (hp : p = 2 ^ k)
    (hk : k ≤ Nat.clog 2 n) (hf : Nat.clog 2 n - k ≤ fuel) :
    ceilLog2Search n p k fuel = Nat.clog 2 n := by
  induction fuel generalizing p k with
  | zero =>
    have : Nat.clog 2 n ≤ k := by omega
    have : k = Nat.clog 2 n := le_antisymm hk this
    subst this
    rfl
  | succ fuel ih =>
    simp only [ceilLog2Search]
    split_ifs with h
    · have hclog : Nat.clog 2 n ≤ k := by
        apply Nat.clog_le_iff_le_pow (by norm_num) |>.2
        rw [← hp]
        exact h
      exact le_antisymm hk hclog
    · have hlt : p < n := Nat.lt_of_not_le h
      have hklt : k < Nat.clog 2 n := by
        rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
        rwa [← hp]
      have hp' : 2 * p = 2 ^ (k + 1) := by
        rw [hp, Nat.pow_succ, Nat.mul_comm]
      have hf' : Nat.clog 2 n - (k + 1) ≤ fuel := by omega
      exact ih (2 * p) (k + 1) hp' (by omega) hf'

/-- The doubling search agrees with Mathlib's ceiling binary logarithm. -/
-- Sketch: Generalize: ceilLog2Search n (2^k) k f = Nat.clog 2 n whenever 2^k ≤ ... and k ≤ clog 2 n and f ≥ clog 2 n - k (since n ≤ 2^(clog)); induction on f with `Nat.clog` characterization `Nat.le_pow_iff_clog_le`. Fuel n suffices since clog 2 n ≤ n.
theorem ceilLog2_eq_clog (n : ℕ) : ceilLog2 n = Nat.clog 2 n := by
  unfold ceilLog2
  apply ceilLog2Search_spec n 1 0 n
  · simp
  · exact Nat.zero_le _
  · have hle : Nat.clog 2 n ≤ n :=
      Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)
    simpa using hle

/-- `2^ceilLog2 n` reaches `n`. -/
-- Sketch: ceilLog2_eq_clog and `Nat.le_pow_clog` (needs 1 < 2).
theorem ceilLog2_spec (n : ℕ) : n ≤ 2 ^ ceilLog2 n := by
  rw [ceilLog2_eq_clog]
  exact Nat.le_pow_clog (by norm_num) n

/-- Below `ceilLog2 n`, no power of two reaches `n`. -/
-- Sketch: ceilLog2_eq_clog; `Nat.lt_pow_of_lt_clog`-style: k < clog 2 n ⇒ 2^k < n (`Nat.pow_lt_iff_lt_clog`).
theorem ceilLog2_min {n k : ℕ} (hk : k < ceilLog2 n) : 2 ^ k < n := by
  rw [ceilLog2_eq_clog] at hk
  exact Nat.pow_lt_of_lt_clog hk

/-- The ceiling logarithm is at most one more than the floor logarithm. -/
-- Sketch: clog 2 n ≤ log 2 n + 1 (`Nat.clog_le_log_add_one`-type lemma, search), and Nat.log2 = Nat.log 2 (`Nat.log2_eq_log_two`).
theorem ceilLog2_work (n : ℕ) : ceilLog2 n ≤ Nat.log2 n + 1 := by
  rw [ceilLog2_eq_clog, Nat.log2_eq_log_two]
  exact clog_two_le_log_two_add_one n

/-- `⌈log₂ n⌉` is polylogarithmic in `R` when `n` is polynomial in `R`. -/
-- Sketch: ceilLog2_work; Nat.log 2 n ≤ logb 2 n ≤ c·logb 2 base.
theorem ceilLog2_polylog {ι : Type*} {R : ι → ℝ} {n : ι → ℕ}
    (hn : PolyIn R (fun i => (n i : ℝ))) (hn1 : ∀ i, 1 ≤ n i) :
    PolylogIn R (fun i => (ceilLog2 (n i) : ℝ)) := by
  obtain ⟨a, ha⟩ := hn
  refine ⟨a + 1, 1, fun i => ?_⟩
  have hbasepos : 0 < base R i := lt_of_lt_of_le (by norm_num) (two_le_base R i)
  have hL : 1 ≤ logb 2 (base R i) := one_le_logb_base R i
  have hpos : 0 < (n i : ℝ) := by
    have hni : 0 < n i := lt_of_lt_of_le Nat.zero_lt_one (hn1 i)
    exact_mod_cast hni
  have hlogpoly : logb 2 (n i : ℝ) ≤ (a : ℝ) * logb 2 (base R i) := by
    calc logb 2 (n i : ℝ) ≤ logb 2 (base R i ^ a) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos (ha i)
      _ = (a : ℝ) * logb 2 (base R i) := by rw [Real.logb_pow]
  have hwork := ceilLog2_work (n i)
  have hcast : (ceilLog2 (n i) : ℝ) ≤ (Nat.log2 (n i) : ℝ) + 1 := by
    exact_mod_cast hwork
  have hlog2le : (Nat.log2 (n i) : ℝ) ≤ logb 2 (n i : ℝ) :=
    Real.log2_le_logb (n i)
  rw [pow_one]
  push_cast
  nlinarith [hcast, hlog2le, hlogpoly, hL]

end BlockFlow.Gen.Bisection

import Mathlib
import Engine.BasicChance

/-!
# Taking a branch of probability `p` with fair bits (PLAN G9)

Paper §5.2 'Sampling': "To take a branch of probability p, start with [0,1] and
repeatedly choose a half by a fair bit. Take the branch if the right endpoint is
at most p and skip it if the left endpoint is at least p. After t bits the
probability of remaining undecided is at most 2^{-t}."

This module realizes that procedure as a pure function of a fair-bit tape
(`List Bool`), with three public guarantees:

* **Pathwise** (`branch_correct`): on every tape the answer is *certified or
  absent* — `some true` means the whole dyadic interval lies at or below `p`,
  `some false` means it lies at or above `p`, and `none` is an explicit abort.
* **Failure** (`branch_failure`): over `t` independent fair bits the probability
  of aborting (remaining undecided after `t` bits) is at most `2⁻ᵗ`.
* **Exactness** (`branch_take_prob`, `branch_take_ge`): the law is exact on the
  non-abort event — the take-probability is the floor of `p · 2ᵗ` over `2ᵗ`,
  so `p` is attained up to the (bounded) abort mass.

Probabilities are exact rationals (the framework's `Engine.Independent.Law`).
The procedure reads at most `t` bits and does `O(t)` rational additions and
comparisons; it is a leaf primitive for `Rbcd.Sampler` (PLAN R3).
-/

namespace BlockFlow.Gen.FairBranch

open Engine.Independent

/-- One interval-halving step driven by a fair bit. A `false` bit selects the
left half, a `true` bit the right half. -/
def halve (b : Bool) (I : ℚ × ℚ) : ℚ × ℚ :=
  if b then ((I.1 + I.2) / 2, I.2) else (I.1, (I.1 + I.2) / 2)

/-- The dyadic interval reached by reading the bits of `xs` (most significant
first), starting from `[0,1]`. -/
def interval (xs : List Bool) : ℚ × ℚ :=
  xs.foldl (fun I b => halve b I) (0, 1)

/-- The decision on a dyadic interval: take the branch when the whole interval
lies at or below `p`, skip when it lies at or above `p`, and otherwise stay
undecided. -/
def decide (p : ℚ) (I : ℚ × ℚ) : Option Bool :=
  if I.2 ≤ p then some true else if p ≤ I.1 then some false else none

/-- Take a branch of probability `p` using at most `t` fair bits: read the first
`t` bits of the tape, then decide on the resulting dyadic interval. `some true`
takes the branch, `some false` skips it, and `none` aborts (still undecided). -/
def branch (p : ℚ) (t : ℕ) (xs : List Bool) : Option Bool :=
  decide p (interval (xs.take t))

/-- The uniform law on one fair bit. -/
def fair : Law Bool := Law.uniform Bool

private lemma halve_scale_false (b : Bool) (I : ℚ × ℚ) :
    halve b (I.1 / 2, I.2 / 2) =
      ((halve b I).1 / 2, (halve b I).2 / 2) := by
  cases b <;> dsimp [halve] <;> ext <;> ring

private lemma halve_scale_true (b : Bool) (I : ℚ × ℚ) :
    halve b ((1 + I.1) / 2, (1 + I.2) / 2) =
      ((1 + (halve b I).1) / 2, (1 + (halve b I).2) / 2) := by
  cases b <;> dsimp [halve] <;> ext <;> ring

private lemma interval_append_singleton (xs : List Bool) (b : Bool) :
    interval (xs ++ [b]) = halve b (interval xs) := by
  unfold interval
  rw [List.foldl_append]
  simp

private lemma interval_cons_false (xs : List Bool) :
    interval (false :: xs) = ((interval xs).1 / 2, (interval xs).2 / 2) := by
  induction xs using List.reverseRecOn with
  | nil => simp [interval, halve]
  | append_singleton xs b ih =>
    have hlist : false :: (xs ++ [b]) = (false :: xs) ++ [b] := by simp
    calc
      interval (false :: (xs ++ [b]))
          = interval ((false :: xs) ++ [b]) := by rw [hlist]
      _ = halve b (interval (false :: xs)) := interval_append_singleton _ _
      _ = halve b ((interval xs).1 / 2, (interval xs).2 / 2) := by rw [ih]
      _ = ((halve b (interval xs)).1 / 2, (halve b (interval xs)).2 / 2) :=
          halve_scale_false b (interval xs)
      _ = ((interval (xs ++ [b])).1 / 2, (interval (xs ++ [b])).2 / 2) := by
          rw [interval_append_singleton]

private lemma interval_cons_true (xs : List Bool) :
    interval (true :: xs) = (((1 + (interval xs).1) / 2), ((1 + (interval xs).2) / 2)) := by
  induction xs using List.reverseRecOn with
  | nil => simp [interval, halve]
  | append_singleton xs b ih =>
    have hlist : true :: (xs ++ [b]) = (true :: xs) ++ [b] := by simp
    calc
      interval (true :: (xs ++ [b]))
          = interval ((true :: xs) ++ [b]) := by rw [hlist]
      _ = halve b (interval (true :: xs)) := interval_append_singleton _ _
      _ = halve b ((1 + (interval xs).1) / 2, (1 + (interval xs).2) / 2) := by rw [ih]
      _ = ((1 + (halve b (interval xs)).1) / 2, (1 + (halve b (interval xs)).2) / 2) :=
          halve_scale_true b (interval xs)
      _ = (((1 + (interval (xs ++ [b])).1) / 2), ((1 + (interval (xs ++ [b])).2) / 2)) := by
          rw [interval_append_singleton]

private lemma decide_scale_false (p : ℚ) (I : ℚ × ℚ) :
    decide p (I.1 / 2, I.2 / 2) = decide (2 * p) I := by
  unfold decide
  by_cases h1 : I.2 / 2 ≤ p
  · have h1' : I.2 ≤ 2 * p := by linarith
    simp [h1, h1']
  · have h1' : ¬ I.2 ≤ 2 * p := by linarith
    by_cases h2 : p ≤ I.1 / 2
    · have h2' : 2 * p ≤ I.1 := by linarith
      simp [h1, h1', h2, h2']
    · have h2' : ¬ 2 * p ≤ I.1 := by linarith
      simp [h1, h1', h2, h2']

private lemma decide_scale_true (p : ℚ) (I : ℚ × ℚ) :
    decide p ((1 + I.1) / 2, (1 + I.2) / 2) = decide (2 * p - 1) I := by
  unfold decide
  by_cases h1 : (1 + I.2) / 2 ≤ p
  · have h1' : I.2 ≤ 2 * p - 1 := by linarith
    simp [h1, h1']
  · have h1' : ¬ I.2 ≤ 2 * p - 1 := by linarith
    by_cases h2 : p ≤ (1 + I.1) / 2
    · have h2' : 2 * p - 1 ≤ I.1 := by linarith
      simp [h1, h1', h2, h2']
    · have h2' : ¬ 2 * p - 1 ≤ I.1 := by linarith
      simp [h1, h1', h2, h2']

private lemma branch_cons_false (p : ℚ) (t : ℕ) (xs : List Bool) :
    branch p (t + 1) (false :: xs) = branch (2 * p) t xs := by
  unfold branch
  rw [List.take_succ_cons, interval_cons_false]
  exact decide_scale_false p (interval (xs.take t))

private lemma branch_cons_true (p : ℚ) (t : ℕ) (xs : List Bool) :
    branch p (t + 1) (true :: xs) = branch (2 * p - 1) t xs := by
  unfold branch
  rw [List.take_succ_cons, interval_cons_true]
  exact decide_scale_true p (interval (xs.take t))

/-- A halving step keeps the interval ordered and inside `[0,1]`. -/
-- Sketch: unfold halve; cases b; constructor/linarith with the midpoint between lo and hi.
theorem halve_mem (b : Bool) {lo hi : ℚ} (h0 : 0 ≤ lo) (hlo : lo ≤ hi) (h1 : hi ≤ 1) :
    let I := halve b (lo, hi); 0 ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ 1 := by
  cases b <;> dsimp [halve]
  · exact ⟨h0, ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨by nlinarith, ⟨by nlinarith, h1⟩⟩

/-- Every reached interval is ordered and inside `[0,1]`. -/
-- Sketch: Generalize the fold start: prove for any start interval inside [0,1] by induction on xs (List.foldl_cons) using halve_mem.
theorem interval_mem (xs : List Bool) :
    let I := interval xs; 0 ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ 1 := by
  induction xs using List.reverseRecOn with
  | nil => simp [interval]
  | append_singleton xs b ih =>
    rw [interval, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact halve_mem b ih.1 ih.2.1 ih.2.2

/-- A halving step halves the width of an interval. -/
-- Sketch: unfold halve; cases b; ring.
theorem halve_width (b : Bool) (I : ℚ × ℚ) :
    (halve b I).2 - (halve b I).1 = (I.2 - I.1) / 2 := by
  cases b <;> dsimp [halve] <;> ring

/-- Each bit halves the width, so after `xs` the width is `2^(-|xs|)`. -/
-- Sketch: Generalize: foldl from I gives width (I.2 - I.1)/2^|xs| (induction, halve_width, pow_succ); start width 1.
theorem interval_width (xs : List Bool) :
    (interval xs).2 - (interval xs).1 = 1 / (2 : ℚ) ^ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp [interval]
  | append_singleton xs b ih =>
    unfold interval
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    change (halve b (interval xs)).2 - (halve b (interval xs)).1 =
      1 / (2 : ℚ) ^ (xs ++ [b]).length
    rw [halve_width, ih, List.length_append, List.length_singleton, pow_succ]
    ring

private lemma branch_of_nonpos {p : ℚ} (hp : p ≤ 0) (t : ℕ) (xs : List Bool) :
    branch p t xs = some false := by
  dsimp [branch]
  set I := interval (xs.take t)
  have hmem : 0 ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ 1 := interval_mem (xs.take t)
  have hw : I.2 - I.1 = 1 / (2 : ℚ) ^ (xs.take t).length := interval_width (xs.take t)
  have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (xs.take t).length := by positivity
  have hlt : I.1 < I.2 := by linarith
  have h1 : ¬ I.2 ≤ p := by linarith [hmem.1, hlt, hp]
  have h2 : p ≤ I.1 := by linarith [hmem.1, hp]
  unfold decide
  simp [h1, h2]

private lemma branch_of_one_le {p : ℚ} (hp : 1 ≤ p) (t : ℕ) (xs : List Bool) :
    branch p t xs = some true := by
  dsimp [branch, decide]
  have hmem : 0 ≤ (interval (xs.take t)).1 ∧
      (interval (xs.take t)).1 ≤ (interval (xs.take t)).2 ∧
      (interval (xs.take t)).2 ≤ 1 := interval_mem (xs.take t)
  have h1 : (interval (xs.take t)).2 ≤ p := le_trans hmem.2.2 hp
  simp [h1]

private lemma probability_congr {Ω : Type*} [Fintype Ω] (d : Law Ω) (t : ℕ)
    {P Q : List Ω → Prop} (h : ∀ xs, xs.length = t → (P xs ↔ Q xs)) :
    d.probability t P = d.probability t Q := by
  induction t generalizing P Q with
  | zero =>
    simp only [Law.probability_zero]
    have h0 := h [] rfl
    by_cases hp : P [] <;> by_cases hq : Q [] <;> simp_all [Law.indicator]
  | succ n ih =>
    rw [d.probability_succ, d.probability_succ]
    apply Finset.sum_congr rfl
    intro x _
    apply congrArg (fun z => d.mass x * z)
    exact ih (fun xs hxs => by simpa using h (x :: xs) (by simp [hxs]))

private lemma probability_false {Ω : Type*} [Fintype Ω] (d : Law Ω) (t : ℕ) :
    d.probability t (fun _ => False) = 0 := by
  simp [Law.probability, Law.indicator]

private lemma probability_true {Ω : Type*} [Fintype Ω] (d : Law Ω) (t : ℕ) :
    d.probability t (fun _ => True) = 1 := by
  simp [Law.probability, Law.indicator]

private lemma probability_zero_of_never {P : List Bool → Prop}
    (h : ∀ xs, ¬ P xs) (t : ℕ) :
    fair.probability t P = 0 := by
  have h' : P = (fun _ => False) := by
    funext xs
    exact propext ⟨h xs, False.elim⟩
  rw [h', probability_false]

private lemma probability_take_zero_of_nonpos {p : ℚ} (hp : p ≤ 0) (t : ℕ) :
    fair.probability t (fun xs => branch p t xs = some true) = 0 := by
  apply probability_zero_of_never
  intro xs
  rw [branch_of_nonpos hp t xs]
  simp

private lemma probability_none_zero_of_nonpos {p : ℚ} (hp : p ≤ 0) (t : ℕ) :
    fair.probability t (fun xs => branch p t xs = none) = 0 := by
  apply probability_zero_of_never
  intro xs
  rw [branch_of_nonpos hp t xs]
  simp

private lemma probability_skip_one_of_nonpos {p : ℚ} (hp : p ≤ 0) (t : ℕ) :
    fair.probability t (fun xs => branch p t xs = some false) = 1 := by
  have h' : (fun xs => branch p t xs = some false) = (fun _ => True) := by
    funext xs
    simp [branch_of_nonpos hp t xs]
  rw [h', probability_true]

private lemma probability_none_zero_of_one_le {p : ℚ} (hp : 1 ≤ p) (t : ℕ) :
    fair.probability t (fun xs => branch p t xs = none) = 0 := by
  apply probability_zero_of_never
  intro xs
  rw [branch_of_one_le hp t xs]
  simp

private lemma probability_take_one_of_one_le {p : ℚ} (hp : 1 ≤ p) (t : ℕ) :
    fair.probability t (fun xs => branch p t xs = some true) = 1 := by
  have h' : (fun xs => branch p t xs = some true) = (fun _ => True) := by
    funext xs
    simp [branch_of_one_le hp t xs]
  rw [h', probability_true]

private lemma probability_skip_zero_of_one_le {p : ℚ} (hp : 1 ≤ p) (t : ℕ) :
    fair.probability t (fun xs => branch p t xs = some false) = 0 := by
  apply probability_zero_of_never
  intro xs
  rw [branch_of_one_le hp t xs]
  simp

private lemma probability_succ_branch (p : ℚ) (t : ℕ) (f : Option Bool → Prop) :
    fair.probability (t + 1) (fun xs => f (branch p (t + 1) xs)) =
    (1 / 2) * fair.probability t (fun xs => f (branch (2 * p) t xs)) +
      (1 / 2) * fair.probability t (fun xs => f (branch (2 * p - 1) t xs)) := by
  rw [fair.probability_succ]
  simp [fair, branch_cons_false, branch_cons_true]
  rw [add_comm]

private lemma probability_partition (p : ℚ) (t : ℕ) :
    fair.probability t (fun xs => branch p t xs = some true) +
      fair.probability t (fun xs => branch p t xs = none) +
      fair.probability t (fun xs => branch p t xs = some false) = 1 := by
  simp only [Law.probability]
  rw [← fair.average_add, ← fair.average_add]
  have h : (fun xs => Law.indicator (branch p t xs = some true) +
      Law.indicator (branch p t xs = none) +
      Law.indicator (branch p t xs = some false)) = fun _ => (1 : ℚ) := by
    funext xs
    cases h : branch p t xs with
    | none => simp [Law.indicator, h]
    | some b => cases b <;> simp [Law.indicator, h]
  rw [h, fair.average_const]

private lemma branch_skip_le (p : ℚ) (t : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fair.probability t (fun xs => branch p t xs = some false) ≤ 1 - p := by
  induction t generalizing p with
  | zero =>
    rw [Law.probability_zero]
    by_cases hz : p = 0
    · subst p
      norm_num [branch, decide, interval, Law.indicator]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hz)
      by_cases h1 : p = 1
      · subst p
        norm_num [branch, decide, interval, Law.indicator]
      · have hp_lt : p < 1 := lt_of_le_of_ne hp1 h1
        have hb : branch p 0 [] ≠ some false := by
          unfold branch decide
          simp [interval, not_le.mpr hp_lt, not_le.mpr hp_pos]
        simp [Law.indicator, hb, sub_nonneg.mpr hp1]
  | succ t ih =>
    rw [probability_succ_branch p t (fun o => o = some false)]
    by_cases h : p ≤ 1 / 2
    · have hq1 : 0 ≤ 2 * p := by linarith
      have hq2 : 2 * p ≤ 1 := by linarith
      have hq3 : 2 * p - 1 ≤ 0 := by linarith
      have h1 := ih (2 * p) hq1 hq2
      rw [probability_skip_one_of_nonpos hq3 t]
      linarith [h]
    · have hp : 1 / 2 ≤ p := le_of_not_ge h
      have hq1 : 1 ≤ 2 * p := by linarith
      have hq2 : 0 ≤ 2 * p - 1 := by linarith
      have hq3 : 2 * p - 1 ≤ 1 := by linarith
      have h1 := ih (2 * p - 1) hq2 hq3
      rw [probability_skip_zero_of_one_le hq1 t]
      linarith

/-- Pathwise correctness: on every tape the answer is certified or absent.
Taking the branch means the whole dyadic interval lies at or below `p`; skipping
means it lies at or above `p`. -/
-- Sketch: unfold branch decide; split_ifs; simp_all.
theorem branch_correct (p : ℚ) (t : ℕ) (xs : List Bool) :
    (branch p t xs = some true → (interval (xs.take t)).2 ≤ p) ∧
    (branch p t xs = some false → p ≤ (interval (xs.take t)).1) := by
  constructor
  · intro h
    dsimp [branch, decide] at h
    split at h <;> simp_all
  · intro h
    dsimp [branch, decide] at h
    split at h <;> simp_all

/-- Paper §5.2: after `t` bits the probability of remaining undecided is at most
`2⁻ᵗ`. (No side condition on `p` is needed: outside `[0,1]` the branch is always
decided, so the abort probability is zero.) -/
-- Sketch: Key fact: `interval xs = (k/2^t, (k+1)/2^t)` where k = the binary value of xs (prove by induction: the left endpoint is Σ bit_i 2^{-(i+1)}). Abort ⇔ k/2^t < p < (k+1)/2^t, which holds for at most one k. Translate `fair.probability t` into a count over `List.Vector Bool t` or lists of length t (see Engine/CHANCE.md: `Law.probability` successor equations; or prove by induction on t that probability of a predicate on t bits = (number of satisfying tapes)/2^t). Alternative induction on t directly: after the first bit, the abort event for p on t+1 bits is the abort event for 2p or 2p−1 on t bits, with weight 1/2 each, and at most one of the two halves can abort (p is in only one half's interior); so P_{t+1} ≤ (1/2)·max ≤ 2^{-(t+1)}.
theorem branch_failure (p : ℚ) (t : ℕ) :
    fair.probability t (fun xs => branch p t xs = none) ≤ 1 / (2 : ℚ) ^ t := by
  induction t generalizing p with
  | zero =>
    rw [Law.probability_zero]
    by_cases h : branch p 0 [] = none <;> simp [Law.indicator, h]
  | succ t ih =>
    rw [probability_succ_branch p t (fun o => o = none)]
    by_cases hp : p ≤ 1 / 2
    · have hq : 2 * p - 1 ≤ 0 := by linarith
      rw [probability_none_zero_of_nonpos hq t, mul_zero, add_zero]
      have hrec := ih (2 * p)
      calc
        (1 / 2) * fair.probability t (fun xs => branch (2 * p) t xs = none)
            ≤ (1 / 2) * (1 / (2 : ℚ) ^ t) := by gcongr
        _ = 1 / (2 : ℚ) ^ (t + 1) := by rw [pow_succ]; field_simp
    · have hp' : 1 / 2 ≤ p := le_of_not_ge hp
      have hq : 1 ≤ 2 * p := by linarith
      rw [probability_none_zero_of_one_le hq t, mul_zero, zero_add]
      have hrec := ih (2 * p - 1)
      calc
        (1 / 2) * fair.probability t (fun xs => branch (2 * p - 1) t xs = none)
            ≤ (1 / 2) * (1 / (2 : ℚ) ^ t) := by gcongr
        _ = 1 / (2 : ℚ) ^ (t + 1) := by rw [pow_succ]; field_simp

/-- The law is exact on the non-abort event: over `t` fair bits the probability
of taking the branch is the floor of `p · 2ᵗ` divided by `2ᵗ`, i.e. `p` rounded
down to the nearest dyadic with denominator `2ᵗ`. -/
-- Sketch: Induction on t, with the self-similar recursion: taking with p on t+1 bits = (first bit false ∧ take with min(2p,1) on t bits) ∨ (first bit true ∧ take with max(2p−1,0) on t bits); use ⌊2p·2^t⌋ identities (`Int.floor_add_int`, cases p ≤ 1/2). Or via the counting characterization from branch_failure.
theorem branch_take_prob (p : ℚ) (t : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fair.probability t (fun xs => branch p t xs = some true) =
      (⌊p * (2 : ℚ) ^ t⌋ : ℚ) / (2 : ℚ) ^ t := by
  induction t generalizing p with
  | zero =>
    rw [Law.probability_zero]
    by_cases h1 : p = 1
    · subst p
      norm_num [branch, decide, interval, Law.indicator]
    · have hp_lt : p < 1 := lt_of_le_of_ne hp1 h1
      have hb : branch p 0 [] ≠ some true := by
        unfold branch decide
        simp [interval, not_le.mpr hp_lt]
      have hfloor : ⌊p⌋ = (0 : ℤ) := Int.floor_eq_zero_iff.mpr ⟨hp0, hp_lt⟩
      simp [Law.indicator, hb, hfloor]
  | succ t ih =>
    rw [probability_succ_branch p t (fun o => o = some true)]
    by_cases h : p ≤ 1 / 2
    · have hq0 : 0 ≤ 2 * p := by linarith
      have hq1 : 2 * p ≤ 1 := by linarith
      have hq3 : 2 * p - 1 ≤ 0 := by linarith
      rw [probability_take_zero_of_nonpos hq3 t, mul_zero, add_zero]
      rw [ih (2 * p) hq0 hq1]
      have harg : (2 * p) * (2 : ℚ) ^ t = p * (2 : ℚ) ^ (t + 1) := by
        rw [pow_succ]
        ring
      rw [harg, pow_succ]
      field_simp
      try ring
    · have hp' : 1 / 2 ≤ p := le_of_not_ge h
      have hq1 : 1 ≤ 2 * p := by linarith
      have hq2 : 0 ≤ 2 * p - 1 := by linarith
      have hq3 : 2 * p - 1 ≤ 1 := by linarith
      rw [probability_take_one_of_one_le hq1 t]
      rw [ih (2 * p - 1) hq2 hq3]
      have hcast : ((2 ^ t : ℕ) : ℚ) = (2 : ℚ) ^ t := by
        rw [Nat.cast_pow]
        norm_num
      have hneg : (2 * p - 1) * (2 : ℚ) ^ t =
          p * (2 : ℚ) ^ (t + 1) - ((2 ^ t : ℕ) : ℚ) := by
        rw [pow_succ, ← hcast]
        ring
      have hfloor : Int.floor ((2 * p - 1) * (2 : ℚ) ^ t) =
          Int.floor (p * (2 : ℚ) ^ (t + 1)) - (2 ^ t : ℤ) := by
        rw [hneg, Int.floor_sub_natCast]
        push_cast
        try ring
      have hfloorQ : (⌊(2 * p - 1) * (2 : ℚ) ^ t⌋ : ℚ) =
          (⌊p * (2 : ℚ) ^ (t + 1)⌋ : ℚ) - (2 : ℚ) ^ t := by
        calc
          (⌊(2 * p - 1) * (2 : ℚ) ^ t⌋ : ℚ)
              = ((Int.floor ((2 * p - 1) * (2 : ℚ) ^ t) : ℤ) : ℚ) := rfl
          _ = ((Int.floor (p * (2 : ℚ) ^ (t + 1)) - (2 ^ t : ℤ) : ℤ) : ℚ) := by
              rw [hfloor]
          _ = (⌊p * (2 : ℚ) ^ (t + 1)⌋ : ℚ) - (2 : ℚ) ^ t := by
              push_cast
              try ring
      rw [hfloorQ, pow_succ]
      field_simp
      try ring

/-- Exactness up to the abort mass: `p` lies between the take-probability and the
take-probability plus the abort probability. Combined with `branch_failure` this
gives `|P[take] - p| ≤ 2⁻ᵗ`. -/
-- Sketch: From the counting characterization: take count = ⌊p 2^t⌋, abort count = ⌈p 2^t⌉ − ⌊p 2^t⌋ ∈ {0,1}, so (take+abort)/2^t = ⌈p2^t⌉/2^t ≥ p (`Int.le_ceil`).
theorem branch_take_ge (p : ℚ) (t : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ≤ fair.probability t (fun xs => branch p t xs = some true) +
        fair.probability t (fun xs => branch p t xs = none) := by
  have hskip := branch_skip_le p t hp0 hp1
  have hpart := probability_partition p t
  linarith

end BlockFlow.Gen.FairBranch

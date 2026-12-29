import Engine.FiniteProcess
import Mathlib.Tactic.Positivity

/-! Exact rational probabilities for independent finite choices. The
same law supplies expectations, event masses and the hazard of an
early-stopping process. -/
namespace Engine

open scoped BigOperators

namespace Independent
namespace Law

variable {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]

/-- A rational indicator of a mathematical event. -/
noncomputable def indicator (P : Prop) : ℚ := by
  classical
  exact if P then 1 else 0

@[simp] theorem indicator_true {P : Prop} (h : P) : indicator P = 1 := by
  simp [indicator, h]

@[simp] theorem indicator_false {P : Prop} (h : ¬ P) : indicator P = 0 := by
  simp [indicator, h]

theorem indicator_complement (P : Prop) : indicator P + indicator (¬ P) = 1 := by
  classical
  by_cases h : P <;> simp [indicator, h]

/-- Uniform mass on a nonempty finite type. -/
def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  mass _ := 1 / (Fintype.card Ω : ℚ)
  nonneg _ := by positivity
  total := by
    have hc : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [div_eq_mul_inv, hc]

@[simp] theorem uniform_mass [Nonempty Ω] (x : Ω) :
    (uniform Ω).mass x = 1 / (Fintype.card Ω : ℚ) := rfl

/-- Draw independently from two possibly different finite laws. -/
def product (d : Law Ω) (e : Law Θ) : Law (Ω × Θ) where
  mass z := d.mass z.1 * e.mass z.2
  nonneg z := mul_nonneg (d.nonneg z.1) (e.nonneg z.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, e.total, mul_one, d.total]

@[simp] theorem product_mass (d : Law Ω) (e : Law Θ) (x : Ω) (y : Θ) :
    (d.product e).mass (x, y) = d.mass x * e.mass y := rfl

/-- Probability of a one-draw event. -/
noncomputable def event (d : Law Ω) (P : Ω → Prop) : ℚ :=
  ∑ x, d.mass x * indicator (P x)

theorem event_eq_sum (d : Law Ω) (P : Ω → Prop) [DecidablePred P] :
    d.event P = ∑ x, if P x then d.mass x else 0 := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hx]

@[simp] theorem event_true (d : Law Ω) : d.event (fun _ => True) = 1 := by
  simp [event, d.total]

@[simp] theorem event_false (d : Law Ω) : d.event (fun _ => False) = 0 := by
  simp [event]

/-- The probability of exactly one point is its mass. -/
@[simp] theorem event_point (d : Law Ω) (a : Ω) :
    d.event (fun x => x = a) = d.mass a := by
  classical
  rw [event_eq_sum]
  simp

@[simp] theorem event_point_rev (d : Law Ω) (a : Ω) :
    d.event (fun x => a = x) = d.mass a := by
  simpa only [eq_comm] using d.event_point a

theorem event_complement (d : Law Ω) (P : Ω → Prop) :
    d.event P + d.event (fun x => ¬ P x) = 1 := by
  rw [event, event, ← Finset.sum_add_distrib]
  simp only [← mul_add, indicator_complement, mul_one, d.total]

/-- Uniform event probability is favorable cardinality divided by the
total number of choices. -/
theorem uniform_event [Nonempty Ω] (P : Ω → Prop) [DecidablePred P] :
    (uniform Ω).event P = ((Finset.univ.filter P).card : ℚ) / Fintype.card Ω := by
  rw [event_eq_sum, ← Finset.sum_filter]
  simp [div_eq_mul_inv]

/-- Events depending on the two independent coordinates multiply. -/
theorem product_event (d : Law Ω) (e : Law Θ) (P : Ω → Prop) (Q : Θ → Prop) :
    (d.product e).event (fun z => P z.1 ∧ Q z.2) = d.event P * e.event Q := by
  unfold event
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  classical
  by_cases hx : P x <;> by_cases hy : Q y <;> simp [product, indicator, hx, hy]

/-- Specifying both coordinates of a product draw gives the product of their masses. -/
@[simp] theorem product_event_point (d : Law Ω) (e : Law Θ) (a : Ω) (b : Θ) :
    (d.product e).event (fun z => z.1 = a ∧ z.2 = b) = d.mass a * e.mass b := by
  rw [d.product_event e (fun x => x = a) (fun y => y = b), event_point, event_point]

/-- Probability of an event on exactly n independent draws. -/
noncomputable def probability (d : Law Ω) (n : Nat) (P : List Ω → Prop) : ℚ :=
  d.average n (fun xs => indicator (P xs))

@[simp] theorem probability_zero (d : Law Ω) (P : List Ω → Prop) :
    d.probability 0 P = indicator (P []) := rfl

theorem probability_succ (d : Law Ω) (n : Nat) (P : List Ω → Prop) :
    d.probability (n + 1) P = ∑ x, d.mass x * d.probability n (fun xs => P (x :: xs)) := rfl

theorem probability_complement (d : Law Ω) (n : Nat) (P : List Ω → Prop) :
    d.probability n P + d.probability n (fun xs => ¬ P xs) = 1 := by
  rw [probability, probability, ← d.average_add]
  simp only [indicator_complement, average_const]

end Law
end Independent

namespace Stochastic
open Independent

/-- The geometric sum of opportunities before a horizon. This form
is valid even when the survival probability equals one. -/
def opportunities (q : ℚ) (n : Nat) : ℚ := ∑ i ∈ Finset.range n, q ^ i

@[simp] theorem opportunities_zero (q : ℚ) : opportunities q 0 = 0 := by simp [opportunities]

theorem opportunities_succ (q : ℚ) (n : Nat) :
    opportunities q (n + 1) = 1 + q * opportunities q n := by
  rw [opportunities, Finset.sum_range_succ', pow_zero, opportunities, Finset.mul_sum, add_comm]
  apply congrArg (1 + ·)
  exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ'])

theorem opportunities_balance (q : ℚ) (n : Nat) :
    (1 - q) * opportunities q n = 1 - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [opportunities_succ, mul_add, mul_one, mul_left_comm, ih, pow_succ']
    ring

namespace Process
open Law

variable {Ω C B : Type*}

/-- One absorbing transition, suitable for an ordinary left fold. -/
def transition (p : Process Ω C) (c : C) (x : Ω) : C :=
  if p.stop c then c else p.step c x

theorem run_stopped (p : Process Ω C) {c : C} (h : p.stop c = true) (xs : List Ω) :
    p.run xs c = c := by cases xs <;> simp [run, h]

/-- The early-stopping process has the same result as a fold of its
absorbing transition over all draws. -/
theorem run_fold (p : Process Ω C) (xs : List Ω) (c : C) :
    p.run xs c = xs.foldl p.transition c := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    cases hs : p.stop c with
    | true => simp [run, transition, hs, ← ih, run_stopped p hs]
    | false => simp [run, transition, hs, ih]

/-- Report the terminal value, or absence when the horizon is exhausted
before stopping. -/
def report (p : Process Ω C) (observe : C → B) (xs : List Ω) (c : C) : Option B :=
  let final := p.run xs c
  if p.stop final then some (observe final) else none

/-- Independent repeated trials, stopping on the first present value. -/
def retry (attempt : Ω → Option B) : Process Ω (Option B) where
  stop := Option.isSome
  step _ x := attempt x

/-- A present state is absorbing, even for a process written as a structure literal. -/
@[simp] theorem run_isSome (step : Option B → Ω → Option B) (xs : List Ω) (b : B) :
    (Process.mk Option.isSome step).run xs (some b) = some b :=
  (Process.mk Option.isSome step).run_stopped rfl xs

@[simp] theorem retry_run_some (attempt : Ω → Option B) (xs : List Ω) (b : B) :
    (retry attempt).run xs (some b) = some b := by
  exact run_isSome (fun _ => attempt) xs b

@[simp] theorem retry_run_nil (attempt : Ω → Option B) (c : Option B) :
    (retry attempt).run [] c = c := rfl

/-- Try this draw first, and proceed to the remaining draws only if it fails. -/
@[simp] theorem retry_run_cons (attempt : Ω → Option B) (x : Ω) (xs : List Ω) :
    (retry attempt).run (x :: xs) none =
      (attempt x).orElse (fun _ => (retry attempt).run xs none) := by
  cases h : attempt x <;> simp [run, retry, h]

/-- A present initial state takes precedence over all subsequent replies. -/
theorem retry_run_state (attempt : Ω → Option B) (xs : List Ω) (c : Option B) :
    (retry attempt).run xs c = c.orElse (fun _ => (retry attempt).run xs none) := by
  cases c <;> simp

/-- With a default value, a failed attempt defers to the rest of the draws. -/
theorem retry_getD_cons (attempt : Ω → Option B) (x : Ω) (xs : List Ω) (d : B) :
    ((retry attempt).run (x :: xs) none).getD d =
      (attempt x).getD (((retry attempt).run xs none).getD d) := by
  cases h : attempt x <;> simp [h]

/-- A returned value satisfies any property shared by all successful attempts. -/
theorem retry_support (attempt : Ω → Option B) (P : B → Prop)
    (h : ∀ x b, attempt x = some b → P b) (xs : List Ω) {b : B}
    (hb : (retry attempt).run xs none = some b) : P b := by
  induction xs with
  | nil => simp at hb
  | cons x xs ih =>
    cases hx : attempt x with
    | none => exact ih (by simpa [hx] using hb)
    | some a =>
      have hab : a = b := by simpa [hx] using hb
      exact h x b (hab ▸ hx)

/-- Retry returns the first present value in the list of attempted replies. -/
theorem retry_filterMap (attempt : Ω → Option B) (xs : List Ω) :
    (retry attempt).run xs none = (xs.filterMap attempt).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : attempt x <;> simp [h, ih]

/-- When acceptance and observation are given separately, retry is filter, map, then head. -/
theorem retry_filter_map (attempt : Ω → Option B) (accept : Ω → Bool) (observe : Ω → B)
    (h : ∀ x, attempt x = if accept x then some (observe x) else none)
    (xs : List Ω) : (retry attempt).run xs none = ((xs.filter accept).map observe).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : accept x <;> simp [h, hx, ih]

variable [Fintype Ω]

/-- Expected value of an observation of the final state. -/
def expectation (p : Process Ω C) (law : Law Ω) (n : Nat) (c : C) (score : C → ℚ) : ℚ :=
  law.average n (fun xs => score (p.run xs c))

/-- Probability of a final-state event. -/
noncomputable def eventProbability (p : Process Ω C) (law : Law Ω)
    (n : Nat) (c : C) (event : C → Prop) : ℚ :=
  p.expectation law n c (fun s => indicator (event s))

@[simp] theorem expectation_zero (p : Process Ω C) (law : Law Ω) (c : C) (score : C → ℚ) :
    p.expectation law 0 c score = score c := rfl

theorem expectation_succ (p : Process Ω C) (law : Law Ω) (n : Nat) (c : C)
    (score : C → ℚ) (active : p.stop c = false) :
    p.expectation law (n + 1) c score =
      ∑ x, law.mass x * p.expectation law n (p.step c x) score := by
  simp only [expectation, law.average_succ, run, active, Bool.false_eq_true, if_false]

theorem expectation_stopped (p : Process Ω C) (law : Law Ω) (n : Nat) (c : C)
    (score : C → ℚ) (done : p.stop c = true) :
    p.expectation law n c score = score c := by
  simp only [expectation, p.run_stopped done, law.average_const]

/-- Exact probability of a terminal event follows from its one-step
mass and the one-step chance of remaining active. The same identity
also applies to weighted terminal values in expectation. -/
theorem terminal_expectation (p : Process Ω C) (law : Law Ω)
    (inv : C → Prop) (score : C → ℚ) (q r : ℚ)
    (preserve : ∀ c x, inv c → p.stop c = false → inv (p.step c x))
    (zero_active : ∀ c, inv c → p.stop c = false → score c = 0)
    (survive : ∀ c, inv c → p.stop c = false →
      law.event (fun x => p.stop (p.step c x) = false) = q)
    (pay : ∀ c, inv c → p.stop c = false →
      (∑ x, law.mass x * score (p.step c x)) = r)
    (n : Nat) {c : C} (hi : inv c) (active : p.stop c = false) :
    p.expectation law n c score = r * opportunities q n := by
  induction n generalizing c with
  | zero => simp [zero_active c hi active]
  | succ n ih =>
    rw [p.expectation_succ law n c score active, opportunities_succ]
    have each (x : Ω) : p.expectation law n (p.step c x) score =
        score (p.step c x) + indicator (p.stop (p.step c x) = false) *
          (r * opportunities q n) := by
      have next := preserve c x hi active
      cases hs : p.stop (p.step c x) with
      | false => simp [ih next hs, zero_active _ next hs]
      | true => simp [p.expectation_stopped law n _ score hs]
    have hsurvive := survive c hi active
    unfold event at hsurvive
    simp only [each, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
      pay c hi active, hsurvive]
    ring

/-- Fixed conditional hazard gives exactly the same survival probability
at every step, even when the active state changes adaptively. -/
theorem failure_exact (p : Process Ω C) (law : Law Ω) (inv : C → Prop) (q : ℚ)
    (preserve : ∀ c x, inv c → p.stop c = false → inv (p.step c x))
    (survive : ∀ c, inv c → p.stop c = false →
      law.event (fun x => p.stop (p.step c x) = false) = q)
    (n : Nat) {c : C} (hi : inv c) (active : p.stop c = false) :
    p.failureProbability law n c = q ^ n := by
  change p.expectation law n c p.failure = _
  induction n generalizing c with
  | zero => simp [failure, active]
  | succ n ih =>
    rw [p.expectation_succ law n c p.failure active, pow_succ']
    have each (x : Ω) : p.expectation law n (p.step c x) p.failure =
        indicator (p.stop (p.step c x) = false) * q ^ n := by
      cases hs : p.stop (p.step c x) with
      | false => simp [ih (preserve c x hi active) hs]
      | true => simp [p.expectation_stopped law n _ p.failure hs, failure, hs]
    have hsurvive := survive c hi active
    unfold event at hsurvive
    simp only [each, ← mul_assoc, ← Finset.sum_mul, hsurvive]

/-- An upper bound on each conditional survival probability also
bounds the probability of reaching the horizon without stopping. -/
theorem failure_le_of_hazard (p : Process Ω C) (law : Law Ω) (inv : C → Prop) (q : ℚ)
    (nonneg : 0 ≤ q)
    (preserve : ∀ c x, inv c → p.stop c = false → inv (p.step c x))
    (survive : ∀ c, inv c → p.stop c = false →
      law.event (fun x => p.stop (p.step c x) = false) ≤ q)
    (n : Nat) {c : C} (hi : inv c) (active : p.stop c = false) :
    p.failureProbability law n c ≤ q ^ n := by
  change p.expectation law n c p.failure ≤ _
  induction n generalizing c with
  | zero => simp [failure, active]
  | succ n ih =>
    rw [p.expectation_succ law n c p.failure active, pow_succ']
    calc
      _ ≤ ∑ x, law.mass x *
          (indicator (p.stop (p.step c x) = false) * q ^ n) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (law.nonneg x)
        cases hs : p.stop (p.step c x) with
        | false => simpa using ih (preserve c x hi active) hs
        | true => simp [p.expectation_stopped law n _ p.failure hs, failure, hs]
      _ = law.event (fun x => p.stop (p.step c x) = false) * q ^ n := by
        simp only [← mul_assoc, ← Finset.sum_mul, event]
      _ ≤ q * q ^ n := mul_le_mul_of_nonneg_right (survive c hi active) (pow_nonneg nonneg n)

/-- A specified terminal event has its per-step probability times the
geometric number of opportunities. -/
theorem event_exact (p : Process Ω C) (law : Law Ω)
    (inv : C → Prop) (E : C → Prop) (q r : ℚ)
    (preserve : ∀ c x, inv c → p.stop c = false → inv (p.step c x))
    (terminal : ∀ c, inv c → E c → p.stop c = true)
    (survive : ∀ c, inv c → p.stop c = false →
      law.event (fun x => p.stop (p.step c x) = false) = q)
    (hit : ∀ c, inv c → p.stop c = false → law.event (fun x => E (p.step c x)) = r)
    (n : Nat) {c : C} (hi : inv c) (active : p.stop c = false) :
    p.eventProbability law n c E = r * opportunities q n := by
  apply p.terminal_expectation law inv (fun s => indicator (E s)) q r
    preserve _ survive hit n hi active
  intro c hc hs
  exact indicator_false (fun he => Bool.false_ne_true (hs.symm.trans (terminal c hc he)))

theorem report_none (p : Process Ω C) (law : Law Ω) (observe : C → B) (n : Nat) (c : C) :
    law.probability n (fun xs => p.report observe xs c = none) = p.failureProbability law n c := by
  unfold Law.probability failureProbability report
  congr 1
  funext xs
  cases hs : p.stop (p.run xs c) <;> simp [failure, hs]

/-- A reported value corresponds to its observation at a terminal state. -/
theorem report_some (p : Process Ω C) (law : Law Ω) (observe : C → B) (n : Nat) (c : C) (b : B) :
    law.probability n (fun xs => p.report observe xs c = some b) =
      p.eventProbability law n c (fun s => p.stop s = true ∧ observe s = b) := by
  unfold Law.probability eventProbability expectation report
  congr 1
  funext xs
  cases hs : p.stop (p.run xs c) <;> simp [hs]

/-- The probability of exhausting the independent trials. -/
theorem retry_none (law : Law Ω) (attempt : Ω → Option B) (n : Nat) :
    law.probability n (fun xs => (retry attempt).run xs none = none) =
      law.event (fun x => attempt x = none) ^ n := by
  have h := (retry attempt).failure_exact law (fun _ => True)
    (law.event (fun x => attempt x = none)) (fun _ _ _ _ => trivial) (by
      intro c _ _
      congr 1
      funext x
      cases he : attempt x <;> simp [retry, he])
    n (c := none) trivial rfl
  rw [← h]
  unfold Law.probability failureProbability
  congr 1
  funext xs
  change indicator ((retry attempt).run xs none = none) =
    (retry attempt).failure ((retry attempt).run xs none)
  cases (retry attempt).run xs none <;> simp [failure, retry]

/-- Each result's probability is its per-trial probability multiplied by
the expected number of surviving opportunities. Equal per-trial masses
therefore give equal final masses. -/
theorem retry_some (law : Law Ω) (attempt : Ω → Option B) (n : Nat) (b : B) :
    law.probability n (fun xs => (retry attempt).run xs none = some b) =
      law.event (fun x => attempt x = some b) *
        opportunities (law.event (fun x => attempt x = none)) n := by
  apply (retry attempt).event_exact law (fun _ => True) (fun c => c = some b)
    (law.event (fun x => attempt x = none)) (law.event (fun x => attempt x = some b))
    (fun _ _ _ _ => trivial) _
    (fun _ _ _ => ?_) (fun _ _ _ => rfl) n trivial rfl
  · intro c _ hc
    subst c
    rfl
  · congr 1
    funext x
    cases he : attempt x <;> simp [retry, he]

end Process
end Stochastic
end Engine

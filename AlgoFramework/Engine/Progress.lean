import Mathlib

/-! Finite-horizon bounds for scalar potentials along an iteration. Each step
hypothesis is restricted to the horizon, so it can come from a bounded run. -/

namespace Engine.Progress

open scoped BigOperators

section OrderedRing

variable {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]

/-- A pointwise comparison of increments gives the same comparison over a prefix. -/
theorem compare_increments {f g : ℕ → R} {T : ℕ} (init : f 0 ≤ g 0)
    (step : ∀ t < T, f (t + 1) - f t ≤ g (t + 1) - g t) :
    f T ≤ g T := by
  induction T with
  | zero => exact init
  | succ t ih =>
    have hp := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    exact sub_nonpos.mp (by
      calc
        f (t + 1) - g (t + 1) =
            (f (t + 1) - f t - (g (t + 1) - g t)) + (f t - g t) := by abel
        _ ≤ 0 := add_nonpos (sub_nonpos.mpr (step t (Nat.lt_succ_self t))) (sub_nonpos.mpr hp))

/-- Bound a potential by the sum of possibly time-dependent one-step allowances. -/
theorem le_add_sum {f c : ℕ → R} {B : R} {T : ℕ} (init : f 0 ≤ B)
    (step : ∀ t < T, f (t + 1) ≤ f t + c t) :
    f T ≤ B + ∑ t ∈ Finset.range T, c t := by
  apply compare_increments (g := fun n => B + ∑ t ∈ Finset.range n, c t)
  · simpa using init
  · intro t ht
    rw [Finset.sum_range_succ, ← add_assoc, add_sub_cancel_left]
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using step t ht)

/-- A constant one-step allowance accumulates linearly. Negative allowances model descent. -/
theorem le_add_mul {f : ℕ → R} {B c : R} {T : ℕ} (init : f 0 ≤ B)
    (step : ∀ t < T, f (t + 1) ≤ f t + c) :
    f T ≤ B + (T : R) * c := by
  simpa using (le_add_sum (c := fun _ => c) init step)

end OrderedRing

section OrderedSemiring

variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- A nonnegative one-step multiplier accumulates geometrically. -/
theorem le_mul_pow {f : ℕ → R} {B q : R} {T : ℕ} (hq : 0 ≤ q) (init : f 0 ≤ B)
    (step : ∀ t < T, f (t + 1) ≤ f t * q) :
    f T ≤ B * q ^ T := by
  induction T with
  | zero => simpa using init
  | succ t ih =>
    rw [pow_succ, ← mul_assoc]
    exact (step t (Nat.lt_succ_self t)).trans
      (mul_le_mul_of_nonneg_right (ih (fun i hi => step i (Nat.lt_succ_of_lt hi))) hq)

end OrderedSemiring

/-- A terminal lower bound and a per-step logarithmic decrease bound the horizon. -/
theorem count_le_of_log_descent {f : ℕ → ℝ} {lower upper q δ : ℝ} {T : ℕ}
    (hq : 0 < q) (hδ : 0 < δ) (rate : Real.log q ≤ -δ)
    (positive : ∀ t ≤ T, 0 < f t) (hl : 0 < lower)
    (init : f 0 ≤ upper) (finish : lower ≤ f T)
    (step : ∀ t < T, f (t + 1) ≤ f t * q) :
    (T : ℝ) ≤ (Real.log upper - Real.log lower) / δ := by
  have h := le_add_mul (f := fun t => Real.log (f t)) (c := -δ)
    (Real.log_le_log (positive 0 (Nat.zero_le _)) init) (T := T) (by
      intro t ht
      have hp := positive t ht.le
      have hs := Real.log_le_log (positive (t + 1) (Nat.succ_le_of_lt ht)) (step t ht)
      rw [Real.log_mul hp.ne' hq.ne'] at hs
      exact hs.trans (add_le_add_right rate _))
  apply (le_div_iff₀ hδ).mpr
  rw [mul_neg] at h
  linarith [Real.log_le_log hl finish]

/-- Any time whose geometric envelope is below the desired positive accuracy
is sufficient, and such a time exists for every nonnegative contraction factor below one. -/
theorem eventually_lt_of_contraction {f : ℕ → ℝ} {B q ε : ℝ}
    (hq : 0 ≤ q) (hq₁ : q < 1) (hε : 0 < ε) (init : f 0 ≤ B)
    (step : ∀ t, f (t + 1) ≤ f t * q) :
    ∃ N : ℕ, ∀ t ≥ N, f t < ε := by
  let upper := max B 1
  have hupper : 0 < upper := zero_lt_one.trans_le (le_max_right B 1)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hupper) hq₁
  refine ⟨N, fun t ht => ?_⟩
  have hpow : q ^ t ≤ q ^ N := pow_le_pow_of_le_one hq hq₁.le ht
  calc
    f t ≤ upper * q ^ t := le_mul_pow hq (init.trans (le_max_left B 1)) (fun i _ => step i)
    _ ≤ upper * q ^ N := mul_le_mul_of_nonneg_left hpow hupper.le
    _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ hupper).mp hN

/-- A termination certificate for an abstract transition relation. An
implementation may pick any successor allowed by the relation. The invariant
supplies a uniform positive floor and is preserved on unsuccessful steps. -/
structure LogDescent {S : Type*} (Transition : S → S → Prop) (Success : S → Prop) where
  invariant : S → Prop
  potential : S → ℝ
  floor : ℝ
  ratio : ℝ
  rate : ℝ
  floor_pos : 0 < floor
  ratio_pos : 0 < ratio
  rate_pos : 0 < rate
  log_ratio : Real.log ratio ≤ -rate
  floor_le : ∀ s, invariant s → floor ≤ potential s
  progress : ∀ {s s'}, invariant s → ¬ Success s → Transition s s' →
    invariant s' ∧ potential s' ≤ potential s * ratio

/-- Any trace of an implementation satisfying the certificate reaches success
within a budget strictly above the logarithmic bound. The trace may use
arbitrary transitions after success. -/
theorem LogDescent.exists_success {S : Type*} {Transition : S → S → Prop} {Success : S → Prop}
    (cert : LogDescent Transition Success) (run : ℕ → S) {T : ℕ} {upper : ℝ}
    (init : cert.invariant (run 0)) (initial_le : cert.potential (run 0) ≤ upper)
    (step : ∀ t < T, ¬ Success (run t) → Transition (run t) (run (t + 1)))
    (budget : (Real.log upper - Real.log cert.floor) / cert.rate < (T : ℝ)) :
    ∃ t < T, Success (run t) := by
  by_contra! failure
  have valid : ∀ t ≤ T, cert.invariant (run t) := by
    intro t ht
    induction t with
    | zero => exact init
    | succ t ih =>
      have h := Nat.lt_of_succ_le ht
      exact (cert.progress (ih h.le) (failure t h) (step t h (failure t h))).1
  exact (not_lt_of_ge (count_le_of_log_descent cert.ratio_pos cert.rate_pos cert.log_ratio
    (fun t ht => cert.floor_pos.trans_le (cert.floor_le _ (valid t ht))) cert.floor_pos
    initial_le
    (cert.floor_le _ (valid T le_rfl))
    (fun t ht => (cert.progress (valid t ht.le) (failure t ht)
      (step t ht (failure t ht))).2))) budget

end Engine.Progress

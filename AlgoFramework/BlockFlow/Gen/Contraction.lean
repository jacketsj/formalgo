import Engine.StoppedDrift

/-!
# Contracting random processes, task G10 (generic)

A framework process (`Engine.Stochastic.Process Ω S`) driven by independent draws from a
finite law `d`, with a nonnegative potential `φ` that contracts in expectation,
`E[φ(next)] ≤ (1 − κ) φ + ρ`, on non-stopped states of an invariant, and `φ = 0` on stopped
states. Then after `K` draws the expected potential is at most `(1 − κ)^K φ₀ + K ρ`, and by
Markov `P[φ ≥ ζ] ≤ ((1 − κ)^K φ₀ + K ρ) / ζ`.

Used by R5 (paper Lemma 5.3 "Stopping"). The framework's `Law.average` is
rational-valued, so expectations of real potentials use `rAvg` below, which has the same
first-draw-then-rest structure as `Law.probability`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Gen.Contraction

open Engine.Independent Engine.Stochastic

variable {Ω S : Type*} [Fintype Ω]

/-- Real-valued expectation of a function of `n` independent draws from `d`
(first draw first). -/
noncomputable def rAvg (d : Law Ω) : ℕ → (List Ω → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => ∑ x, (d.mass x : ℝ) * rAvg d n (fun xs => f (x :: xs))

-- Sketch: induction on n generalizing P, unfolding `rAvg` and `Law.probability_succ`
-- (Engine/Chance.lean) and `Law.probability` at 0 (indicator of P []); push_cast.
/-- The framework's probability is the real expectation of the indicator. -/
theorem probability_eq_rAvg (d : Law Ω) (n : ℕ) (P : List Ω → Prop) [DecidablePred P] :
    (d.probability n P : ℝ) = rAvg d n (fun xs => if P xs then 1 else 0) := by
  classical
  induction n generalizing P with
  | zero =>
    rw [Law.probability_zero, Law.indicator]
    by_cases h : P [] <;> simp [rAvg, h]
  | succ n ih =>
    rw [Law.probability_succ]
    push_cast
    simp only [rAvg]
    exact Finset.sum_congr rfl fun x _ => by
      rw [ih (fun xs => P (x :: xs))]

lemma rAvg_const (d : Law Ω) (n : ℕ) (c : ℝ) :
    rAvg d n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rAvg, ih, ← Finset.sum_mul]
    have ht : (∑ i, (d.mass i : ℝ)) = 1 := by exact_mod_cast d.total
    rw [ht, one_mul]

lemma rAvg_mono (d : Law Ω) (n : ℕ) {f g : List Ω → ℝ}
    (h : ∀ xs, f xs ≤ g xs) :
    rAvg d n f ≤ rAvg d n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    simp only [rAvg]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (ih (f := fun xs => f (x :: xs)) (g := fun xs => g (x :: xs))
        (fun xs => h (x :: xs))) (Rat.cast_nonneg.mpr (d.nonneg x))

lemma rAvg_div_const (d : Law Ω) (n : ℕ) (f : List Ω → ℝ) (c : ℝ) :
    rAvg d n (fun xs => f xs / c) = rAvg d n f / c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [rAvg]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by
      rw [ih (fun xs => f (x :: xs))]
      ring

lemma run_invariant (p : Process Ω S) (inv : S → Prop)
    (stable : ∀ s, inv s → p.stop s = false → ∀ x, inv (p.step s x)) :
    ∀ (xs : List Ω) (s : S), inv s → inv (p.run xs s) := by
  intro xs
  induction xs with
  | nil => intro s hs; exact hs
  | cons x xs ih =>
    intro s hs
    simp only [Process.run]
    cases hstop : p.stop s with
    | true => exact hs
    | false => exact ih (p.step s x) (stable s hs hstop x)

-- Sketch: induction on K generalizing s. K = 0: rAvg = φ s. Step: if `p.stop s` then
-- `p.run (x :: xs) s = p.run xs s` (`Process.run_stopped`) and φ s = 0 (hstop0), and by the
-- induction hypothesis the rest is ≤ (1−κ)^K·0 + Kρ ≤ (1−κ)^(K+1)·0 + (K+1)ρ. Otherwise
-- `p.run (x :: xs) s = p.run xs (p.step s x)`, apply IH at each `p.step s x` (invariant
-- preserved), sum with weights `d.mass x` (Σ mass = 1: `Law.total` or similar, masses ≥ 0) and
-- use the drift: Σ mass·((1−κ)^K φ(step) + Kρ) = (1−κ)^K Σ mass·φ(step) + Kρ ≤
-- (1−κ)^K((1−κ)φ s + ρ) + Kρ ≤ (1−κ)^(K+1) φ s + (K+1)ρ (since (1−κ)^K ≤ 1).
/-- Expected potential after `K` draws. -/
theorem rAvg_le (p : Process Ω S) (d : Law Ω) (inv : S → Prop) (φ : S → ℝ) {κ ρ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hρ : 0 ≤ ρ)
    (stable : ∀ s, inv s → p.stop s = false → ∀ x, inv (p.step s x))
    (pos : ∀ s, inv s → 0 ≤ φ s)
    (hstop0 : ∀ s, inv s → p.stop s = true → φ s = 0)
    (drift : ∀ s, inv s → p.stop s = false →
      (∑ x, (d.mass x : ℝ) * φ (p.step s x)) ≤ (1 - κ) * φ s + ρ)
    (K : ℕ) (s : S) (hs : inv s) :
    rAvg d K (fun xs => φ (p.run xs s)) ≤ (1 - κ) ^ K * φ s + K * ρ := by
  induction K generalizing s with
  | zero =>
    simp [rAvg, Process.run]
  | succ K ih =>
    have hκ' : 0 ≤ 1 - κ := by linarith
    cases hstop : p.stop s with
    | true =>
      have hrun : ∀ xs, p.run xs s = s := fun xs => Process.run_stopped p hstop xs
      have hfun : (fun xs => φ (p.run xs s)) = fun _ => φ s := by
        funext xs; simp [hrun]
      rw [hfun, rAvg_const, hstop0 s hs hstop]
      have : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * ρ :=
        mul_nonneg (Nat.cast_nonneg _) hρ
      simpa using this
    | false =>
      simp only [rAvg]
      have hrunfun : ∀ x,
          (fun xs => φ (p.run (x :: xs) s)) = fun xs => φ (p.run xs (p.step s x)) := by
        intro x; funext xs; simp [Process.run, hstop]
      simp only [hrunfun]
      calc
        ∑ x, (d.mass x : ℝ) * rAvg d K (fun xs => φ (p.run xs (p.step s x)))
            ≤ ∑ x, (d.mass x : ℝ) *
                ((1 - κ) ^ K * φ (p.step s x) + K * ρ) := by
              exact Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (ih (p.step s x) (stable s hs hstop x))
                  (Rat.cast_nonneg.mpr (d.nonneg x))
        _ = (1 - κ) ^ K * (∑ x, (d.mass x : ℝ) * φ (p.step s x))
              + K * ρ := by
              rw [Finset.mul_sum]
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · exact Finset.sum_congr rfl fun x _ => by ring
              · have ht : (∑ x, (d.mass x : ℝ)) = 1 := by exact_mod_cast d.total
                rw [← Finset.sum_mul, ht, one_mul]
        _ ≤ (1 - κ) ^ K * ((1 - κ) * φ s + ρ) + K * ρ := by
              gcongr
              exact drift s hs hstop
        _ = (1 - κ) ^ (K + 1) * φ s + (1 - κ) ^ K * ρ + K * ρ := by
              rw [pow_succ']
              ring
        _ ≤ (1 - κ) ^ (K + 1) * φ s + ρ + K * ρ := by
              have hpow : (1 - κ) ^ K ≤ 1 :=
                pow_le_one₀ hκ' (by linarith)
              have : (1 - κ) ^ K * ρ ≤ ρ := by
                simpa using mul_le_mul_of_nonneg_right hpow hρ
              linarith
        _ = (1 - κ) ^ (K + 1) * φ s + ((K + 1 : ℕ) : ℝ) * ρ := by
              push_cast; ring

-- Sketch: Markov: indicator(ζ ≤ φ) ≤ φ/ζ pointwise (φ ≥ 0 along runs: invariant preserved,
-- prove `inv (p.run xs s)` by induction), rAvg is monotone and linear (prove `rAvg_mono`,
-- `rAvg_div_const` by induction), then probability_eq_rAvg and rAvg_le.
/-- Markov tail bound after `K` draws. -/
theorem tail_le (p : Process Ω S) (d : Law Ω) (inv : S → Prop) (φ : S → ℝ) {κ ρ ζ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hρ : 0 ≤ ρ) (hζ : 0 < ζ)
    (stable : ∀ s, inv s → p.stop s = false → ∀ x, inv (p.step s x))
    (pos : ∀ s, inv s → 0 ≤ φ s)
    (hstop0 : ∀ s, inv s → p.stop s = true → φ s = 0)
    (drift : ∀ s, inv s → p.stop s = false →
      (∑ x, (d.mass x : ℝ) * φ (p.step s x)) ≤ (1 - κ) * φ s + ρ)
    (K : ℕ) (s : S) (hs : inv s) :
    (d.probability K (fun xs => ζ ≤ φ (p.run xs s)) : ℝ) ≤
      ((1 - κ) ^ K * φ s + K * ρ) / ζ := by
  classical
  rw [probability_eq_rAvg]
  have hpoint : ∀ xs, (if ζ ≤ φ (p.run xs s) then (1 : ℝ) else 0) ≤
      φ (p.run xs s) / ζ := by
    intro xs
    have hinv := run_invariant p inv stable xs s hs
    have hpos := pos _ hinv
    by_cases h : ζ ≤ φ (p.run xs s)
    · rw [if_pos h]
      exact (le_div_iff₀ hζ).mpr (by simpa using h)
    · rw [if_neg h]
      exact div_nonneg hpos hζ.le
  calc
    rAvg d K (fun xs => if ζ ≤ φ (p.run xs s) then (1 : ℝ) else 0)
        ≤ rAvg d K (fun xs => φ (p.run xs s) / ζ) := rAvg_mono d K hpoint
    _ = rAvg d K (fun xs => φ (p.run xs s)) / ζ := rAvg_div_const d K _ ζ
    _ ≤ ((1 - κ) ^ K * φ s + K * ρ) / ζ := by
          gcongr
          exact rAvg_le p d inv φ hκ0 hκ1 hρ stable pos hstop0 drift K s hs

end BlockFlow.Gen.Contraction

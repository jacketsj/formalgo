import BlockFlow.Gen.Contraction

/-!
# A contracting process with a cutoff: success probability (paper §5.2 "Stopping"), task G12

Generic. A framework process with a nonnegative potential `φ` that contracts in expectation
on non-stopped states (`E[φ(next)] ≤ (1 − κ) φ + ρ`), and whose stopped states (the cutoff
was crossed) are frozen with `φ ≥ T`. After `K` draws, the probability that the process
stopped or ends with `φ ≥ ζ` is at most `(φ₀ + Kρ)/T + ((1 − κ)^K φ₀ + Kρ)/ζ`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Gen.Contraction

open Engine.Independent Engine.Stochastic

variable {Ω S : Type*} [Fintype Ω]

-- Sketch: (A) Expected potential without zeroing: by induction as in `rAvg_le`, but with the
-- weaker drift `≤ φ + ρ` (which follows from the contraction since (1 − κ)φ ≤ φ) and frozen
-- stopped states (φ unchanged), E[φ(run K)] ≤ φ₀ + Kρ. On paths that end stopped, φ ≥ T, so by
-- Markov P[stop at the end] ≤ (φ₀ + Kρ)/T (`probability_eq_rAvg`, `rAvg_mono`,
-- `rAvg_div_const`). (B) Apply `tail_le` to ψ := φ·[not stopped] (ψ = 0 on stopped states;
-- drift: ψ(next) ≤ φ(next)): P[not stopped ∧ φ ≥ ζ] ≤ P[ψ ≥ ζ] ≤ ((1−κ)^K φ₀ + Kρ)/ζ.
-- (C) Union bound: `Law.probability` of a disjunction ≤ sum (prove via rAvg of indicators,
-- 1_{A∨B} ≤ 1_A + 1_B, rAvg additive: prove `rAvg_add` by induction).
private lemma rAvg_le_add (p : Process Ω S) (d : Law Ω) (inv : S → Prop) (φ : S → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (stable : ∀ s, inv s → p.stop s = false → ∀ x, inv (p.step s x))
    (drift : ∀ s, inv s → p.stop s = false →
      (∑ x, (d.mass x : ℝ) * φ (p.step s x)) ≤ φ s + ρ)
    (K : ℕ) (s : S) (hs : inv s) :
    rAvg d K (fun xs => φ (p.run xs s)) ≤ φ s + K * ρ := by
  induction K generalizing s with
  | zero => simp [rAvg, Process.run]
  | succ K ih =>
    cases hstop : p.stop s with
    | true =>
      have hrun : ∀ xs, p.run xs s = s := fun xs => Process.run_stopped p hstop xs
      have hfun : (fun xs => φ (p.run xs s)) = fun _ => φ s := by
        funext xs; simp [hrun]
      rw [hfun, rAvg_const]
      have hnn : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * ρ :=
        mul_nonneg (Nat.cast_nonneg _) hρ
      have : φ s ≤ φ s + ((K + 1 : ℕ) : ℝ) * ρ := le_add_of_nonneg_right hnn
      simpa using this
    | false =>
      simp only [rAvg]
      have hrunfun : ∀ x,
          (fun xs => φ (p.run (x :: xs) s)) = fun xs => φ (p.run xs (p.step s x)) := by
        intro x; funext xs; simp [Process.run, hstop]
      simp only [hrunfun]
      calc
        ∑ x, (d.mass x : ℝ) * rAvg d K (fun xs => φ (p.run xs (p.step s x)))
            ≤ ∑ x, (d.mass x : ℝ) * (φ (p.step s x) + K * ρ) := by
              exact Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (ih (p.step s x) (stable s hs hstop x))
                  (Rat.cast_nonneg.mpr (d.nonneg x))
        _ = (∑ x, (d.mass x : ℝ) * φ (p.step s x)) + K * ρ := by
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              have ht : (∑ x, (d.mass x : ℝ)) = 1 := by exact_mod_cast d.total
              rw [← Finset.sum_mul, ht, one_mul]
        _ ≤ (φ s + ρ) + K * ρ := by
              gcongr
              exact drift s hs hstop
        _ = φ s + ((K + 1 : ℕ) : ℝ) * ρ := by
              push_cast; ring

/-- **Stopped contraction**: probability of stopping or ending with large potential. -/
theorem stopped_tail (p : Process Ω S) (d : Law Ω) (inv : S → Prop) (φ : S → ℝ)
    {κ ρ T ζ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hρ : 0 ≤ ρ) (hT : 0 < T) (hζ : 0 < ζ)
    (stable : ∀ s, inv s → p.stop s = false → ∀ x, inv (p.step s x))
    (pos : ∀ s, inv s → 0 ≤ φ s)
    (hstopT : ∀ s, inv s → p.stop s = true → T ≤ φ s)
    (drift : ∀ s, inv s → p.stop s = false →
      (∑ x, (d.mass x : ℝ) * φ (p.step s x)) ≤ (1 - κ) * φ s + ρ)
    (K : ℕ) (s : S) (hs : inv s) (hs0 : p.stop s = false) :
    (d.probability K (fun xs => p.stop (p.run xs s) = true ∨ ζ ≤ φ (p.run xs s)) : ℝ) ≤
      (φ s + K * ρ) / T + ((1 - κ) ^ K * φ s + K * ρ) / ζ := by
  classical
  let ψ : S → ℝ := fun t => if p.stop t then 0 else φ t
  -- (A) Unmasked expected potential bound.
  have hdrift' : ∀ t, inv t → p.stop t = false →
      (∑ x, (d.mass x : ℝ) * φ (p.step t x)) ≤ φ t + ρ := by
    intro t ht hst
    have h1 : (1 - κ) * φ t ≤ φ t := by
      have : 1 - κ ≤ 1 := by linarith
      exact mul_le_of_le_one_left (pos t ht) this
    linarith [drift t ht hst]
  have hA : (d.probability K (fun xs => p.stop (p.run xs s) = true) : ℝ) ≤
      (φ s + K * ρ) / T := by
    rw [probability_eq_rAvg]
    have hpoint : ∀ xs, (if p.stop (p.run xs s) = true then (1 : ℝ) else 0) ≤
        φ (p.run xs s) / T := by
      intro xs
      have hinv := run_invariant p inv stable xs s hs
      have hpos := pos _ hinv
      by_cases h : p.stop (p.run xs s) = true
      · rw [if_pos h]
        exact (le_div_iff₀ hT).mpr (by simpa using hstopT _ hinv h)
      · rw [if_neg h]
        exact div_nonneg hpos hT.le
    calc
      rAvg d K (fun xs => if p.stop (p.run xs s) = true then (1 : ℝ) else 0)
          ≤ rAvg d K (fun xs => φ (p.run xs s) / T) := rAvg_mono d K hpoint
      _ = rAvg d K (fun xs => φ (p.run xs s)) / T := rAvg_div_const d K _ T
      _ ≤ (φ s + K * ρ) / T := by
            gcongr
            exact rAvg_le_add p d inv φ hρ stable hdrift' K s hs
  -- (B) Masked potential tail bound.
  have hψpos : ∀ t, inv t → 0 ≤ ψ t := by
    intro t ht
    unfold ψ
    by_cases h : p.stop t = true <;> simp [h, pos t ht]
  have hψzero : ∀ t, inv t → p.stop t = true → ψ t = 0 := by
    intro t _ h; simp [ψ, h]
  have hψdrift : ∀ t, inv t → p.stop t = false →
      (∑ x, (d.mass x : ℝ) * ψ (p.step t x)) ≤ (1 - κ) * ψ t + ρ := by
    intro t ht hst
    have hle : (∑ x, (d.mass x : ℝ) * ψ (p.step t x)) ≤
        ∑ x, (d.mass x : ℝ) * φ (p.step t x) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.mpr (d.nonneg x))
      unfold ψ
      have hnext := stable t ht hst x
      by_cases h : p.stop (p.step t x) = true <;>
        simp [h, pos _ hnext]
    have hst' : ψ t = φ t := by simp [ψ, hst]
    rw [hst']
    exact hle.trans (drift t ht hst)
  have hB : (d.probability K (fun xs => ζ ≤ ψ (p.run xs s)) : ℝ) ≤
      ((1 - κ) ^ K * φ s + K * ρ) / ζ := by
    have htail := tail_le p d inv ψ hκ0 hκ1 hρ hζ stable hψpos hψzero hψdrift K s hs
    have hst' : ψ s = φ s := by simp [ψ, hs0]
    simpa [hst'] using htail
  -- (C) Union bound.
  have hunion_q : d.probability K (fun xs =>
        p.stop (p.run xs s) = true ∨ ζ ≤ φ (p.run xs s)) ≤
      d.probability K (fun xs => p.stop (p.run xs s) = true) +
        d.probability K (fun xs => ζ ≤ ψ (p.run xs s)) := by
    calc
      _ ≤ d.probability K (fun xs =>
            p.stop (p.run xs s) = true ∨ ζ ≤ ψ (p.run xs s)) := by
          apply d.probability_mono K
          intro xs _ h
          rcases h with h | h
          · exact Or.inl h
          · by_cases hsA : p.stop (p.run xs s) = true
            · exact Or.inl hsA
            · right
              have hfalse : p.stop (p.run xs s) = false := by
                cases hp : p.stop (p.run xs s) <;> simp_all
              simp [ψ, hfalse, h]
      _ ≤ _ := d.probability_or_le K _ _
  have hunion : (d.probability K (fun xs =>
        p.stop (p.run xs s) = true ∨ ζ ≤ φ (p.run xs s)) : ℝ) ≤
      (d.probability K (fun xs => p.stop (p.run xs s) = true) : ℝ) +
        (d.probability K (fun xs => ζ ≤ ψ (p.run xs s)) : ℝ) := by
    exact_mod_cast hunion_q
  linarith [hunion, hA, hB]

end BlockFlow.Gen.Contraction

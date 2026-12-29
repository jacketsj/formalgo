import BlockFlow.Rbcd.Scalar.GridProjectedTrial
import BlockFlow.Ipm.Nonlinear.Cap.Amplify
import BlockFlow.Algo.AttemptBound

/-! # Amplifying a decoded stochastic process on a retained state -/
namespace BlockFlow.Ipm.Nonlinear.Cap
open Engine Engine.Stochastic Engine.Independent Gen Rbcd Rbcd.Budget Rbcd.SaddleSystem

variable {S : SaddleSystem}

-- Sketch: use grid_projected_trial_tail directly on the concrete state.
-- Convert the trial alphabet once using event_uniform_fun_gen. The
-- existing capped retry theorem accounts for excess work separately.
theorem projected_almost {Ω C : Type} [Fintype Ω] [Nonempty Ω]
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {U s ζ ρ : ℝ} {K : Nat} (hu : Initial S rs vs U)
    (hs : 0 ≤ s) (hζ : 0 < ζ) (hζU : ζ ≤ U) (hρ : 0 ≤ ρ)
    (hK : steps U s S.mu ζ ≤ K) (hbudget : K * ρ ≤ ζ / 16)
    (P : Process Ω C) (obs : C → (Fin S.N → ℝ) × (Fin S.p → ℝ)) (Inv : C → Prop) (start : C)
    (hstart : Inv start) (hobs : obs start = (0,0))
    (hstop : ∀ st, P.stop st = true ↔ cutoff U ≤ (∑ c, |(obs st).1 c|) + ∑ j, |(obs st).2 j|)
    (hstable : ∀ st, Inv st → S.Dom (obs st).1 → P.stop st = false → ∀ x,
      Inv (P.step st x) ∧ S.Dom (obs (P.step st x)).1)
    (hdrift : ∀ st, Inv st → S.Dom (obs st).1 → P.stop st = false →
      ∑ x, ((Law.uniform Ω).mass x : ℝ) * S.lyap rs vs (obs (P.step st x)).1 (obs (P.step st x)).2 ≤
        (1 - S.mu / rate U s) * S.lyap rs vs (obs st).1 (obs st).2 + ρ)
    (test : C → Prop) (fee : C → Ω → ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ z, P.stop z = false → ∑ x, ((Law.uniform Ω).mass x : ℝ) * fee z x ≤ a)
    (hpass : ∀ z, Inv z → S.Dom (obs z).1 → P.stop z = false →
      S.lyap rs vs (obs z).1 (obs z).2 < ζ → test z)
    (t : ℕ) :
    Almost (draw P fee start test a K t) (fun o => o ≠ none)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  classical
  have hrun : ∀ (xs : List Ω) (st : C), Inv st → S.Dom (obs st).1 →
      Inv (P.run xs st) ∧ S.Dom (obs (P.run xs st)).1 := by
    intro xs
    induction xs with
    | nil => intro st hi hd; exact ⟨hi,hd⟩
    | cons x xs ih =>
      intro st hi hd
      rw [Process.run]
      split
      · exact ⟨hi,hd⟩
      · rename_i hlive
        have hstep := hstable st hi hd (Bool.eq_false_of_not_eq_true hlive) x
        exact ih (P.step st x) hstep.1 hstep.2
  have hdom : S.Dom (obs start).1 := by rw [hobs]; exact S.lo_neg
  let Q := fun xs : List Ω => P.stop (P.run xs start) = true ∨
    ζ ≤ S.lyap rs vs (obs (P.run xs start)).1 (obs (P.run xs start)).2
  have htail : ((Law.uniform Ω).probability K Q : ℝ) ≤ 1/4 :=
    grid_projected_trial_tail hu hs hζ hζU hρ hK hbudget P obs Inv start
      hstart hobs hstop hstable hdrift
  apply draw_almost P fee start test a K ha hf _ t
  calc
    (Law.uniform (Fin K → Ω)).event (fun g => ¬ test (P.run (List.ofFn g) start)) ≤
        (Law.uniform (Fin K → Ω)).event (fun g => Q (List.ofFn g)) := by
      apply Law.event_mono
      intro g hg
      unfold Q
      by_cases h : P.stop (P.run (List.ofFn g) start) = true
      · exact Or.inl h
      · right
        by_contra! hsmall
        have hp := hrun (List.ofFn g) start hstart hdom
        exact hg (hpass _ hp.1 hp.2 (Bool.eq_false_of_not_eq_true h) hsmall)
    _ = (Law.uniform Ω).probability K Q := BlockFlow.Algo.event_uniform_fun_gen K Q
    _ ≤ 1/4 := by
      apply (Rat.cast_le (K:=ℝ)).mp
      push_cast
      exact htail

end BlockFlow.Ipm.Nonlinear.Cap

import BlockFlow.Rbcd.Scalar.GridTrial

/-! Stopped contraction on an arbitrary concrete state with decoded
mathematical primal/price views. The representation invariant is
carried through every live transition, including cache and canonical
integer-part conditions if supplied by the provider. -/

namespace BlockFlow.Rbcd.SaddleSystem
open BlockFlow Finset Engine.Independent Engine.Stochastic BlockFlow.Rbcd.Budget

variable {S : SaddleSystem}

/-- A finite-storage process may expose only its decoded coordinates
to the trial potential. -/
theorem grid_projected_trial_tail {Ω C : Type} [Fintype Ω] [Nonempty Ω]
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
        (1 - S.mu / rate U s) * S.lyap rs vs (obs st).1 (obs st).2 + ρ) :
    ((Law.uniform Ω).probability K
      (fun xs => P.stop (P.run xs start) = true ∨
        ζ ≤ S.lyap rs vs (obs (P.run xs start)).1 (obs (P.run xs start)).2) : ℝ) ≤ 1 / 4 := by
  classical
  let T := (cutoff U - 2*((∑ c, |rs c|)+∑ j, |vs j|)-2*(S.N+S.p))/16
  let E := fun st => S.lyap rs vs (obs st).1 (obs st).2
  let Good := fun st => Inv st ∧ S.Dom (obs st).1
  have hT : 16*U ≤ T := threshold_le hu.norm hu.dim
  have hTp : 0 < T := by linarith [hu.one_le]
  have hκ0 : 0 ≤ S.mu/rate U s := div_nonneg S.mu_pos.le (zero_le_one.trans (rate_ge_one hu.one_le hs))
  have hκ1 : S.mu/rate U s ≤ 1 := (div_le_one (by linarith [rate_ge_one hu.one_le hs])).2
    (S.mu_le_one.trans (rate_ge_one hu.one_le hs))
  have hstopT (st : C) (_ : Good st) (h : P.stop st=true) : T ≤ E st := by
    have hh := (hstop st).mp h
    unfold T E
    linarith [S.norm_le_lyap rs (obs st).1 vs (obs st).2]
  have hGood : Good start := by
    refine ⟨hstart,?_⟩
    rw [hobs]
    exact S.lo_neg
  have hStartStop : P.stop start=false := by
    by_contra h
    have hh := (hstop start).mp (Bool.eq_true_of_not_eq_false h)
    rw [hobs] at hh
    simp [cutoff] at hh
    linarith [hu.one_le]
  have he0 : E start = S.lyap rs vs 0 0 := by unfold E; rw [hobs]
  have ht := Gen.Contraction.stopped_tail P (Law.uniform Ω) Good E hκ0 hκ1 hρ hTp hζ
    (fun st hG hP x => hstable st hG.1 hG.2 hP x)
    (fun st _ => lyap_nonneg_gen S rs vs (obs st).1 (obs st).2) hstopT
    (fun st hG hP => hdrift st hG.1 hG.2 hP) K start hGood hStartStop
  apply ht.trans
  rw [he0]
  have hcross : (S.lyap rs vs 0 0 + K*ρ)/T ≤ 1/8 := by
    rw [div_le_iff₀ hTp]
    linarith [hu.lyap]
  have hend : ((1-S.mu/rate U s)^K*S.lyap rs vs 0 0 + K*ρ)/ζ ≤ 3/32 := by
    rw [div_le_iff₀ hζ]
    linarith [bias_le hu.one_le hs S.mu_pos S.mu_le_one hζ hu.lyap hK]
  linarith

end BlockFlow.Rbcd.SaddleSystem

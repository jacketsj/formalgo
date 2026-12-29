import BlockFlow.Rbcd.Scalar.GridLyap
import BlockFlow.Rbcd.Budget.Initial
import BlockFlow.Rbcd.Budget.Noise

/-! Stopped contraction for the actual decoded finite solver path. The
arithmetic and sampling providers supply one-step estimates. The same
potential is evaluated at the decoded state after each step, without
requiring the whole finite path to shadow an exact response path. -/

namespace BlockFlow.Rbcd.SaddleSystem
open BlockFlow Finset Engine.Independent Engine.Stochastic
open BlockFlow.Rbcd.Budget

variable {S : SaddleSystem}

/-- A uniform bound on the sum of the option potential and the current
potential, valid in the original trial region. -/
theorem grid_options_bound {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ}
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} {U : ℝ} (hu : Initial S rs vs U)
    (hr : S.Dom r) (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (resp : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i)) :
    ∑ k, (S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 + S.lyap rs vs r v) ≤
      (S.p + S.q : ℝ) * (2 * (2048 * U)^2) := by
  let M := 7 * (S.N + S.p + cutoff U)
  have hM : 0 ≤ M := by unfold M cutoff; positivity [hu.one_le]
  have hS0 : 0 ≤ (∑ c, |rs c|) + ∑ j, |vs j| := by positivity
  have hMle : (∑ c, |rs c|) + (∑ j, |vs j|) + M ≤ 2048 * U := by
    unfold M cutoff
    linarith [hu.dim, hu.norm]
  have sq := pow_le_pow_left₀ (add_nonneg hS0 hM) hMle 2
  have hly (r' : Fin S.N → ℝ) (v' : Fin S.p → ℝ)
      (hn : (∑ c, |r' c|) + ∑ j, |v' j| ≤ M) : S.lyap rs vs r' v' ≤ (2048 * U)^2 := by
    have hnr : (∑ c, |r' c|) ≤ M := by
      have h : 0 ≤ ∑ j, |v' j| := by positivity
      linarith
    have hnv : (∑ j, |v' j|) ≤ M := by
      have h : 0 ≤ ∑ c, |r' c| := by positivity
      linarith
    exact (lyap_le_of_norms_gen S rs r' vs v' hM hnr hnv).trans sq
  have hcur : S.lyap rs vs r v ≤ (2048 * U)^2 := hly r v (hreg.le.trans (by
    unfold M cutoff
    have : 0 ≤ (S.N : ℝ) + S.p := by positivity
    linarith [hu.one_le]))
  have hopt (k : Fin (S.p+S.q)) :
      S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 ≤ (2048 * U)^2 :=
    hly _ _ ((S.norm_after_option hr resp hresp k).trans (by unfold M; linarith))
  calc
    _ ≤ ∑ _ : Fin (S.p+S.q), 2 * (2048 * U)^2 := sum_le_sum fun k _ => by
      linarith [hcur,hopt k]
    _ = _ := by simp

/-- A stopped trial with any finite-state update on the decoded primal
and price vectors. It suffices to prove one-step domain preservation
and the local uniform drift, including all arithmetic errors. -/
theorem grid_trial_tail {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {U s ζ ρ : ℝ} {K : Nat} (hu : Initial S rs vs U)
    (hs : 0 ≤ s) (hζ : 0 < ζ) (hζU : ζ ≤ U) (hρ : 0 ≤ ρ)
    (hK : steps U s S.mu ζ ≤ K) (hbudget : K * ρ ≤ ζ / 16)
    (update : ((Fin S.N → ℝ) × (Fin S.p → ℝ)) → Ω → ((Fin S.N → ℝ) × (Fin S.p → ℝ)))
    (hdom : ∀ st, S.Dom st.1 → (∑ c, |st.1 c|) + ∑ j, |st.2 j| < cutoff U →
      ∀ x, S.Dom (update st x).1)
    (hdrift : ∀ st, S.Dom st.1 → (∑ c, |st.1 c|) + ∑ j, |st.2 j| < cutoff U →
      ∑ x, ((Law.uniform Ω).mass x : ℝ) * S.lyap rs vs (update st x).1 (update st x).2 ≤
        (1 - S.mu / rate U s) * S.lyap rs vs st.1 st.2 + ρ) :
    let P : Process Ω ((Fin S.N → ℝ) × (Fin S.p → ℝ)) :=
      ⟨fun st => decide (cutoff U ≤ (∑ c, |st.1 c|) + ∑ j, |st.2 j|), update⟩
    ((Law.uniform Ω).probability K
      (fun xs => P.stop (P.run xs (0,0)) = true ∨
        ζ ≤ S.lyap rs vs (P.run xs (0,0)).1 (P.run xs (0,0)).2) : ℝ) ≤ 1 / 4 := by
  classical
  intro P
  let T := (cutoff U - 2 * ((∑ c, |rs c|) + ∑ j, |vs j|) - 2 * (S.N + S.p)) / 16
  have hT : 16 * U ≤ T := threshold_le hu.norm hu.dim
  have hTp : 0 < T := by linarith [hu.one_le]
  have hκ0 : 0 ≤ S.mu / rate U s := div_nonneg S.mu_pos.le
    (zero_le_one.trans (rate_ge_one hu.one_le hs))
  have hκ1 : S.mu / rate U s ≤ 1 := (div_le_one (by linarith [rate_ge_one hu.one_le hs])).2
    (S.mu_le_one.trans (rate_ge_one hu.one_le hs))
  have hlive (st : (Fin S.N → ℝ) × (Fin S.p → ℝ)) (h : P.stop st = false) :
      (∑ c, |st.1 c|) + ∑ j, |st.2 j| < cutoff U := not_le.mp (of_decide_eq_false h)
  have hstop (st : (Fin S.N → ℝ) × (Fin S.p → ℝ)) (_ : S.Dom st.1) (h : P.stop st = true) :
      T ≤ S.lyap rs vs st.1 st.2 := by
    have hcut : cutoff U ≤ (∑ c, |st.1 c|) + ∑ j, |st.2 j| := of_decide_eq_true h
    unfold T
    linarith [S.norm_le_lyap rs st.1 vs st.2]
  have hstart : S.Dom (0 : Fin S.N → ℝ) := S.lo_neg
  have hstartStop : P.stop (0,0) = false := by
    dsimp [P]
    simp [cutoff,show 0 < U by linarith [hu.one_le]]
  have ht := Gen.Contraction.stopped_tail P (Law.uniform Ω)
    (fun st => S.Dom st.1) (fun st => S.lyap rs vs st.1 st.2)
    hκ0 hκ1 hρ hTp hζ
    (fun st hS hP x => hdom st hS (hlive st hP) x)
    (fun st _ => lyap_nonneg_gen S rs vs st.1 st.2) hstop
    (fun st hS hP => hdrift st hS (hlive st hP)) K (0,0) hstart hstartStop
  apply ht.trans
  have hcross : (S.lyap rs vs 0 0 + K * ρ) / T ≤ 1 / 8 := by
    rw [div_le_iff₀ hTp]
    linarith [hu.lyap]
  have hend : ((1 - S.mu / rate U s) ^ K * S.lyap rs vs 0 0 + K * ρ) / ζ ≤ 3 / 32 := by
    rw [div_le_iff₀ hζ]
    linarith [bias_le hu.one_le hs S.mu_pos S.mu_le_one hζ hu.lyap hK]
  linarith

end BlockFlow.Rbcd.SaddleSystem

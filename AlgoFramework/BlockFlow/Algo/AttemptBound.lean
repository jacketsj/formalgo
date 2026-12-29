import BlockFlow.Algo.Solve
import BlockFlow.Rbcd.General
import BlockFlow.Rbcd.Residual
import BlockFlow.Gen.UniformFun

/-!
# Per-attempt failure bound (coordination task C-P12, part 1: task P12a)

One solve attempt (`Algo/Solve.lean`: one trial of the block method with the two-level sampler
`sel2` and the bisection response `respFun`, then the exact residual test) fails with probability
at most `q`, for any one-coordinate-block saddle system whose **region bounds are hypotheses**
(the region: `Dom r` and `Σ|r| + Σ|v| < Bcut`). The max-flow instance discharges them separately
(task P12b).

Ingredients: R5g `trial_tail_general` (with `δ = (D+1)(Lc+2)` from G14 `sel2_count`, `Ω = Fin D ×
Fin D`), R6a `residual_of_lyap` (small Lyapunov value ⇒ residuals ≤ η), the run stays in the
domain while not stopped, and the uniform law on attempts `Fin K → Ω` equals `K` independent draws
(generalize `Gen.UniformFun.event_uniform_fun` from `Fin D` to any finite `Ω`).

Frozen (manager-written).
-/

namespace BlockFlow.Algo

open Engine Engine.Independent Engine.Stochastic BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Impl Finset

-- Sketch: generalize `event_uniform_fun` (same proof, `Fin.consEquiv` and `Law.probability_succ`).
theorem event_uniform_fun_gen {Ω : Type} [Fintype Ω] [Nonempty Ω] (K : ℕ)
    (P : List Ω → Prop) [DecidablePred P] :
    (Law.uniform (Fin K → Ω)).event (fun g => P (List.ofFn g)) =
      (Law.uniform Ω).probability K P := by
  revert P
  induction K with
  | zero =>
    intro P _
    rw [Law.uniform_event, Law.probability_zero]
    by_cases h : P []
    · simp [h, Law.indicator, List.ofFn_zero, ]
    · simp [h, Law.indicator, List.ofFn_zero, ]
  | succ K ih =>
    intro P _
    rw [Law.uniform_event, Law.probability_succ]
    let e : (Ω × (Fin K → Ω)) ≃ (Fin (K + 1) → Ω) :=
      Fin.consEquiv (fun _ : Fin (K + 1) => Ω)
    have hcard : (Finset.univ.filter fun g : Fin (K + 1) → Ω => P (List.ofFn g)).card =
        ∑ x : Ω, (Finset.univ.filter fun g : Fin K → Ω =>
          P (x :: List.ofFn g)).card := by
      have hleft : (Finset.univ.filter fun g : Fin (K + 1) → Ω => P (List.ofFn g)).card =
          ∑ g : Fin (K + 1) → Ω, (if P (List.ofFn g) then (1 : ℕ) else 0) := by
        rw [Finset.card_filter]
      rw [hleft]
      calc
        ∑ g : Fin (K + 1) → Ω, (if P (List.ofFn g) then (1 : ℕ) else 0)
            = ∑ z : Ω × (Fin K → Ω),
                (if P (List.ofFn (e z)) then (1 : ℕ) else 0) := by
              rw [← Equiv.sum_comp e]
        _ = ∑ x : Ω, ∑ g : Fin K → Ω, (if P (x :: List.ofFn g) then (1 : ℕ) else 0) := by
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro g _
              congr 1
              simp [e]
        _ = ∑ x : Ω, (Finset.univ.filter fun g : Fin K → Ω =>
              P (x :: List.ofFn g)).card := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.card_filter]
    have hcardO : (Fintype.card Ω : ℚ) = (Fintype.card Ω : ℚ) := rfl
    have hcardFun : (Fintype.card (Fin K → Ω) : ℚ) = (Fintype.card Ω : ℚ) ^ K := by
      simp []
    have hcardFun' : (Fintype.card (Fin (K + 1) → Ω) : ℚ) =
        (Fintype.card Ω : ℚ) ^ (K + 1) := by
      simp [pow_succ]
    have hsum : ((Finset.univ.filter fun g : Fin (K + 1) → Ω => P (List.ofFn g)).card : ℚ) =
        ∑ x : Ω, ((Finset.univ.filter fun g : Fin K → Ω =>
          P (x :: List.ofFn g)).card : ℚ) := by
      exact_mod_cast hcard
    have hOne : (Fintype.card Ω : ℚ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [hcardFun']
    simp only [Law.uniform_mass]
    rw [hsum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    have hx := ih (fun xs => P (x :: xs))
    rw [Law.uniform_event, hcardFun] at hx
    rw [← hx]
    rw [pow_succ]
    field_simp [hOne]

private lemma p12a_D_eq_sum_D1 {d : ℕ} (x y : Fin d → ℝ) :
    BlockFlow.D x y = ∑ i, BlockFlow.D1 (x i) (y i) := by
  unfold BlockFlow.D BlockFlow.Phi BlockFlow.dot BlockFlow.HVec BlockFlow.D1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply]

private lemma p12a_scalar_close {a b M ζ : ℝ} (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hD : BlockFlow.D1 a b ≤ ζ) :
    |a - b| ≤ Real.sqrt (2 * (1 + M) * ζ) := by
  have hmax : max |a| |b| ≤ M := max_le ha hb
  have hden : 0 < 2 * (1 + max |a| |b|) := by
    have := le_trans (abs_nonneg a) (le_max_left |a| |b|)
    linarith
  have hdenle : 2 * (1 + max |a| |b|) ≤ 2 * (1 + M) := by linarith
  have hlow := BlockFlow.D1_lower a b
  have hden2 : 0 < 2 * (1 + M) := by linarith
  have hdiv : (a - b) ^ 2 / (2 * (1 + M)) ≤ (a - b) ^ 2 / (2 * (1 + max |a| |b|)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden hdenle
  have hsq : (a - b) ^ 2 ≤ 2 * (1 + M) * ζ := by
    rw [div_le_iff₀ hden2] at hdiv
    nlinarith
  calc
    |a - b| = Real.sqrt ((a - b) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (2 * (1 + M) * ζ) := Real.sqrt_le_sqrt hsq

-- Sketch: attempt fails ⇒ the run (`runOf`, i.e. `genProcess` on `List.ofFn g` from (0,0)) either
-- stopped or has Lyapunov value ≥ ζ — otherwise it stayed in the region (domain preserved by
-- price steps and by `hdom'`), so `residual_of_lyap` with `M = Y` (coordinates of region points
-- are < Bcut ≤ Y) and `hη` gives `Passes`. `hlip` is only available within distance
-- √(2(1+Y)ζ) of the solution: first derive that distance bound from `lyap ≤ ζ` (Bregman lower
-- bound, as in the proof of `residual_of_lyap`), then apply `residual_of_lyap`. Hence the failure event ⊆ the event bounded by
-- `trial_tail_general` (sel := sel2 B' D, resp' := respFun …, hsel from `sel2_count`: on the
-- region `totalRate ≤ B'` follows from `hB'` exactly as in the proof of `trial_tail` (R5c), δ =
-- (D+1)(Lc+2), |Ω| = D²); convert with `event_uniform_fun_gen`; monotonicity of probability.
/-- **One attempt fails with probability at most `q`.** -/
theorem attempt_fail_le (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    {s B' Bcut ζ Y ε LF η : ℝ} {D nUp nDown nBis K Lc : ℕ} [NeZero D]
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hB' : 200 * (2 * (S.p + Bcut) + ∑ j, |S.g j| + (1 + s * 1) * (S.N + Bcut) +
      ∑ c, |S.F 0 c|) ≤ B')
    (hT : 0 < (Bcut - 2 * ((∑ c, |rs c|) + ∑ j, |vs j|) - 2 * (S.N + S.p)) / 16)
    (hζ : 0 < ζ) (hY : 0 ≤ Y) (hε : 0 ≤ ε) (hBY : Bcut ≤ Y)
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ Lc)
    (hrs : ∀ c, |rs c| ≤ Y) (hvs : ∀ j, |vs j| ≤ Y)
    (hdom' : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i,
      S.Dom (respFun S d nUp nDown nBis r v i))
    (hb : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i c,
      |resp r v i c| ≤ Y ∧ |respFun S d nUp nDown nBis r v i c| ≤ Y ∧
        ∀ j, |(S.blockStep r v i (resp r v i)).2 j| ≤ Y ∧
          |(S.blockStep r v i (respFun S d nUp nDown nBis r v i)).2 j| ≤ Y)
    (hclose : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i,
      ∑ c with S.blk c = i, |respFun S d nUp nDown nBis r v i c - resp r v i c| ≤ ε)
    (hlip : ∀ r, S.Dom r → (∀ c, |r c - rs c| ≤ Real.sqrt (2 * (1 + Y) * ζ)) →
      ∀ δ', (∀ c, |r c - rs c| ≤ δ') → ∀ c, |S.F r c - S.F rs c| ≤ LF * δ')
    (hη : (1 + S.mu) * Real.sqrt (2 * (1 + Y) * ζ) ≤ η ∧
      (LF + s + S.mu) * Real.sqrt (2 * (1 + Y) * ζ) ≤ η) :
    let S₀ := (∑ c, |rs c|) + ∑ j, |vs j|
    let T := (Bcut - 2 * S₀ - 2 * (S.N + S.p)) / 16
    let δ : ℝ := (D + 1) * (Lc + 2)
    let ρ := (δ * (S.p + S.q : ℝ) / (D : ℝ) ^ 2) * (2 * (S₀ + 7 * (S.N + S.p + Bcut)) ^ 2) +
      SaddleSystem.lam Y s * ε
    let E₀ := S.lyap rs vs 0 0
    ((Law.uniform (Fin K → Fin D × Fin D)).event
        (fun g => attemptVal S d η B' Bcut D nUp nDown nBis K g = none) : ℝ) ≤
      (E₀ + K * ρ) / T + ((1 - S.mu / B') ^ K * E₀ + K * ρ) / ζ := by
  classical
  let Pproc : Process (Fin D × Fin D) ((Fin S.N → ℝ) × (Fin S.p → ℝ)) :=
    SaddleSystem.genProcess (S.sel2 B' D) (respFun S d nUp nDown nBis) Bcut
  let Q : List (Fin D × Fin D) → Prop := fun xs =>
    Pproc.stop (Pproc.run xs (0, 0)) = true ∨
      ζ ≤ S.lyap rs vs (Pproc.run xs (0, 0)).1 (Pproc.run xs (0, 0)).2
  -- basic positivity of Bcut and B'
  have hS₀_nonneg : 0 ≤ (∑ c, |rs c|) + ∑ j, |vs j| :=
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hBcut_pos : 0 < Bcut := by
    have hTpos : 0 < (Bcut - 2 * ((∑ c, |rs c|) + ∑ j, |vs j|) -
        2 * (S.N + S.p)) / 16 := hT
    have hnum_pos : 0 < Bcut - 2 * ((∑ c, |rs c|) + ∑ j, |vs j|) -
        2 * (S.N + S.p) := by
      nlinarith [hTpos]
    have hnp0 : (0 : ℝ) ≤ (S.N : ℝ) + S.p := by positivity
    linarith
  have hBpos : 0 < B' := by
    have hinner_pos : 0 < 2 * (S.p + Bcut) + ∑ j, |S.g j| +
        (1 + s * 1) * (S.N + Bcut) + ∑ c, |S.F 0 c| := by
      have h1 : 0 < (S.p : ℝ) + Bcut := by
        have := (Nat.cast_nonneg S.p : (0 : ℝ) ≤ S.p)
        linarith
      have hg : 0 ≤ ∑ j : Fin S.p, |S.g j| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hfac : 0 ≤ 1 + s * 1 := by
        have : 0 ≤ s * 1 := mul_nonneg hs0 (by norm_num)
        linarith
      have hNB : 0 ≤ (S.N : ℝ) + Bcut := by positivity
      have h3 : 0 ≤ (1 + s * 1) * (S.N + Bcut) := mul_nonneg hfac hNB
      have hF : 0 ≤ ∑ c : Fin S.N, |S.F 0 c| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 < 2 * (S.p + Bcut) := by linarith
      linarith
    have h200 : 0 < 200 * (2 * (S.p + Bcut) + ∑ j, |S.g j| +
        (1 + s * 1) * (S.N + Bcut) + ∑ c, |S.F 0 c|) :=
      mul_pos (by norm_num) hinner_pos
    linarith [hB']
  let δ : ℝ := (D + 1) * (Lc + 2)
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  -- one-coordinate blocks from the representation
  have hk : ∀ i, (S.blockDim i : ℝ) ≤ 1 := by
    intro i
    unfold SaddleSystem.blockDim
    rw [rep_blk_filter_eq_singleton S d hd i]
    simp
  have hk0 : (0 : ℝ) ≤ 1 := by norm_num
  have hdom0 : S.Dom (0 : Fin S.N → ℝ) := by
    intro c
    simpa [SaddleSystem.Dom] using S.lo_neg c
  -- domain preservation along the run
  have hpres : ∀ (xs : List (Fin D × Fin D))
      (st : (Fin S.N → ℝ) × (Fin S.p → ℝ)),
      S.Dom st.1 → S.Dom (Pproc.run xs st).1 := by
    intro xs
    induction xs with
    | nil => intro st h; exact h
    | cons x xs ih =>
      intro st hdom
      dsimp only [Process.run]
      by_cases hstop : Pproc.stop st = true
      · rw [if_pos hstop]; exact hdom
      · rw [if_neg hstop]
        apply ih
        obtain ⟨r, v⟩ := st
        have hstopf : Pproc.stop (r, v) = false := by
          cases h : Pproc.stop (r, v) <;> simp_all
        have hlt : (∑ c, |r c|) + ∑ j, |v j| < Bcut := by
          dsimp [Pproc, SaddleSystem.genProcess] at hstopf
          have hn : ¬ Bcut ≤ (∑ c, |r c|) + ∑ j, |v j| := of_decide_eq_false hstopf
          exact not_le.mp hn
        dsimp [Pproc, SaddleSystem.genProcess]
        cases hselx : S.sel2 B' D r v x with
        | none => exact hdom
        | some kk =>
          refine Fin.addCases (motive := fun kk =>
            S.Dom (S.optStep (respFun S d nUp nDown nBis r v) r v kk).1) ?_ ?_ kk
          · intro j
            simp only [SaddleSystem.optStep, Fin.addCases_left, SaddleSystem.priceStep]
            exact hdom
          · intro i
            simp only [SaddleSystem.optStep, Fin.addCases_right, SaddleSystem.blockStep]
            exact hdom' r v hdom hlt i
  -- selection count bound on the region
  have hsel : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ k',
      |((univ.filter fun x : Fin D × Fin D => S.sel2 B' D r v x = some k').card : ℝ) -
        (Fintype.card (Fin D × Fin D) : ℝ) * S.optWeight r v k' / B'| ≤ δ := by
    intro r v hdom hlt k'
    have htot : S.totalRate r v ≤ B' := by
      have hsumr_nonneg : 0 ≤ ∑ c, |r c| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsumv_nonneg : 0 ≤ ∑ j, |v j| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hRr_le : (∑ c, |r c|) ≤ Bcut := by linarith
      have hVv_le : (∑ j, |v j|) ≤ Bcut := by linarith
      have htot := S.totalRate_le (k := 1) hs hs0 hk r v
      have hinner_le :
          2 * (S.p + ∑ j, |v j|) + ∑ j, |S.g j| +
            (1 + s * 1) * (S.N + ∑ c, |r c|) + ∑ c, |S.F 0 c| ≤
          2 * (S.p + Bcut) + ∑ j, |S.g j| +
            (1 + s * 1) * (S.N + Bcut) + ∑ c, |S.F 0 c| := by
        have ha : 2 * (S.p + ∑ j, |v j|) ≤ 2 * (S.p + Bcut) := by nlinarith
        have hfac : 0 ≤ 1 + s * 1 := by
          have : 0 ≤ s * 1 := mul_nonneg hs0 (by norm_num)
          linarith
        have hb : (1 + s * 1) * (S.N + ∑ c, |r c|) ≤
            (1 + s * 1) * (S.N + Bcut) := by
          apply mul_le_mul_of_nonneg_left _ hfac
          have := (Nat.cast_nonneg S.N : (0 : ℝ) ≤ S.N)
          linarith
        linarith
      have hscale : 200 * (2 * (S.p + ∑ j, |v j|) + ∑ j, |S.g j| +
          (1 + s * 1) * (S.N + ∑ c, |r c|) + ∑ c, |S.F 0 c|) ≤
          200 * (2 * (S.p + Bcut) + ∑ j, |S.g j| +
            (1 + s * 1) * (S.N + Bcut) + ∑ c, |S.F 0 c|) :=
        mul_le_mul_of_nonneg_left hinner_le (by norm_num)
      linarith
    have hcount := S.sel2_count (B' := B') hBpos r v htot (D := D) (L := Lc) hL k'
    have hcardΩ : (Fintype.card (Fin D × Fin D) : ℝ) = (D : ℝ) ^ 2 := by
      simp [Fintype.card_prod, sq]
    calc
      |((univ.filter fun x : Fin D × Fin D => S.sel2 B' D r v x = some k').card : ℝ) -
          (Fintype.card (Fin D × Fin D) : ℝ) * S.optWeight r v k' / B'|
          = |((univ.filter fun x : Fin D × Fin D => S.sel2 B' D r v x = some k').card : ℝ) -
              (D : ℝ) ^ 2 * S.optWeight r v k' / B'| := by rw [hcardΩ]
      _ ≤ (D + 1) * (Lc + 2) := hcount
      _ = δ := by dsimp [δ]
  -- off-block agreement of respFun
  have hoff : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut →
      ∀ i c, S.blk c ≠ i → respFun S d nUp nDown nBis r v i c = r c := by
    intro r v hdom hlt i c hc
    unfold respFun
    apply Function.update_of_ne
    intro hci
    apply hc
    rw [hci]
    exact hd.1 i
  -- apply the general trial-tail bound
  have htail := SaddleSystem.trial_tail_general (S := S) (Ω := Fin D × Fin D)
    (rs := rs) (vs := vs) hsol
    (S.sel2 B' D) resp (respFun S d nUp nDown nBis)
    hresp hs hs0 hk hk0 (B' := B') (Bcut := Bcut) (ζ := ζ) (Y := Y) (ε := ε)
    (δ := δ) (K := K) hB' hT hζ hY hε hδ0 hrs hvs hsel hdom' hoff hb hclose
    (r₀ := (0 : Fin S.N → ℝ)) (v₀ := (0 : Fin S.p → ℝ)) hdom0 (by
      have hv0 : (∑ j, |(0 : Fin S.p → ℝ) j|) = 0 := by simp
      have hr0 : (∑ c, |(0 : Fin S.N → ℝ) c|) = 0 := by simp
      rw [hr0, hv0]
      linarith)
  -- inclusion: attempt failure implies the stopped / large-Lyapunov event
  have hincl : ∀ g : Fin K → Fin D × Fin D,
      attemptVal S d η B' Bcut D nUp nDown nBis K g = none → Q (List.ofFn g) := by
    intro g hnone
    unfold attemptVal at hnone
    by_cases hp : Passes S η (runOf S d B' Bcut D nUp nDown nBis K g)
    · rw [if_pos hp] at hnone
      cases hnone
    · rw [if_neg hp] at hnone
      by_contra hnotQ
      have hstop_ne : Pproc.stop (Pproc.run (List.ofFn g) (0, 0)) ≠ true := by
        intro h; exact hnotQ (Or.inl h)
      have hstop_false : Pproc.stop (Pproc.run (List.ofFn g) (0, 0)) = false := by
        cases h : Pproc.stop (Pproc.run (List.ofFn g) (0, 0)) with
        | false => rfl
        | true => exact absurd h hstop_ne
      have hlyap_lt : S.lyap rs vs (Pproc.run (List.ofFn g) (0, 0)).1
          (Pproc.run (List.ofFn g) (0, 0)).2 < ζ := by
        have hnotle : ¬ ζ ≤ S.lyap rs vs (Pproc.run (List.ofFn g) (0, 0)).1
            (Pproc.run (List.ofFn g) (0, 0)).2 := by
          intro h; exact hnotQ (Or.inr h)
        exact lt_of_not_ge hnotle
      apply hp
      have hdom_final : S.Dom (Pproc.run (List.ofFn g) (0, 0)).1 := by
        have h0 := hpres (List.ofFn g) ((0 : Fin S.N → ℝ), (0 : Fin S.p → ℝ)) hdom0
        simpa using h0
      have hlt_final : (∑ c, |(Pproc.run (List.ofFn g) (0, 0)).1 c|) +
          ∑ j, |(Pproc.run (List.ofFn g) (0, 0)).2 j| < Bcut := by
        dsimp [Pproc, SaddleSystem.genProcess] at hstop_false
        have hn : ¬ Bcut ≤ (∑ c, |(Pproc.run (List.ofFn g) (0, 0)).1 c|) +
            ∑ j, |(Pproc.run (List.ofFn g) (0, 0)).2 j| := of_decide_eq_false hstop_false
        exact not_le.mp hn
      have hsumr_lt : (∑ c, |(Pproc.run (List.ofFn g) (0, 0)).1 c|) < Bcut := by
        have hv0 : 0 ≤ ∑ j, |(Pproc.run (List.ofFn g) (0, 0)).2 j| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hbr : ∀ c, |(Pproc.run (List.ofFn g) (0, 0)).1 c| ≤ Y ∧ |rs c| ≤ Y := by
        intro c
        constructor
        · have hle : |(Pproc.run (List.ofFn g) (0, 0)).1 c| ≤
              ∑ c, |(Pproc.run (List.ofFn g) (0, 0)).1 c| :=
            Finset.single_le_sum (f := fun c => |(Pproc.run (List.ofFn g) (0, 0)).1 c|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
          linarith [hBY]
        · exact hrs c
      have hbv : ∀ j, |(Pproc.run (List.ofFn g) (0, 0)).2 j| ≤ Y ∧ |vs j| ≤ Y := by
        intro j
        constructor
        · have hle : |(Pproc.run (List.ofFn g) (0, 0)).2 j| ≤
              ∑ j, |(Pproc.run (List.ofFn g) (0, 0)).2 j| :=
            Finset.single_le_sum (f := fun j => |(Pproc.run (List.ofFn g) (0, 0)).2 j|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
          have hv0 : 0 ≤ ∑ c, |(Pproc.run (List.ofFn g) (0, 0)).1 c| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith [hBY]
        · exact hvs j
      have hlyap_le : S.lyap rs vs (Pproc.run (List.ofFn g) (0, 0)).1
          (Pproc.run (List.ofFn g) (0, 0)).2 ≤ ζ := le_of_lt hlyap_lt
      have hR_dist : ∀ c, |(Pproc.run (List.ofFn g) (0, 0)).1 c - rs c| ≤
          Real.sqrt (2 * (1 + Y) * ζ) := by
        have hDsplit : S.lyap rs vs (Pproc.run (List.ofFn g) (0, 0)).1
            (Pproc.run (List.ofFn g) (0, 0)).2 =
            (∑ j, BlockFlow.D1 (vs j) ((Pproc.run (List.ofFn g) (0, 0)).2 j)) +
              ∑ d, BlockFlow.D1 (rs d) ((Pproc.run (List.ofFn g) (0, 0)).1 d) := by
          unfold SaddleSystem.lyap
          rw [p12a_D_eq_sum_D1, p12a_D_eq_sum_D1]
        intro c
        have hterm : BlockFlow.D1 (rs c) ((Pproc.run (List.ofFn g) (0, 0)).1 c) ≤ ζ := by
          have hle := Finset.single_le_sum
            (f := fun d => BlockFlow.D1 (rs d) ((Pproc.run (List.ofFn g) (0, 0)).1 d))
            (fun d _ => BlockFlow.D1_nonneg _ _) (Finset.mem_univ c)
          have hv0 : 0 ≤ ∑ j, BlockFlow.D1 (vs j) ((Pproc.run (List.ofFn g) (0, 0)).2 j) :=
            Finset.sum_nonneg fun j _ => BlockFlow.D1_nonneg _ _
          rw [hDsplit] at hlyap_le
          linarith
        have h := p12a_scalar_close hY (hbr c).2 (hbr c).1 hterm
        rwa [abs_sub_comm] at h
      have hres := SaddleSystem.residual_of_lyap (S := S) (rs := rs)
        (r := (Pproc.run (List.ofFn g) (0, 0)).1) (vs := vs)
        (v := (Pproc.run (List.ofFn g) (0, 0)).2)
        hsol (M := Y) (LF := LF) (s := s) (ζ := ζ) hY hζ.le hbr hbv hs
        (by
          intro δ' hδ'
          have h := hlip (Pproc.run (List.ofFn g) (0, 0)).1 hdom_final hR_dist
          exact h δ' hδ')
        hlyap_le
      refine ⟨?_, ?_, hdom_final⟩
      · intro j
        exact le_trans (hres.2.2.1 j) hη.1
      · intro c
        exact le_trans (hres.2.2.2 c) hη.2
  -- rewrite the attempt event as a K-fold probability and compare with the tail bound
  have heq_attempt :
      ((Law.uniform (Fin K → Fin D × Fin D)).event
          (fun g => attemptVal S d η B' Bcut D nUp nDown nBis K g = none) : ℝ) ≤
        ((Law.uniform (Fin D × Fin D)).probability K Q : ℝ) := by
    have hmono := Law.event_mono (Law.uniform (Fin K → Fin D × Fin D)) hincl
    have hQeq : ((Law.uniform (Fin K → Fin D × Fin D)).event
        (fun g => Q (List.ofFn g)) : ℝ) =
        ((Law.uniform (Fin D × Fin D)).probability K Q : ℝ) := by
      have h := event_uniform_fun_gen (Ω := Fin D × Fin D) K Q
      exact_mod_cast h
    calc
      ((Law.uniform (Fin K → Fin D × Fin D)).event
          (fun g => attemptVal S d η B' Bcut D nUp nDown nBis K g = none) : ℝ)
          ≤ ((Law.uniform (Fin K → Fin D × Fin D)).event
              (fun g => Q (List.ofFn g)) : ℝ) := by exact_mod_cast hmono
      _ = ((Law.uniform (Fin D × Fin D)).probability K Q : ℝ) := hQeq
  have htail' : ((Law.uniform (Fin D × Fin D)).probability K Q : ℝ) ≤
      (S.lyap rs vs 0 0 + K *
        (((δ * (S.p + S.q : ℝ) / ((D : ℝ) * (D : ℝ))) *
            (2 * (((∑ c, |rs c|) + ∑ j, |vs j|) +
              7 * (S.N + S.p + Bcut)) ^ 2)) +
          SaddleSystem.lam Y s * ε)) /
        ((Bcut - 2 * ((∑ c, |rs c|) + ∑ j, |vs j|) - 2 * (S.N + S.p)) / 16) +
      ((1 - S.mu / B') ^ K * S.lyap rs vs 0 0 + K *
        (((δ * (S.p + S.q : ℝ) / ((D : ℝ) * (D : ℝ))) *
            (2 * (((∑ c, |rs c|) + ∑ j, |vs j|) +
              7 * (S.N + S.p + Bcut)) ^ 2)) +
          SaddleSystem.lam Y s * ε)) / ζ := by
    have hcardΩ : (Fintype.card (Fin D × Fin D) : ℝ) = (D : ℝ) * (D : ℝ) := by
      simp [Fintype.card_prod]
    simpa [Q, Pproc, hcardΩ] using htail
  calc
    ((Law.uniform (Fin K → Fin D × Fin D)).event
        (fun g => attemptVal S d η B' Bcut D nUp nDown nBis K g = none) : ℝ)
        ≤ ((Law.uniform (Fin D × Fin D)).probability K Q : ℝ) := heq_attempt
    _ ≤ _ := by simpa [pow_two] using htail'

end BlockFlow.Algo

import BlockFlow.Rbcd.Inexact
import BlockFlow.Rbcd.General.Helpers

/-!
# The block method with a general selection rule (task R5g)

The analysis of R5/R5c/R5i uses only that each option `k` is selected with probability within
`δ / |Ω|` of `w_k / B'`. Here the selection rule `sel` (state ↦ draw ↦ option) and the finite
draw space `Ω` (uniform law) are arbitrary. Instances: single threshold selection
(`Gen.Selection.card_select`, `δ = 1`, `Ω = Fin D`) and the paper's two-level sampler
(`sel2_count`, `δ = (D+1)(L+2)`, `Ω = Fin D × Fin D`).

Frozen (manager-written, PLAN D11).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset Engine.Independent Engine.Stochastic

variable {S : SaddleSystem}

/-- The stopped block process with selection rule `sel` and responses `resp`. -/
noncomputable def genProcess {Ω : Type}
    (sel : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Ω → Option (Fin (S.p + S.q)))
    (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ) (Bcut : ℝ) :
    Process Ω ((Fin S.N → ℝ) × (Fin S.p → ℝ)) where
  stop := fun s => decide (Bcut ≤ (∑ c, |s.1 c|) + ∑ j, |s.2 j|)
  step := fun s x =>
    match sel s.1 s.2 x with
    | none => s
    | some k => S.optStep (resp s.1 s.2) s.1 s.2 k

-- Sketch: as `drift` (Rbcd/Drift.lean), whose proof uses the selection only through
-- `card_select`; replace that count bound by `hsel` (error δ instead of 1, |Ω| instead of D),
-- and handle the inexact responses as in `drift_inexact` (Rbcd/Inexact.lean,
-- `lyap_step_perturb`): pointwise in x, lyap(step with resp') ≤ lyap(step with resp) +
-- lam Y s * ε.
/-- **Drift, general selection, inexact responses.** -/
theorem drift_general {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    (resp resp' : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    (hoff : ∀ i c, S.blk c ≠ i → resp' i c = r c)
    {Y s ε : ℝ} (hY : 0 ≤ Y) (hs0 : 0 ≤ s) (hs : ∀ c, ∑ j, |S.M c j| ≤ s)
    (hrs : ∀ c, |rs c| ≤ Y) (hvs : ∀ j, |vs j| ≤ Y)
    (hb : ∀ i c, |resp i c| ≤ Y) (hb' : ∀ i c, |resp' i c| ≤ Y)
    (hv : ∀ i j, |(S.blockStep r v i (resp i)).2 j| ≤ Y)
    (hv' : ∀ i j, |(S.blockStep r v i (resp' i)).2 j| ≤ Y)
    (hclose : ∀ i, ∑ c with S.blk c = i, |resp' i c - resp i c| ≤ ε) (hε : 0 ≤ ε)
    {B' : ℝ} (hB'pos : 0 < B') (hB' : S.totalRate r v ≤ B')
    (sel : Ω → Option (Fin (S.p + S.q))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsel : ∀ k, |((univ.filter fun x => sel x = some k).card : ℝ) -
      (Fintype.card Ω : ℝ) * S.optWeight r v k / B'| ≤ δ) :
    (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) *
        S.lyap rs vs (match sel x with
          | none => (r, v)
          | some k => S.optStep resp' r v k).1
          (match sel x with
          | none => (r, v)
          | some k => S.optStep resp' r v k).2) ≤
      (1 - S.mu / B') * S.lyap rs vs r v +
        (δ / Fintype.card Ω) * ∑ k, (S.lyap rs vs (S.optStep resp r v k).1
          (S.optStep resp r v k).2 + S.lyap rs vs r v) + lam Y s * ε := by
  classical
  let f : Ω → ℝ := fun x =>
    S.lyap rs vs (match sel x with
      | none => (r, v)
      | some k => S.optStep resp r v k).1
      (match sel x with
      | none => (r, v)
      | some k => S.optStep resp r v k).2
  let f' : Ω → ℝ := fun x =>
    S.lyap rs vs (match sel x with
      | none => (r, v)
      | some k => S.optStep resp' r v k).1
      (match sel x with
      | none => (r, v)
      | some k => S.optStep resp' r v k).2
  have hlam_nonneg : 0 ≤ lam Y s := by
    unfold lam
    have hfac : 0 ≤ 1 + (1 + Y) * s := by
      have : 0 ≤ (1 + Y) * s := mul_nonneg (by linarith) hs0
      linarith
    positivity
  have hpoint : ∀ x : Ω, f' x ≤ f x + lam Y s * ε := by
    intro x
    cases hselx : sel x with
    | none =>
      simp only [f, f', hselx]
      nlinarith [mul_nonneg hlam_nonneg hε]
    | some kk =>
      simp only [f, f', hselx]
      refine Fin.addCases (motive := fun kk =>
          S.lyap rs vs (S.optStep resp' r v kk).1 (S.optStep resp' r v kk).2 ≤
            S.lyap rs vs (S.optStep resp r v kk).1 (S.optStep resp r v kk).2 +
              lam Y s * ε) ?_ ?_ kk
      · intro j
        simp only [SaddleSystem.optStep, Fin.addCases_left]
        nlinarith [mul_nonneg hlam_nonneg hε]
      · intro i
        simp only [SaddleSystem.optStep, Fin.addCases_right]
        have hstep := lyap_step_perturb (S := S) (r := r) (v := v) (i := i) hr
          (r' := resp' i) (r'' := resp i)
          (h' := fun c hc => hoff i c hc)
          (h'' := fun c hc => (hresp i).2.1 c hc)
          (rs := rs) (vs := vs) (Y := Y) (s := s)
          hY hs0 hs hrs hvs (hb' i) (hb i) (hv' i) (hv i)
        have hclose_le : lam Y s * (∑ c with S.blk c = i, |resp' i c - resp i c|) ≤
            lam Y s * ε := mul_le_mul_of_nonneg_left (hclose i) hlam_nonneg
        linarith
  have hsum_mass : (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ)) = 1 :=
    sum_uniform_mass_gen
  have hmass_nonneg : ∀ x : Ω, 0 ≤ ((Law.uniform Ω).mass x : ℝ) := by
    intro x
    exact_mod_cast (Law.uniform Ω).nonneg x
  have hle : (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) * f' x) ≤
      ∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) * (f x + lam Y s * ε) := by
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (hpoint x) (hmass_nonneg x)
  have hsplit :
      (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) * (f x + lam Y s * ε)) =
        (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) * f x) + lam Y s * ε := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    have hmul : (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) * (lam Y s * ε)) =
        lam Y s * ε := by
      rw [← Finset.sum_mul, hsum_mass, one_mul]
    rw [hmul]
  have hex := drift_general_exact (S := S) (r := r) (v := v) hr hsol resp hresp
    hB'pos hB' sel hδ hsel
  have hex' : (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) * f x) ≤
      (1 - S.mu / B') * S.lyap rs vs r v +
        (δ / Fintype.card Ω) * ∑ k, (S.lyap rs vs (S.optStep resp r v k).1
          (S.optStep resp r v k).2 + S.lyap rs vs r v) := by
    exact hex
  have hfinal : (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) * f' x) ≤
      (1 - S.mu / B') * S.lyap rs vs r v +
        (δ / Fintype.card Ω) * ∑ k, (S.lyap rs vs (S.optStep resp r v k).1
          (S.optStep resp r v k).2 + S.lyap rs vs r v) + lam Y s * ε := by
    linarith [hle, hsplit, hex']
  exact hfinal

-- Sketch: repeat `trial_tail_inexact` (Rbcd/Inexact.lean) / `trial_tail` (Rbcd/Trial.lean) with
-- `drift_general` in place of the drift bound: same invariant, stop bound, and
-- `Gen.Contraction.stopped_tail` with the ρ below.
set_option maxHeartbeats 2000000 in
/-- **Trial tail, general selection, inexact responses.** -/
theorem trial_tail_general {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    (sel : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Ω → Option (Fin (S.p + S.q)))
    (resp resp' : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    {s k : ℝ} (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s) (hk : ∀ i, (S.blockDim i : ℝ) ≤ k)
    (hk0 : 0 ≤ k) {B' Bcut ζ Y ε δ : ℝ} {K : ℕ}
    (hB' : 200 * (2 * (S.p + Bcut) + ∑ j, |S.g j| + (1 + s * k) * (S.N + Bcut) +
      ∑ c, |S.F 0 c|) ≤ B')
    (hT : 0 < (Bcut - 2 * ((∑ c, |rs c|) + ∑ j, |vs j|) - 2 * (S.N + S.p)) / 16)
    (hζ : 0 < ζ) (hY : 0 ≤ Y) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hrs : ∀ c, |rs c| ≤ Y) (hvs : ∀ j, |vs j| ≤ Y)
    (hsel : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ k',
      |((univ.filter fun x => sel r v x = some k').card : ℝ) -
        (Fintype.card Ω : ℝ) * S.optWeight r v k' / B'| ≤ δ)
    (hdom' : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i, S.Dom (resp' r v i))
    (hoff : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut →
      ∀ i c, S.blk c ≠ i → resp' r v i c = r c)
    (hb : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i c,
      |resp r v i c| ≤ Y ∧ |resp' r v i c| ≤ Y ∧
        ∀ j, |(S.blockStep r v i (resp r v i)).2 j| ≤ Y ∧
          |(S.blockStep r v i (resp' r v i)).2 j| ≤ Y)
    (hclose : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i,
      ∑ c with S.blk c = i, |resp' r v i c - resp r v i c| ≤ ε)
    {r₀ : Fin S.N → ℝ} {v₀ : Fin S.p → ℝ} (hr₀ : S.Dom r₀)
    (hstart : (∑ c, |r₀ c|) + ∑ j, |v₀ j| < Bcut) :
    let P := genProcess sel resp' Bcut
    let S₀ := (∑ c, |rs c|) + ∑ j, |vs j|
    let T := (Bcut - 2 * S₀ - 2 * (S.N + S.p)) / 16
    let ρ := (δ * (S.p + S.q : ℝ) / Fintype.card Ω) * (2 * (S₀ + 7 * (S.N + S.p + Bcut)) ^ 2) +
      lam Y s * ε
    let E₀ := S.lyap rs vs r₀ v₀
    ((Law.uniform Ω).probability K
        (fun xs => P.stop (P.run xs (r₀, v₀)) = true ∨
          ζ ≤ S.lyap rs vs (P.run xs (r₀, v₀)).1 (P.run xs (r₀, v₀)).2) : ℝ) ≤
      (E₀ + K * ρ) / T + ((1 - S.mu / B') ^ K * E₀ + K * ρ) / ζ := by
  classical
  let P : Process Ω ((Fin S.N → ℝ) × (Fin S.p → ℝ)) := genProcess sel resp' Bcut
  let S₀ : ℝ := (∑ c, |rs c|) + ∑ j, |vs j|
  let T : ℝ := (Bcut - 2 * S₀ - 2 * (S.N + S.p)) / 16
  let ρ : ℝ := (δ * (S.p + S.q : ℝ) / Fintype.card Ω) *
    (2 * (S₀ + 7 * (S.N + S.p + Bcut)) ^ 2) + lam Y s * ε
  let E₀ : ℝ := S.lyap rs vs r₀ v₀
  change ((Law.uniform Ω).probability K
      (fun xs => P.stop (P.run xs (r₀, v₀)) = true ∨
        ζ ≤ S.lyap rs vs (P.run xs (r₀, v₀)).1 (P.run xs (r₀, v₀)).2) : ℝ) ≤
    (E₀ + K * ρ) / T + ((1 - S.mu / B') ^ K * E₀ + K * ρ) / ζ
  have hS₀_nonneg : 0 ≤ S₀ := by
    dsimp [S₀]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hTpos : 0 < T := hT
  have hnum_pos : 0 < Bcut - 2 * S₀ - 2 * (S.N + S.p) := by
    dsimp [T] at hTpos
    nlinarith [hTpos]
  have hBcut_pos : 0 < Bcut := by
    have hnp0 : (0 : ℝ) ≤ (S.N : ℝ) + S.p := by positivity
    linarith [hS₀_nonneg, hnp0, hnum_pos]
  have hCpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ω)
  have hCne : (Fintype.card Ω : ℝ) ≠ 0 := hCpos.ne'
  have hBpos : 0 < B' := by
    have hinner_pos : 0 < 2 * (S.p + Bcut) + ∑ j, |S.g j| +
        (1 + s * k) * (S.N + Bcut) + ∑ c, |S.F 0 c| := by
      have h1 : 0 < S.p + Bcut := by
        have := (Nat.cast_nonneg S.p : (0 : ℝ) ≤ S.p)
        linarith
      have hg : 0 ≤ ∑ j : Fin S.p, |S.g j| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hfac : 0 ≤ 1 + s * k := by
        have : 0 ≤ s * k := mul_nonneg hs0 hk0
        linarith
      have hNB : 0 ≤ (S.N : ℝ) + Bcut := by positivity
      have h3 : 0 ≤ (1 + s * k) * (S.N + Bcut) := mul_nonneg hfac hNB
      have hF : 0 ≤ ∑ c : Fin S.N, |S.F 0 c| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 < 2 * (S.p + Bcut) := by linarith
      linarith
    have h200 : 0 < 200 * (2 * (S.p + Bcut) + ∑ j, |S.g j| +
        (1 + s * k) * (S.N + Bcut) + ∑ c, |S.F 0 c|) :=
      mul_pos (by norm_num) hinner_pos
    linarith [hB']
  have hlam_nonneg : 0 ≤ lam Y s := by
    unfold lam
    have hfac : 0 ≤ 1 + (1 + Y) * s := by
      have : 0 ≤ (1 + Y) * s := mul_nonneg (by linarith) hs0
      linarith
    positivity
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp [ρ]
    have hterm : 0 ≤ (δ * (S.p + S.q : ℝ) / (Fintype.card Ω : ℝ)) *
        (2 * (S₀ + 7 * (S.N + S.p + Bcut)) ^ 2) := by
      apply mul_nonneg
      · apply div_nonneg
        · exact mul_nonneg hδ (add_nonneg (Nat.cast_nonneg S.p) (Nat.cast_nonneg S.q))
        · exact hCpos.le
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
    have hεterm : 0 ≤ lam Y s * ε := mul_nonneg hlam_nonneg hε
    linarith
  have hκ0 : 0 ≤ S.mu / B' := div_nonneg S.mu_pos.le hBpos.le
  have hstart_stop : P.stop (r₀, v₀) = false := by
    dsimp [P, genProcess]
    have hnot : ¬ Bcut ≤ (∑ c, |r₀ c|) + ∑ j, |v₀ j| := not_le.mpr hstart
    simp [hnot]
  have hsum_norm_nonneg_r : ∀ r : Fin S.N → ℝ, 0 ≤ ∑ c, |r c| :=
    fun r => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum_norm_nonneg_v : ∀ v : Fin S.p → ℝ, 0 ≤ ∑ j, |v j| :=
    fun v => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have stable : ∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ),
      S.Dom st.1 → P.stop st = false → ∀ x : Ω, S.Dom (P.step st x).1 := by
    intro st hdom hstop x
    obtain ⟨r, v⟩ := st
    have hlt : (∑ c, |r c|) + ∑ j, |v j| < Bcut := by
      dsimp [P, genProcess] at hstop
      have hn : ¬ Bcut ≤ (∑ c, |r c|) + ∑ j, |v j| := of_decide_eq_false hstop
      exact not_le.mp hn
    dsimp [P, genProcess]
    cases hselx : sel r v x with
    | none => exact hdom
    | some kk =>
      refine Fin.addCases (motive := fun kk =>
          S.Dom (S.optStep (resp' r v) r v kk).1) ?_ ?_ kk
      · intro j
        simp only [SaddleSystem.optStep, Fin.addCases_left, SaddleSystem.priceStep]
        exact hdom
      · intro i
        simp only [SaddleSystem.optStep, Fin.addCases_right, SaddleSystem.blockStep]
        exact hdom' r v hdom hlt i
  have pos : ∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ),
      S.Dom st.1 → 0 ≤ S.lyap rs vs st.1 st.2 := by
    intro st _
    exact lyap_nonneg_gen S rs vs st.1 st.2
  have hstopT : ∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ),
      S.Dom st.1 → P.stop st = true → T ≤ S.lyap rs vs st.1 st.2 := by
    intro st hdom hstop
    obtain ⟨r, v⟩ := st
    have hge : Bcut ≤ (∑ c, |r c|) + ∑ j, |v j| := by
      dsimp [P, genProcess] at hstop
      exact of_decide_eq_true hstop
    have hnorm := S.norm_le_lyap rs r vs v
    have hnorm' : (∑ c, |r c|) + (∑ j, |v j|) ≤
        2 * S₀ + 2 * (S.N + S.p) + 16 * S.lyap rs vs r v := by
      simpa [S₀] using hnorm
    have hkey : Bcut - 2 * S₀ - 2 * (S.N + S.p) ≤ 16 * S.lyap rs vs r v := by
      linarith
    dsimp [T]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    linarith [hkey]
  have drift : ∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ),
      S.Dom st.1 → P.stop st = false →
      (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) *
        S.lyap rs vs (P.step st x).1 (P.step st x).2) ≤
      (1 - S.mu / B') * S.lyap rs vs st.1 st.2 + ρ := by
    intro st hdom hstop
    obtain ⟨r, v⟩ := st
    have hlt : (∑ c, |r c|) + ∑ j, |v j| < Bcut := by
      dsimp [P, genProcess] at hstop
      have hn : ¬ Bcut ≤ (∑ c, |r c|) + ∑ j, |v j| := of_decide_eq_false hstop
      exact not_le.mp hn
    have hRr_le : (∑ c, |r c|) ≤ Bcut := by
      have := hsum_norm_nonneg_v v
      linarith
    have hVv_le : (∑ j, |v j|) ≤ Bcut := by
      have := hsum_norm_nonneg_r r
      linarith
    have hfac : 0 ≤ 1 + s * k := by
      have : 0 ≤ s * k := mul_nonneg hs0 hk0
      linarith
    have htot := S.totalRate_le hs hs0 hk r v
    have hinner_le :
        2 * (S.p + ∑ j, |v j|) + ∑ j, |S.g j| +
          (1 + s * k) * (S.N + ∑ c, |r c|) + ∑ c, |S.F 0 c| ≤
        2 * (S.p + Bcut) + ∑ j, |S.g j| +
          (1 + s * k) * (S.N + Bcut) + ∑ c, |S.F 0 c| := by
      have ha : 2 * (S.p + ∑ j, |v j|) ≤ 2 * (S.p + Bcut) := by nlinarith
      have hb : (1 + s * k) * (S.N + ∑ c, |r c|) ≤
          (1 + s * k) * (S.N + Bcut) := by
        apply mul_le_mul_of_nonneg_left _ hfac
        have := (Nat.cast_nonneg S.N : (0 : ℝ) ≤ S.N)
        linarith
      linarith
    have hBstate : S.totalRate r v ≤ B' := by
      have hscale : 200 * (2 * (S.p + ∑ j, |v j|) + ∑ j, |S.g j| +
          (1 + s * k) * (S.N + ∑ c, |r c|) + ∑ c, |S.F 0 c|) ≤
          200 * (2 * (S.p + Bcut) + ∑ j, |S.g j| +
            (1 + s * k) * (S.N + Bcut) + ∑ c, |S.F 0 c|) :=
        mul_le_mul_of_nonneg_left hinner_le (by norm_num)
      linarith
    let M : ℝ := 7 * ((S.N : ℝ) + S.p + Bcut)
    have hM_nonneg : 0 ≤ M := by
      dsimp [M]
      have hNB : 0 ≤ (S.N : ℝ) + S.p + Bcut := by
        have h1 : (0 : ℝ) ≤ S.N := Nat.cast_nonneg S.N
        have h2 : (0 : ℝ) ≤ S.p := Nat.cast_nonneg S.p
        linarith [hBcut_pos]
      positivity
    let Q : ℝ := (S₀ + M) ^ 2
    have hQ_nonneg : 0 ≤ Q := by
      dsimp [Q]
      exact sq_nonneg _
    have hE_le : S.lyap rs vs r v ≤ Q := by
      have hrM : (∑ c, |r c|) ≤ M := by
        have h1 : (∑ c, |r c|) ≤ Bcut := hRr_le
        have h2 : Bcut ≤ M := by
          dsimp [M]
          have h1' : (0 : ℝ) ≤ S.N := Nat.cast_nonneg S.N
          have h2' : (0 : ℝ) ≤ S.p := Nat.cast_nonneg S.p
          nlinarith
        linarith
      have hvM : (∑ j, |v j|) ≤ M := by
        have h1 : (∑ j, |v j|) ≤ Bcut := hVv_le
        have h2 : Bcut ≤ M := by
          dsimp [M]
          have h1' : (0 : ℝ) ≤ S.N := Nat.cast_nonneg S.N
          have h2' : (0 : ℝ) ≤ S.p := Nat.cast_nonneg S.p
          nlinarith
        linarith
      have hly := lyap_le_of_norms_gen S rs r vs v hM_nonneg hrM hvM
      have hQeq : ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 = Q := by
        dsimp [Q, S₀]
      rwa [hQeq] at hly
    have hEk_le : ∀ kk : Fin (S.p + S.q),
        S.lyap rs vs (S.optStep (resp r v) r v kk).1
          (S.optStep (resp r v) r v kk).2 ≤ Q := by
      intro kk
      have hnorm := S.norm_after_option hdom (resp r v) (hresp r v hdom) kk
      have hsum_le_M : (∑ c, |(S.optStep (resp r v) r v kk).1 c|) +
          (∑ j, |(S.optStep (resp r v) r v kk).2 j|) ≤ M := by
        have hRr0 := hsum_norm_nonneg_r r
        have hVv0 := hsum_norm_nonneg_v v
        have hle : (S.N : ℝ) + S.p + (∑ c, |r c|) + (∑ j, |v j|) ≤
            (S.N : ℝ) + S.p + Bcut := by linarith
        have h1 : 7 * (S.N + S.p + ∑ c, |r c| + ∑ j, |v j|) ≤
            7 * ((S.N : ℝ) + S.p + Bcut) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          simpa [add_assoc] using hle
        dsimp [M]
        linarith
      have hr_opt : (∑ c, |(S.optStep (resp r v) r v kk).1 c|) ≤ M := by
        have h0 := hsum_norm_nonneg_v (S.optStep (resp r v) r v kk).2
        linarith
      have hv_opt : (∑ j, |(S.optStep (resp r v) r v kk).2 j|) ≤ M := by
        have h0 := hsum_norm_nonneg_r (S.optStep (resp r v) r v kk).1
        linarith
      have hly := lyap_le_of_norms_gen S rs
        (S.optStep (resp r v) r v kk).1 vs
        (S.optStep (resp r v) r v kk).2 hM_nonneg hr_opt hv_opt
      have hQeq : ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 = Q := by
        dsimp [Q, S₀]
      rwa [hQeq] at hly
    have hsumQ : (∑ k : Fin (S.p + S.q),
        (S.lyap rs vs (S.optStep (resp r v) r v k).1
          (S.optStep (resp r v) r v k).2 + S.lyap rs vs r v)) ≤
        (S.p + S.q : ℝ) * (2 * Q) := by
      calc
        (∑ k : Fin (S.p + S.q),
            (S.lyap rs vs (S.optStep (resp r v) r v k).1
              (S.optStep (resp r v) r v k).2 + S.lyap rs vs r v))
            ≤ ∑ k : Fin (S.p + S.q), (2 * Q) := by
              apply Finset.sum_le_sum
              intro k _
              have h1 := hEk_le k
              linarith
        _ = (S.p + S.q : ℝ) * (2 * Q) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcast : ((Fintype.card (Fin (S.p + S.q)) : ℕ) : ℝ) = (S.p + S.q : ℝ) := by
                simp
              simpa [hcast] using (mul_comm ((S.p + S.q : ℝ)) (2 * Q))
    have herror : (δ / (Fintype.card Ω : ℝ)) *
        (∑ k : Fin (S.p + S.q),
          (S.lyap rs vs (S.optStep (resp r v) r v k).1
            (S.optStep (resp r v) r v k).2 + S.lyap rs vs r v)) ≤
        (δ * (S.p + S.q : ℝ) / Fintype.card Ω) * (2 * Q) := by
      calc
        (δ / (Fintype.card Ω : ℝ)) *
            (∑ k : Fin (S.p + S.q),
              (S.lyap rs vs (S.optStep (resp r v) r v k).1
                (S.optStep (resp r v) r v k).2 + S.lyap rs vs r v))
            ≤ (δ / (Fintype.card Ω : ℝ)) * ((S.p + S.q : ℝ) * (2 * Q)) :=
              mul_le_mul_of_nonneg_left hsumQ (div_nonneg hδ hCpos.le)
        _ = (δ * (S.p + S.q : ℝ) / Fintype.card Ω) * (2 * Q) := by
              field_simp [hCne]
    have hρ_eq : ρ = (δ * (S.p + S.q : ℝ) / Fintype.card Ω) * (2 * Q) + lam Y s * ε := by
      rfl
    have hstep_eq : ∀ x : Ω, P.step (r, v) x =
        match sel r v x with
        | none => (r, v)
        | some k => S.optStep (resp' r v) r v k := by
      intro x
      rfl
    simp_rw [hstep_eq]
    by_cases hN0 : S.N = 0
    · have hfun_eq : resp' r v = resp r v := by
        funext i c
        have hc : c.val < 0 := by simpa [hN0] using c.isLt
        omega
      have hsum_eq :
          (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) *
            S.lyap rs vs (match sel r v x with
              | none => (r, v)
              | some k => S.optStep (resp' r v) r v k).1
              (match sel r v x with
              | none => (r, v)
              | some k => S.optStep (resp' r v) r v k).2) =
          ∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) *
            S.lyap rs vs (match sel r v x with
              | none => (r, v)
              | some k => S.optStep (resp r v) r v k).1
              (match sel r v x with
              | none => (r, v)
              | some k => S.optStep (resp r v) r v k).2 := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [hfun_eq]
      rw [hsum_eq]
      have hdr := drift_general_exact (S := S) (r := r) (v := v) hdom hsol
        (resp r v) (fun i => hresp r v hdom i) hBpos hBstate
        (sel r v) hδ (hsel r v hdom hlt)
      have hkey : (δ / (Fintype.card Ω : ℝ)) *
          (∑ k : Fin (S.p + S.q),
            (S.lyap rs vs (S.optStep (resp r v) r v k).1
              (S.optStep (resp r v) r v k).2 + S.lyap rs vs r v)) ≤
          (δ * (S.p + S.q : ℝ) / Fintype.card Ω) * (2 * Q) + lam Y s * ε := by
        have hεterm : 0 ≤ lam Y s * ε := mul_nonneg hlam_nonneg hε
        linarith [herror]
      have hcomb := add_le_add (le_refl ((1 - S.mu / B') * S.lyap rs vs r v)) hkey
      have hstep := le_trans hdr hcomb
      rw [hρ_eq]
      exact hstep
    · have hNpos : 0 < S.N := Nat.pos_of_ne_zero hN0
      let c0 : Fin S.N := ⟨0, hNpos⟩
      have hbi := hb r v hdom hlt
      have hb1 : ∀ i c, |resp r v i c| ≤ Y := fun i c => (hbi i c).1
      have hb2 : ∀ i c, |resp' r v i c| ≤ Y := fun i c => (hbi i c).2.1
      have hv1 : ∀ i j, |(S.blockStep r v i (resp r v i)).2 j| ≤ Y :=
        fun i j => (hbi i c0).2.2 j |>.1
      have hv2 : ∀ i j, |(S.blockStep r v i (resp' r v i)).2 j| ≤ Y :=
        fun i j => (hbi i c0).2.2 j |>.2
      have hdr := drift_general (S := S) (r := r) (v := v) (B' := B')
        hdom hsol
        (resp r v) (resp' r v) (fun i => hresp r v hdom i)
        (fun i c hc => hoff r v hdom hlt i c hc)
        hY hs0 hs hrs hvs hb1 hb2 hv1 hv2
        (fun i => hclose r v hdom hlt i) hε hBpos hBstate
        (sel r v) hδ (hsel r v hdom hlt)
      have herr' := add_le_add (le_refl ((1 - S.mu / B') * S.lyap rs vs r v)) herror
      have hcomb : (1 - S.mu / B') * S.lyap rs vs r v +
          δ / (Fintype.card Ω : ℝ) *
            (∑ k, (S.lyap rs vs (S.optStep (resp r v) r v k).1
              (S.optStep (resp r v) r v k).2 + S.lyap rs vs r v)) + lam Y s * ε ≤
          (1 - S.mu / B') * S.lyap rs vs r v + ρ := by
        rw [hρ_eq]
        calc
          (1 - S.mu / B') * S.lyap rs vs r v +
              δ / (Fintype.card Ω : ℝ) *
                (∑ k, (S.lyap rs vs (S.optStep (resp r v) r v k).1
                  (S.optStep (resp r v) r v k).2 + S.lyap rs vs r v)) + lam Y s * ε =
              ((1 - S.mu / B') * S.lyap rs vs r v +
                δ / (Fintype.card Ω : ℝ) *
                  (∑ k, (S.lyap rs vs (S.optStep (resp r v) r v k).1
                    (S.optStep (resp r v) r v k).2 + S.lyap rs vs r v))) +
                lam Y s * ε := by ring
          _ ≤ ((1 - S.mu / B') * S.lyap rs vs r v +
                (δ * (S.p + S.q : ℝ) / Fintype.card Ω) * (2 * Q)) +
                lam Y s * ε := add_le_add herr' (le_refl (lam Y s * ε))
          _ = (1 - S.mu / B') * S.lyap rs vs r v +
                ((δ * (S.p + S.q : ℝ) / Fintype.card Ω) * (2 * Q) + lam Y s * ε) := by
                ring
      exact le_trans hdr hcomb
  have htail_with : ∀ (κ' : ℝ), 0 ≤ κ' → κ' ≤ 1 →
      (∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ), S.Dom st.1 → P.stop st = false →
        (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) *
          S.lyap rs vs (P.step st x).1 (P.step st x).2) ≤
        (1 - κ') * S.lyap rs vs st.1 st.2 + ρ) →
      ((Law.uniform Ω).probability K
        (fun xs => P.stop (P.run xs (r₀, v₀)) = true ∨
          ζ ≤ S.lyap rs vs (P.run xs (r₀, v₀)).1 (P.run xs (r₀, v₀)).2) : ℝ) ≤
        (E₀ + K * ρ) / T + ((1 - κ') ^ K * E₀ + K * ρ) / ζ := by
    intro κ' hκ'0 hκ'1 hdr'
    have htail := Gen.Contraction.stopped_tail P (Law.uniform Ω)
      (fun st : (Fin S.N → ℝ) × (Fin S.p → ℝ) => S.Dom st.1)
      (fun st : (Fin S.N → ℝ) × (Fin S.p → ℝ) => S.lyap rs vs st.1 st.2)
      hκ'0 hκ'1 hρ_nonneg hTpos hζ stable pos hstopT
      (by
        intro st hdom hstop
        have h := hdr' st hdom hstop
        simpa using h)
      K (r₀, v₀) hr₀ hstart_stop
    simpa [E₀] using htail
  by_cases hκ1 : S.mu / B' ≤ 1
  · exact htail_with (S.mu / B') hκ0 hκ1 drift
  · have hκ1gt : 1 < S.mu / B' := lt_of_not_ge hκ1
    have hNp_zero : S.N + S.p = 0 := by
      by_contra hne
      have hNp_ge : (1 : ℝ) ≤ (S.N : ℝ) + S.p := by
        have hnat : 1 ≤ S.N + S.p := Nat.one_le_iff_ne_zero.mpr hne
        exact_mod_cast hnat
      have hBcut_gt : 2 * ((S.N : ℝ) + S.p) < Bcut := by
        linarith [hS₀_nonneg, hnum_pos]
      have hBcut_gt2 : (2 : ℝ) < Bcut := by linarith
      have hinner_gt : 4 < 2 * (S.p + Bcut) + ∑ j, |S.g j| +
          (1 + s * k) * (S.N + Bcut) + ∑ c, |S.F 0 c| := by
        have h1 : (2 : ℝ) < S.p + Bcut := by
          have hp0 : (0 : ℝ) ≤ S.p := Nat.cast_nonneg S.p
          linarith
        have h2 : 4 < 2 * (S.p + Bcut) := by linarith
        have hg : 0 ≤ ∑ j : Fin S.p, |S.g j| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hfac : 0 ≤ 1 + s * k := by
          have : 0 ≤ s * k := mul_nonneg hs0 hk0
          linarith
        have hNB : 0 ≤ (S.N : ℝ) + Bcut := by positivity
        have h3 : 0 ≤ (1 + s * k) * (S.N + Bcut) := mul_nonneg hfac hNB
        have hF : 0 ≤ ∑ c : Fin S.N, |S.F 0 c| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hB_gt : (1 : ℝ) < B' := by
        have h800 : (800 : ℝ) < 200 * (2 * (S.p + Bcut) + ∑ j, |S.g j| +
            (1 + s * k) * (S.N + Bcut) + ∑ c, |S.F 0 c|) := by
          nlinarith [hinner_gt]
        linarith [hB']
      have hBltmu : B' < S.mu := by
        have := (lt_div_iff₀ hBpos).mp hκ1gt
        linarith
      linarith [S.mu_le_one]
    have hN_zero : S.N = 0 := by omega
    have hp_zero : S.p = 0 := by omega
    have hE0_zero : E₀ = 0 := by
      dsimp [E₀, SaddleSystem.lyap]
      have hDv : BlockFlow.D vs v₀ = 0 := by
        rw [D_eq_sum_D1_gen]
        apply Finset.sum_eq_zero
        intro j _
        have hj := j.isLt
        omega
      have hDr : BlockFlow.D rs r₀ = 0 := by
        rw [D_eq_sum_D1_gen]
        apply Finset.sum_eq_zero
        intro c _
        have hc := c.isLt
        omega
      rw [hDv, hDr]
      ring
    have hdrift_one : ∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ),
        S.Dom st.1 → P.stop st = false →
        (∑ x : Ω, ((Law.uniform Ω).mass x : ℝ) *
          S.lyap rs vs (P.step st x).1 (P.step st x).2) ≤
        (1 - (1 : ℝ)) * S.lyap rs vs st.1 st.2 + ρ := by
      intro st hdom hstop
      have h1 := drift st hdom hstop
      have hEpos : 0 ≤ S.lyap rs vs st.1 st.2 := lyap_nonneg_gen S rs vs st.1 st.2
      have hcoef : 1 - S.mu / B' ≤ 0 := by linarith
      have hmul : (1 - S.mu / B') * S.lyap rs vs st.1 st.2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoef hEpos
      linarith
    have htail1 := htail_with 1 (by norm_num) le_rfl hdrift_one
    have heqR : (E₀ + K * ρ) / T + ((1 - (1 : ℝ)) ^ K * E₀ + K * ρ) / ζ =
        (E₀ + K * ρ) / T + ((1 - S.mu / B') ^ K * E₀ + K * ρ) / ζ := by
      rw [hE0_zero]
      ring
    rw [← heqR]
    exact htail1

end BlockFlow.Rbcd.SaddleSystem

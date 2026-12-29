import BlockFlow.Rbcd.Trial

/-!
# Inexact block responses (task R5i)

The paper solves blocks "to inverse-polynomial residual" (§5.2, Implementation) and leaves the
robustness of the analysis implicit. Here: replacing an exact block response by a nearby one
changes the Lyapunov value by at most `Λ · (ℓ¹ distance on the block)`, so the drift
inequality (R5) and the trial tail (R5c) hold with one extra additive error per step.

`Λ = 4Y(1 + (1 + Y)s)` where `Y` bounds every coordinate involved and `s` bounds the row sums
`Σ_j |M c j|`.

Frozen (manager-written, PLAN D10/D11).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset Engine.Independent Engine.Stochastic

variable {S : SaddleSystem}

/-- The perturbation constant. -/
def lam (Y s : ℝ) : ℝ := 4 * Y * (1 + (1 + Y) * s)

private lemma H_lipschitz_inexact (a b : ℝ) : |H a - H b| ≤ |a - b| := by
  have hsum : D1 a b + D1 b a = (H a - H b) * (a - b) := by
    unfold D1; ring
  have h1 := D1_nonneg a b
  have h2 := D1_nonneg b a
  have hu := D1_upper a b
  have hu2 := D1_upper b a
  have hing : (b - a) ^ 2 = (a - b) ^ 2 := by ring
  have habsprod : |(H a - H b) * (a - b)| ≤ (a - b) ^ 2 := by
    rw [← hsum]
    have hpos : 0 ≤ D1 a b + D1 b a := by linarith
    rw [abs_of_nonneg hpos]
    linarith
  have habsprod' : |H a - H b| * |a - b| ≤ |a - b| ^ 2 := by
    rw [abs_mul, ← sq_abs (a - b)] at habsprod
    exact habsprod
  by_cases h : |a - b| = 0
  · have hz : a - b = 0 := abs_eq_zero.mp h
    have hab : a = b := sub_eq_zero.mp hz
    subst hab
    simp
  · have hpos : 0 < |a - b| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
    have hsq : |a - b| ^ 2 = |a - b| * |a - b| := by ring
    rw [hsq] at habsprod'
    exact le_of_mul_le_mul_right habsprod' hpos

private lemma D_eq_sum_D1_inexact {d : ℕ} (x y : Fin d → ℝ) :
    BlockFlow.D x y = ∑ i, D1 (x i) (y i) := by
  unfold BlockFlow.D BlockFlow.Phi BlockFlow.dot BlockFlow.HVec D1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply]

private lemma D1_perturb_inexact {x y y' Y : ℝ} (hY : 0 ≤ Y)
    (hx : |x| ≤ Y) (hy : |y| ≤ Y) (hy' : |y'| ≤ Y) :
    |D1 x y - D1 x y'| ≤ 4 * Y * |y - y'| := by
  have hthree := D1_three_point x y' y
  have hdiff : D1 x y - D1 x y' = D1 y' y + (H y' - H y) * (x - y') := by
    linarith
  have hD : |D1 y' y| ≤ (y - y') ^ 2 / 2 := by
    rw [abs_of_nonneg (D1_nonneg y' y)]
    have hsq : (y' - y) ^ 2 = (y - y') ^ 2 := by ring
    rw [← hsq]
    exact D1_upper y' y
  have hlip := H_lipschitz_inexact y' y
  have hxclose : |x - y'| ≤ 2 * Y := by
    have h := abs_sub x y'
    linarith [abs_nonneg x, abs_nonneg y']
  have hΔ : |y - y'| ≤ 2 * Y := by
    have h := abs_sub y y'
    linarith [abs_nonneg y, abs_nonneg y']
  have hsq : (y - y') ^ 2 / 2 ≤ (2 * Y) * |y - y'| := by
    have h1 : (y - y') ^ 2 = |y - y'| * |y - y'| := by
      rw [← sq_abs]; ring
    have h2 : |y - y'| * |y - y'| ≤ |y - y'| * (2 * Y) :=
      mul_le_mul_of_nonneg_left hΔ (abs_nonneg _)
    nlinarith [abs_nonneg (y - y')]
  have hprod : |(H y' - H y) * (x - y')| ≤ (2 * Y) * |y - y'| := by
    rw [abs_mul]
    have h1 : |H y' - H y| ≤ |y - y'| := by
      simpa [abs_sub_comm] using hlip
    have h2 : |H y' - H y| * |x - y'| ≤ |y - y'| * (2 * Y) :=
      mul_le_mul h1 hxclose (abs_nonneg _) (abs_nonneg _)
    have hcomm : (2 * Y) * |y - y'| = |y - y'| * (2 * Y) := by ring
    linarith
  calc
    |D1 x y - D1 x y'|
        = |D1 y' y + (H y' - H y) * (x - y')| := by rw [hdiff]
    _ ≤ |D1 y' y| + |(H y' - H y) * (x - y')| := abs_add_le _ _
    _ ≤ 4 * Y * |y - y'| := by
          linarith [hsq, hprod]

private lemma Hinv_diff_bound_inexact {a b Y : ℝ} (hY : 0 ≤ Y)
    (ha : |a| ≤ Y) (hb : |b| ≤ Y) :
    |a - b| ≤ (1 + Y) * |H a - H b| := by
  have hmax : max |a| |b| ≤ Y := max_le ha hb
  have hdenpos : 0 < 2 * (1 + max |a| |b|) := by
    have := abs_nonneg a
    have := le_max_left |a| |b|
    linarith
  have hlow1 := D1_lower a b
  have hlow2 := D1_lower b a
  have hmax2 : max |b| |a| = max |a| |b| := max_comm _ _
  rw [hmax2] at hlow2
  have hsum : D1 a b + D1 b a = (H a - H b) * (a - b) := by
    unfold D1; ring
  have h1M : (a - b) ^ 2 / (1 + Y) ≤ (a - b) ^ 2 / (1 + max |a| |b|) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _)
    · linarith [abs_nonneg a, le_max_left |a| |b|]
    · linarith
  have hsumlow : (a - b) ^ 2 / (1 + Y) ≤ D1 a b + D1 b a := by
    have hba : (b - a) ^ 2 = (a - b) ^ 2 := by ring
    rw [hba] at hlow2
    have hmid : (a - b) ^ 2 / (1 + max |a| |b|) =
        (a - b) ^ 2 / (2 * (1 + max |a| |b|)) +
          (a - b) ^ 2 / (2 * (1 + max |a| |b|)) := by
      field_simp [hdenpos.ne']
      ring
    linarith [h1M, hlow1, hlow2, hmid]
  have hdenY : 0 < 1 + Y := by linarith [abs_nonneg a]
  have hprod : (a - b) ^ 2 / (1 + Y) ≤ |H a - H b| * |a - b| := by
    calc
      (a - b) ^ 2 / (1 + Y) ≤ (H a - H b) * (a - b) := by
        rw [← hsum]; exact hsumlow
      _ ≤ |(H a - H b) * (a - b)| := le_abs_self _
      _ = |H a - H b| * |a - b| := abs_mul _ _
  by_cases h0 : |a - b| = 0
  · rw [h0]
    exact mul_nonneg (by linarith) (abs_nonneg _)
  · have habs : 0 < |a - b| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have heq : (a - b) ^ 2 = |a - b| * |a - b| := by
      rw [← sq_abs]; ring
    rw [heq] at hprod
    have hmul : |a - b| * (|a - b| / (1 + Y)) ≤ |a - b| * |H a - H b| := by
      have : |a - b| * (|a - b| / (1 + Y)) = |a - b| * |a - b| / (1 + Y) := by ring
      rw [this]
      calc
        |a - b| * |a - b| / (1 + Y) ≤ |H a - H b| * |a - b| := hprod
        _ = |a - b| * |H a - H b| := by ring
    have hdiv := le_of_mul_le_mul_left hmul habs
    have hdiv' : |a - b| ≤ (1 + Y) * |H a - H b| := by
      have h := (div_le_iff₀ hdenY).mp hdiv
      calc
        |a - b| ≤ |H a - H b| * (1 + Y) := h
        _ = (1 + Y) * |H a - H b| := by ring
    exact hdiv'


private lemma l2Norm_le_l1Norm_inexact {d : ℕ} (x : Fin d → ℝ) :
    BlockFlow.l2Norm x ≤ ∑ i, |x i| := by
  unfold BlockFlow.l2Norm
  have hS : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [Real.sqrt_le_left hS]
  have hterm : ∀ i, x i ^ 2 ≤ |x i| * ∑ j, |x j| := by
    intro i
    have hle : |x i| ≤ ∑ j, |x j| :=
      Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (by simp)
    have hmul := mul_le_mul_of_nonneg_left hle (abs_nonneg (x i))
    calc
      x i ^ 2 = |x i| * |x i| := by rw [← sq_abs]; ring
      _ ≤ |x i| * ∑ j, |x j| := hmul
  calc
    ∑ i, x i ^ 2 ≤ ∑ i, |x i| * ∑ j, |x j| := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, |x i|) * (∑ j, |x j|) := by rw [Finset.sum_mul]
    _ = (∑ i, |x i|) ^ 2 := by ring

private lemma D_le_sq_l1_half_inexact {d : ℕ} (x y : Fin d → ℝ) :
    BlockFlow.D x y ≤ ((∑ i, |x i|) + (∑ i, |y i|)) ^ 2 / 2 := by
  have hlin : (∑ i, |x i - y i|) ≤ (∑ i, |x i|) + (∑ i, |y i|) := by
    calc
      ∑ i, |x i - y i| ≤ ∑ i, (|x i| + |y i|) :=
            Finset.sum_le_sum fun i _ => abs_sub _ _
      _ = (∑ i, |x i|) + (∑ i, |y i|) := Finset.sum_add_distrib
  have hlin0 : 0 ≤ ∑ i, |(x - y) i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsqrt : BlockFlow.l2Norm (x - y) ≤ ∑ i, |(x - y) i| :=
    l2Norm_le_l1Norm_inexact (x - y)
  have hup := BlockFlow.D_upper x y
  have hsq : BlockFlow.l2Norm (x - y) ^ 2 ≤ (∑ i, |(x - y) i|) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hlin' : (∑ i, |(x - y) i|) = ∑ i, |x i - y i| := by
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have hlin_sq : (∑ i, |x i - y i|) ^ 2 ≤ ((∑ i, |x i|) + (∑ i, |y i|)) ^ 2 := by
    apply pow_le_pow_left₀
    · exact Finset.sum_nonneg fun i _ => abs_nonneg _
    · exact hlin
  calc
    BlockFlow.D x y ≤ BlockFlow.l2Norm (x - y) ^ 2 / 2 := hup
    _ ≤ (∑ i, |x i - y i|) ^ 2 / 2 := by
          rw [hlin'] at hsq
          exact div_le_div_of_nonneg_right hsq (by norm_num)
    _ ≤ ((∑ i, |x i|) + (∑ i, |y i|)) ^ 2 / 2 :=
          div_le_div_of_nonneg_right hlin_sq (by norm_num)

private lemma lyap_le_of_norms_inexact (S : SaddleSystem) (rs r : Fin S.N → ℝ)
    (vs v : Fin S.p → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hr : (∑ c, |r c|) ≤ M) (hv : (∑ j, |v j|) ≤ M) :
    S.lyap rs vs r v ≤ ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 := by
  have hSr0 : 0 ≤ ∑ c, |rs c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSv0 : 0 ≤ ∑ j, |vs j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDv := D_le_sq_l1_half_inexact vs v
  have hDr := D_le_sq_l1_half_inexact rs r
  have hv_le : (∑ j, |vs j|) + (∑ j, |v j|) ≤ (∑ j, |vs j|) + M := by linarith
  have hr_le : (∑ c, |rs c|) + (∑ c, |r c|) ≤ (∑ c, |rs c|) + M := by linarith
  have hDv2 : BlockFlow.D vs v ≤ ((∑ j, |vs j|) + M) ^ 2 / 2 := by
    refine le_trans hDv (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact pow_le_pow_left₀ (by positivity) hv_le 2
  have hDr2 : BlockFlow.D rs r ≤ ((∑ c, |rs c|) + M) ^ 2 / 2 := by
    refine le_trans hDr (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact pow_le_pow_left₀ (by positivity) hr_le 2
  have hDv3 : BlockFlow.D vs v ≤ ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 / 2 := by
    refine le_trans hDv2 (div_le_div_of_nonneg_right ?_ (by norm_num))
    have hle : (∑ j, |vs j|) + M ≤ (∑ c, |rs c|) + (∑ j, |vs j|) + M := by
      linarith
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hDr3 : BlockFlow.D rs r ≤ ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 / 2 := by
    refine le_trans hDr2 (div_le_div_of_nonneg_right ?_ (by norm_num))
    have hle : (∑ c, |rs c|) + M ≤ (∑ c, |rs c|) + (∑ j, |vs j|) + M := by
      linarith
    exact pow_le_pow_left₀ (by positivity) hle 2
  unfold SaddleSystem.lyap
  have hhalf : ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 / 2 +
      ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 / 2 =
      ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 := by ring
  linarith

-- Sketch: lyap = D vs v' + D rs r'. (1) Scalar Bregman: for |y|, |y'| ≤ Y,
-- D1 x y − D1 x y' = (H y' − H y)(x − y) − ∫_y^{y'} (H y' − H t) dt, so
-- |D1 x y − D1 x y'| ≤ (|x| + 3Y)|y − y'| ≤ 4Y |y − y'| when |x| ≤ Y (H is 1-Lipschitz; find
-- or prove `|H a − H b| ≤ |a − b|` from the piecewise-linear definition in Gen/Breg). Avoid the
-- integral: use the mean value theorem / convexity of Phi1 (Phi1' = H) to get the same bound,
-- or prove `|Phi1 a − Phi1 b − H b (a − b)| ≤ |a − b|^2` directly. (2) Prices: v'_j =
-- Hinv(H(v_j) − Σ_c M c j (r' c − r c) / R_i); H has slope ≥ 1/(1+Y) on [−Y, Y] (on the
-- segment [2^k − 1, 2^{k+1} − 1] the slope is 2^{-k} ≥ 1/(1+t)), hence Hinv is
-- (1+Y)-Lipschitz between values bounded by Y; R_i ≥ 200 (bCoef ≥ card ≥ 1 when the block is
-- nonempty; if it is empty, r' = r'' everywhere and both sides agree); so
-- Σ_j |v'_j − v''_j| ≤ (1+Y) (s/200) Σ_{c ∈ block} |r' c − r'' c|. (3) Sum: Σ_c over the block
-- (r', r'' agree off the block) and Σ_j; 4Y + 4Y(1+Y)s/200 ≤ lam Y s.
/-- **One-step perturbation.** -/
theorem lyap_step_perturb {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r) {i : Fin S.q}
    {r' r'' : Fin S.N → ℝ} (h' : ∀ c, S.blk c ≠ i → r' c = r c)
    (h'' : ∀ c, S.blk c ≠ i → r'' c = r c)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {Y s : ℝ} (hY : 0 ≤ Y) (hs0 : 0 ≤ s)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s)
    (hrs : ∀ c, |rs c| ≤ Y) (hvs : ∀ j, |vs j| ≤ Y)
    (hb' : ∀ c, |r' c| ≤ Y) (hb'' : ∀ c, |r'' c| ≤ Y)
    (hv' : ∀ j, |(S.blockStep r v i r').2 j| ≤ Y) (hv'' : ∀ j, |(S.blockStep r v i r'').2 j| ≤ Y) :
    S.lyap rs vs (S.blockStep r v i r').1 (S.blockStep r v i r').2 ≤
      S.lyap rs vs (S.blockStep r v i r'').1 (S.blockStep r v i r'').2 +
        lam Y s * ∑ c with S.blk c = i, |r' c - r'' c| := by
  classical
  set Δ : ℝ := ∑ c with S.blk c = i, |r' c - r'' c| with hΔdef
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hne : (Finset.univ.filter fun c : Fin S.N => S.blk c = i).Nonempty
  · obtain ⟨c0, hc0mem⟩ := hne
    have hc0 : S.blk c0 = i := (Finset.mem_filter.mp hc0mem).2
    set R : ℝ := S.blockRate r v i with hRdef
    have hcard : (1 : ℝ) ≤ ((Finset.univ.filter fun c : Fin S.N => S.blk c = i).card : ℝ) := by
      have : 0 < (Finset.univ.filter fun c : Fin S.N => S.blk c = i).card :=
        Finset.card_pos.mpr ⟨c0, hc0mem⟩
      exact_mod_cast this
    have hb1 : 1 ≤ S.bCoef r i := by
      unfold SaddleSystem.bCoef
      have hsum : 0 ≤ ∑ c with S.blk c = i, |r c| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hRge : 200 ≤ R := by
      dsimp [R]
      unfold SaddleSystem.blockRate
      have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsuma : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
        Finset.sum_nonneg fun j _ => mul_nonneg
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (by unfold SaddleSystem.aCoef; linarith [abs_nonneg (v j)])
      nlinarith
    have hRpos : 0 < R := by linarith
    have hRne : R ≠ 0 := hRpos.ne'
    -- price part: bound the sum of coordinate changes
    let l1 : Fin S.p → ℝ := fun j => -((∑ c, S.M c j * (r' c - r c)) / R)
    let l2 : Fin S.p → ℝ := fun j => -((∑ c, S.M c j * (r'' c - r c)) / R)
    have hcomp1 : ∀ j, (S.blockStep r v i r').2 j = Hinv (H (v j) + l1 j) := by
      intro j
      simp only [SaddleSystem.blockStep, l1]
      rw [sub_eq_add_neg]
    have hcomp2 : ∀ j, (S.blockStep r v i r'').2 j = Hinv (H (v j) + l2 j) := by
      intro j
      simp only [SaddleSystem.blockStep, l2]
      rw [sub_eq_add_neg]
    have hlsupport : ∀ j, (∑ c, S.M c j * (r' c - r'' c)) =
        ∑ c with S.blk c = i, S.M c j * (r' c - r'' c) := by
      intro j
      rw [show (∑ c with S.blk c = i, S.M c j * (r' c - r'' c)) =
          ∑ c, if S.blk c = i then S.M c j * (r' c - r'' c) else 0 from
            Finset.sum_filter _ _]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : S.blk c = i
      · rw [if_pos hc]
      · rw [if_neg hc, h' c hc, h'' c hc]
        ring
    have hldiff : ∀ j, l1 j - l2 j = -((∑ c, S.M c j * (r' c - r'' c)) / R) := by
      intro j
      have hsubsum : (∑ c, S.M c j * (r' c - r c)) -
          (∑ c, S.M c j * (r'' c - r c)) =
          ∑ c, S.M c j * (r' c - r'' c) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro c _
        ring
      dsimp [l1, l2]
      rw [show -((∑ c, S.M c j * (r' c - r c)) / R) -
            -((∑ c, S.M c j * (r'' c - r c)) / R) =
          -(((∑ c, S.M c j * (r' c - r c)) -
             (∑ c, S.M c j * (r'' c - r c))) / R) by
            rw [sub_div]; ring]
      rw [hsubsum]
    have hprice : (∑ j, |(S.blockStep r v i r').2 j - (S.blockStep r v i r'').2 j|) ≤
        (1 + Y) * (s / 200) * Δ := by
      have hcoord : ∀ j, |(S.blockStep r v i r').2 j - (S.blockStep r v i r'').2 j| ≤
          (1 + Y) * (|∑ c, S.M c j * (r' c - r'' c)| / R) := by
        intro j
        have hHarg : H ((S.blockStep r v i r').2 j) -
            H ((S.blockStep r v i r'').2 j) =
            l1 j - l2 j := by
          rw [hcomp1 j, hcomp2 j, H_Hinv, H_Hinv]
          ring
        have hbound := Hinv_diff_bound_inexact hY (hv' j) (hv'' j)
        rw [hHarg, hldiff j, abs_neg, abs_div, abs_of_pos hRpos] at hbound
        exact hbound
      have hsum_abs : (∑ j, |∑ c, S.M c j * (r' c - r'' c)|) ≤ s * Δ := by
        calc
          (∑ j, |∑ c, S.M c j * (r' c - r'' c)|)
              ≤ ∑ j, ∑ c with S.blk c = i, |S.M c j| * |r' c - r'' c| := by
                apply Finset.sum_le_sum
                intro j _
                rw [hlsupport j]
                calc
                  |∑ c with S.blk c = i, S.M c j * (r' c - r'' c)|
                      ≤ ∑ c with S.blk c = i, |S.M c j * (r' c - r'' c)| :=
                        Finset.abs_sum_le_sum_abs _ _
                  _ = ∑ c with S.blk c = i, |S.M c j| * |r' c - r'' c| := by
                        apply Finset.sum_congr rfl
                        intro c _
                        exact abs_mul _ _
          _ = ∑ c with S.blk c = i, (∑ j, |S.M c j|) * |r' c - r'' c| := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro c _
                rw [Finset.sum_mul]
          _ ≤ ∑ c with S.blk c = i, s * |r' c - r'' c| := by
                apply Finset.sum_le_sum
                intro c _
                exact mul_le_mul_of_nonneg_right (hs c) (abs_nonneg _)
          _ = s * Δ := by
                rw [← Finset.mul_sum]
      calc
        (∑ j, |(S.blockStep r v i r').2 j - (S.blockStep r v i r'').2 j|)
            ≤ ∑ j, (1 + Y) * (|∑ c, S.M c j * (r' c - r'' c)| / R) :=
              Finset.sum_le_sum fun j _ => hcoord j
        _ = (1 + Y) * ((∑ j, |∑ c, S.M c j * (r' c - r'' c)|) / R) := by
              rw [← Finset.mul_sum, Finset.sum_div]
        _ ≤ (1 + Y) * ((s * Δ) / R) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith [abs_nonneg Y])
              exact div_le_div_of_nonneg_right hsum_abs hRpos.le
        _ ≤ (1 + Y) * ((s * Δ) / 200) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith [abs_nonneg Y])
              exact div_le_div_of_nonneg_left (mul_nonneg hs0 hΔ0) (by norm_num) hRge
        _ = (1 + Y) * (s / 200) * Δ := by ring
    -- primal part
    have hD_r : BlockFlow.D rs r' - BlockFlow.D rs r'' ≤ 4 * Y * Δ := by
      rw [D_eq_sum_D1_inexact, D_eq_sum_D1_inexact, ← Finset.sum_sub_distrib]
      have hfilter : (∑ c, (D1 (rs c) (r' c) - D1 (rs c) (r'' c))) =
          ∑ c with S.blk c = i, (D1 (rs c) (r' c) - D1 (rs c) (r'' c)) := by
        rw [show (∑ c with S.blk c = i, (D1 (rs c) (r' c) - D1 (rs c) (r'' c))) =
            ∑ c, if S.blk c = i then (D1 (rs c) (r' c) - D1 (rs c) (r'' c)) else 0 from
              Finset.sum_filter _ _]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : S.blk c = i
        · rw [if_pos hc]
        · rw [if_neg hc, h' c hc, h'' c hc]
          ring
      rw [hfilter]
      calc
        (∑ c with S.blk c = i, (D1 (rs c) (r' c) - D1 (rs c) (r'' c)))
            ≤ ∑ c with S.blk c = i, 4 * Y * |r' c - r'' c| := by
              apply Finset.sum_le_sum
              intro c _
              have hb := D1_perturb_inexact (Y := Y) hY (hrs c) (hb' c) (hb'' c)
              exact le_trans (le_abs_self _) hb
        _ = 4 * Y * Δ := by rw [← Finset.mul_sum]
    have hD_v : BlockFlow.D vs (S.blockStep r v i r').2 -
        BlockFlow.D vs (S.blockStep r v i r'').2 ≤
        4 * Y * (∑ j, |(S.blockStep r v i r').2 j - (S.blockStep r v i r'').2 j|) := by
      rw [D_eq_sum_D1_inexact, D_eq_sum_D1_inexact, ← Finset.sum_sub_distrib]
      calc
        (∑ j, (D1 (vs j) ((S.blockStep r v i r').2 j) -
            D1 (vs j) ((S.blockStep r v i r'').2 j)))
            ≤ ∑ j, 4 * Y * |(S.blockStep r v i r').2 j - (S.blockStep r v i r'').2 j| := by
              apply Finset.sum_le_sum
              intro j _
              have hb := D1_perturb_inexact (Y := Y) hY (hvs j) (hv' j) (hv'' j)
              exact le_trans (le_abs_self _) hb
        _ = 4 * Y * (∑ j, |(S.blockStep r v i r').2 j - (S.blockStep r v i r'').2 j|) := by
              rw [← Finset.mul_sum]
    have hlyap_diff : S.lyap rs vs (S.blockStep r v i r').1 (S.blockStep r v i r').2 -
        S.lyap rs vs (S.blockStep r v i r'').1 (S.blockStep r v i r'').2 =
        (BlockFlow.D vs (S.blockStep r v i r').2 -
          BlockFlow.D vs (S.blockStep r v i r'').2) +
        (BlockFlow.D rs r' - BlockFlow.D rs r'') := by
      unfold SaddleSystem.lyap
      simp only [SaddleSystem.blockStep]
      ring
    have hkey : S.lyap rs vs (S.blockStep r v i r').1 (S.blockStep r v i r').2 -
        S.lyap rs vs (S.blockStep r v i r'').1 (S.blockStep r v i r'').2 ≤
        4 * Y * Δ + 4 * Y * ((1 + Y) * (s / 200) * Δ) := by
      rw [hlyap_diff]
      have h1 := hD_v
      have h2 := hD_r
      have h3 : 4 * Y * (∑ j, |(S.blockStep r v i r').2 j - (S.blockStep r v i r'').2 j|) ≤
          4 * Y * ((1 + Y) * (s / 200) * Δ) :=
        mul_le_mul_of_nonneg_left hprice (by linarith [abs_nonneg Y])
      linarith
    have hlam : 4 * Y * Δ + 4 * Y * ((1 + Y) * (s / 200) * Δ) ≤ lam Y s * Δ := by
      have hs200 : s / 200 ≤ s := by nlinarith [hs0]
      have hY1 : 0 ≤ 1 + Y := by linarith
      have hbase : (1 + Y) * (s / 200) * Δ ≤ (1 + Y) * s * Δ := by
        apply mul_le_mul_of_nonneg_right _ hΔ0
        exact mul_le_mul_of_nonneg_left hs200 hY1
      have hmul := mul_le_mul_of_nonneg_left hbase (by linarith : (0 : ℝ) ≤ 4 * Y)
      have hlam_eq : lam Y s * Δ = 4 * Y * Δ + 4 * Y * ((1 + Y) * s * Δ) := by
        unfold lam; ring
      linarith
    linarith [hkey, hlam]
  · have hempty : ∀ c, S.blk c ≠ i := by
      intro c hc
      exact hne ⟨c, by simp [hc]⟩
    have hr'eq : r' = r'' := by
      funext c
      rw [h' c (hempty c), h'' c (hempty c)]
    have hstep : S.blockStep r v i r' = S.blockStep r v i r'' := by
      simp only [SaddleSystem.blockStep, hr'eq]
    rw [hstep]
    have hΔzero : Δ = 0 := by
      dsimp [Δ]
      apply Finset.sum_eq_zero
      intro c hc
      have hcblk : S.blk c = i := (Finset.mem_filter.mp hc).2
      exact absurd hcblk (hempty c)
    rw [hΔzero]
    have hlam0 : 0 ≤ lam Y s := by
      unfold lam
      have hsprod : 0 ≤ (1 + Y) * s :=
        mul_nonneg (show (0 : ℝ) ≤ 1 + Y by linarith [abs_nonneg Y]) hs0
      have : 0 ≤ 1 + (1 + Y) * s := by linarith
      positivity
    nlinarith

-- Sketch: the sampled step with resp' differs from the one with resp only on block options
-- (`sampledStep`, `optStep`: price options and the idle option are identical). Each block
-- option has mass 1/D (uniform) and is selected for at most one x… more simply: for every x,
-- lyap(step resp' x) ≤ lyap(step resp x) + lam Y s * ε (case on the selected option; use
-- `lyap_step_perturb` for block options, equality otherwise), multiply by the mass (≥ 0), sum
-- (masses sum to 1, `Law.uniform`), then apply `drift`.
/-- **Drift with inexact responses.** -/
theorem drift_inexact {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    (resp resp' : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    (hoff : ∀ i c, S.blk c ≠ i → resp' i c = r c)
    {Y s ε : ℝ} (hY : 0 ≤ Y) (hs0 : 0 ≤ s) (hs : ∀ c, ∑ j, |S.M c j| ≤ s)
    (hrs : ∀ c, |rs c| ≤ Y) (hvs : ∀ j, |vs j| ≤ Y)
    (hb : ∀ i c, |resp i c| ≤ Y) (hb' : ∀ i c, |resp' i c| ≤ Y)
    (hv : ∀ i j, |(S.blockStep r v i (resp i)).2 j| ≤ Y)
    (hv' : ∀ i j, |(S.blockStep r v i (resp' i)).2 j| ≤ Y)
    (hclose : ∀ i, ∑ c with S.blk c = i, |resp' i c - resp i c| ≤ ε) (hε : 0 ≤ ε)
    {B' : ℝ} (hB'pos : 0 < B') (hB' : S.totalRate r v ≤ B') {D : ℕ} [NeZero D] :
    (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
        S.lyap rs vs (S.sampledStep resp' B' D r v x).1 (S.sampledStep resp' B' D r v x).2) ≤
      (1 - S.mu / B') * S.lyap rs vs r v +
        (1 / D) * ∑ k, (S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 +
          S.lyap rs vs r v) + lam Y s * ε := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hlam_nonneg : 0 ≤ lam Y s := by
    unfold lam
    have hfac : 0 ≤ 1 + (1 + Y) * s := by
      have : 0 ≤ (1 + Y) * s := mul_nonneg (by linarith) hs0
      linarith
    positivity
  have hmass : ∀ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) = 1 / (D : ℝ) := by
    intro x
    rw [Law.uniform_mass]
    simp [Fintype.card_fin]
  have hsum_mass : (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ)) = 1 := by
    calc
      (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ)) =
          ∑ _x : Fin D, (1 / (D : ℝ)) := by
            apply Finset.sum_congr rfl
            intro x _
            exact hmass x
      _ = (D : ℝ) * (1 / (D : ℝ)) := by simp
      _ = 1 := by field_simp
  have hpoint : ∀ x : Fin D,
      S.lyap rs vs (S.sampledStep resp' B' D r v x).1
          (S.sampledStep resp' B' D r v x).2 ≤
        S.lyap rs vs (S.sampledStep resp B' D r v x).1
          (S.sampledStep resp B' D r v x).2 + lam Y s * ε := by
    intro x
    cases hsel : Gen.Selection.select D B' (S.optWeight r v) x with
    | none =>
      simp only [SaddleSystem.sampledStep, hsel]
      nlinarith [mul_nonneg hlam_nonneg hε]
    | some k =>
      simp only [SaddleSystem.sampledStep, hsel]
      refine Fin.addCases (motive := fun k =>
          S.lyap rs vs (S.optStep resp' r v k).1 (S.optStep resp' r v k).2 ≤
            S.lyap rs vs (S.optStep resp r v k).1 (S.optStep resp r v k).2 +
              lam Y s * ε) ?_ ?_ k
      · intro j
        simp only [SaddleSystem.optStep, Fin.addCases_left]
        nlinarith [mul_nonneg hlam_nonneg hε]
      · intro i
        simp only [SaddleSystem.optStep, Fin.addCases_right]
        have hstep : S.lyap rs vs (S.blockStep r v i (resp' i)).1
              (S.blockStep r v i (resp' i)).2 ≤
            S.lyap rs vs (S.blockStep r v i (resp i)).1
              (S.blockStep r v i (resp i)).2 +
            lam Y s * ∑ c with S.blk c = i, |resp' i c - resp i c| := by
          apply lyap_step_perturb hr (h' := fun c hc => hoff i c hc)
          · intro c hc
            exact (hresp i).2.1 c hc
          · exact hY
          · exact hs0
          · exact hs
          · exact hrs
          · exact hvs
          · exact hb' i
          · exact hb i
          · exact hv' i
          · exact hv i
        have hclose_le : lam Y s * (∑ c with S.blk c = i, |resp' i c - resp i c|) ≤
            lam Y s * ε := by
          apply mul_le_mul_of_nonneg_left (hclose i) hlam_nonneg
        linarith
  have hbound :
      (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
          S.lyap rs vs (S.sampledStep resp' B' D r v x).1
            (S.sampledStep resp' B' D r v x).2) ≤
        (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
          S.lyap rs vs (S.sampledStep resp B' D r v x).1
            (S.sampledStep resp B' D r v x).2) + lam Y s * ε := by
    have hsplit :
        (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
          (S.lyap rs vs (S.sampledStep resp B' D r v x).1
              (S.sampledStep resp B' D r v x).2 + lam Y s * ε)) =
          (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
            S.lyap rs vs (S.sampledStep resp B' D r v x).1
              (S.sampledStep resp B' D r v x).2) + lam Y s * ε := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      have hmul : (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
          (lam Y s * ε)) = lam Y s * ε := by
        rw [← Finset.sum_mul, hsum_mass, one_mul]
      rw [hmul]
    have hle : (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
          S.lyap rs vs (S.sampledStep resp' B' D r v x).1
            (S.sampledStep resp' B' D r v x).2) ≤
        ∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
          (S.lyap rs vs (S.sampledStep resp B' D r v x).1
              (S.sampledStep resp B' D r v x).2 + lam Y s * ε) := by
      apply Finset.sum_le_sum
      intro x _
      have hmx : 0 ≤ ((Law.uniform (Fin D)).mass x : ℝ) := by
        rw [hmass x]
        positivity
      exact mul_le_mul_of_nonneg_left (hpoint x) hmx
    linarith [hle, hsplit]
  have hdr := S.drift (D := D) hr hsol resp hresp hB'pos hB'
  linarith [hdr, hbound]

-- Sketch: repeat the proof of `trial_tail` (Rbcd/Trial.lean) with `drift_inexact` in place of
-- `drift`: the same invariant (Dom r and the ℓ¹ bound below Bcut), the same stop bound, and
-- `Gen.Contraction.stopped_tail` with ρ + lam Y s * ε in place of ρ. The exact responses `resp`
-- only enter the drift bound; the process runs with `resp'`. Invariant preservation needs
-- `S.Dom` of the inexact step: from `hdom'`.
set_option maxHeartbeats 2000000 in
/-- **Trial tail with inexact responses.** -/
theorem trial_tail_inexact {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    (resp resp' : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    {s k : ℝ} (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s) (hk : ∀ i, (S.blockDim i : ℝ) ≤ k)
    (hk0 : 0 ≤ k) {B' Bcut ζ Y ε : ℝ} {D K : ℕ} [NeZero D]
    (hB' : 200 * (2 * (S.p + Bcut) + ∑ j, |S.g j| + (1 + s * k) * (S.N + Bcut) +
      ∑ c, |S.F 0 c|) ≤ B')
    (hT : 0 < (Bcut - 2 * ((∑ c, |rs c|) + ∑ j, |vs j|) - 2 * (S.N + S.p)) / 16)
    (hζ : 0 < ζ) (hY : 0 ≤ Y) (hε : 0 ≤ ε)
    (hrs : ∀ c, |rs c| ≤ Y) (hvs : ∀ j, |vs j| ≤ Y)
    -- on the region where the trial is still running:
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
    let P := S.blockProcess resp' B' Bcut D
    let S₀ := (∑ c, |rs c|) + ∑ j, |vs j|
    let T := (Bcut - 2 * S₀ - 2 * (S.N + S.p)) / 16
    let ρ := ((S.p + S.q : ℝ) / D) * (2 * (S₀ + 7 * (S.N + S.p + Bcut)) ^ 2) + lam Y s * ε
    let E₀ := S.lyap rs vs r₀ v₀
    ((Law.uniform (Fin D)).probability K
        (fun xs => P.stop (P.run xs (r₀, v₀)) = true ∨
          ζ ≤ S.lyap rs vs (P.run xs (r₀, v₀)).1 (P.run xs (r₀, v₀)).2) : ℝ) ≤
      (E₀ + K * ρ) / T + ((1 - S.mu / B') ^ K * E₀ + K * ρ) / ζ := by
  classical
  let P : Process (Fin D) ((Fin S.N → ℝ) × (Fin S.p → ℝ)) :=
    S.blockProcess resp' B' Bcut D
  let S₀ : ℝ := (∑ c, |rs c|) + ∑ j, |vs j|
  let T : ℝ := (Bcut - 2 * S₀ - 2 * (S.N + S.p)) / 16
  let ρ : ℝ := ((S.p + S.q : ℝ) / D) *
    (2 * (S₀ + 7 * (S.N + S.p + Bcut)) ^ 2) + lam Y s * ε
  let E₀ : ℝ := S.lyap rs vs r₀ v₀
  change ((Law.uniform (Fin D)).probability K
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
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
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
    have hterm : 0 ≤ ((S.p + S.q : ℝ) / (D : ℝ)) *
        (2 * (S₀ + 7 * (S.N + S.p + Bcut)) ^ 2) := by
      apply mul_nonneg
      · apply div_nonneg
        · exact add_nonneg (Nat.cast_nonneg S.p) (Nat.cast_nonneg S.q)
        · exact hDpos.le
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
    have hεterm : 0 ≤ lam Y s * ε := mul_nonneg hlam_nonneg hε
    linarith
  have hκ0 : 0 ≤ S.mu / B' := div_nonneg S.mu_pos.le hBpos.le
  have hstart_stop : P.stop (r₀, v₀) = false := by
    dsimp [P, SaddleSystem.blockProcess]
    have hnot : ¬ Bcut ≤ (∑ c, |r₀ c|) + ∑ j, |v₀ j| := not_le.mpr hstart
    simp [hnot]
  have hsum_norm_nonneg_r : ∀ r : Fin S.N → ℝ, 0 ≤ ∑ c, |r c| :=
    fun r => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum_norm_nonneg_v : ∀ v : Fin S.p → ℝ, 0 ≤ ∑ j, |v j| :=
    fun v => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have stable : ∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ),
      S.Dom st.1 → P.stop st = false → ∀ x : Fin D, S.Dom (P.step st x).1 := by
    intro st hdom hstop x
    obtain ⟨r, v⟩ := st
    have hlt : (∑ c, |r c|) + ∑ j, |v j| < Bcut := by
      dsimp [P, SaddleSystem.blockProcess] at hstop
      have hn : ¬ Bcut ≤ (∑ c, |r c|) + ∑ j, |v j| := of_decide_eq_false hstop
      exact not_le.mp hn
    dsimp [P, SaddleSystem.blockProcess]
    dsimp [SaddleSystem.sampledStep]
    cases hsel : Gen.Selection.select D B' (S.optWeight r v) x with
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
    unfold SaddleSystem.lyap
    exact add_nonneg (BlockFlow.D_nonneg vs st.2) (BlockFlow.D_nonneg rs st.1)
  have hstopT : ∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ),
      S.Dom st.1 → P.stop st = true → T ≤ S.lyap rs vs st.1 st.2 := by
    intro st hdom hstop
    obtain ⟨r, v⟩ := st
    have hge : Bcut ≤ (∑ c, |r c|) + ∑ j, |v j| := by
      dsimp [P, SaddleSystem.blockProcess] at hstop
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
      (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
        S.lyap rs vs (P.step st x).1 (P.step st x).2) ≤
      (1 - S.mu / B') * S.lyap rs vs st.1 st.2 + ρ := by
    intro st hdom hstop
    obtain ⟨r, v⟩ := st
    have hlt : (∑ c, |r c|) + ∑ j, |v j| < Bcut := by
      dsimp [P, SaddleSystem.blockProcess] at hstop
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
      have hly := lyap_le_of_norms_inexact S rs r vs v hM_nonneg hrM hvM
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
      have hly := lyap_le_of_norms_inexact S rs
        (S.optStep (resp r v) r v kk).1 vs
        (S.optStep (resp r v) r v kk).2 hM_nonneg hr_opt hv_opt
      have hQeq : ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 = Q := by
        dsimp [Q, S₀]
      rwa [hQeq] at hly
    have hsumQ : (∑ kk : Fin (S.p + S.q),
        (S.lyap rs vs (S.optStep (resp r v) r v kk).1
          (S.optStep (resp r v) r v kk).2 + S.lyap rs vs r v)) ≤
        (S.p + S.q : ℝ) * (2 * Q) := by
      calc
        (∑ kk : Fin (S.p + S.q),
            (S.lyap rs vs (S.optStep (resp r v) r v kk).1
              (S.optStep (resp r v) r v kk).2 + S.lyap rs vs r v))
            ≤ ∑ kk : Fin (S.p + S.q), (2 * Q) := by
              apply Finset.sum_le_sum
              intro kk _
              have h1 := hEk_le kk
              linarith
        _ = (S.p + S.q : ℝ) * (2 * Q) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcast : ((Fintype.card (Fin (S.p + S.q)) : ℕ) : ℝ) = (S.p + S.q : ℝ) := by
                simp
              simpa [hcast] using (mul_comm ((S.p + S.q : ℝ)) (2 * Q))
    have herror : (1 / (D : ℝ)) *
        (∑ kk : Fin (S.p + S.q),
          (S.lyap rs vs (S.optStep (resp r v) r v kk).1
            (S.optStep (resp r v) r v kk).2 + S.lyap rs vs r v)) ≤
        ((S.p + S.q : ℝ) / D) * (2 * Q) := by
      calc
        (1 / (D : ℝ)) *
            (∑ kk : Fin (S.p + S.q),
              (S.lyap rs vs (S.optStep (resp r v) r v kk).1
                (S.optStep (resp r v) r v kk).2 + S.lyap rs vs r v))
            ≤ (1 / (D : ℝ)) * ((S.p + S.q : ℝ) * (2 * Q)) :=
              mul_le_mul_of_nonneg_left hsumQ (by positivity)
        _ = ((S.p + S.q : ℝ) / D) * (2 * Q) := by
              rw [one_div, div_eq_mul_inv]
              ring
    have hρ_eq : ρ = ((S.p + S.q : ℝ) / D) * (2 * Q) + lam Y s * ε := by
      dsimp [ρ, Q, M]
    change (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
        S.lyap rs vs (S.sampledStep (resp' r v) B' D r v x).1
          (S.sampledStep (resp' r v) B' D r v x).2) ≤
      (1 - S.mu / B') * S.lyap rs vs r v + ρ
    by_cases hN0 : S.N = 0
    · have hfun_eq : resp' r v = resp r v := by
        funext i c
        have hc : c.val < 0 := by simpa [hN0] using c.isLt
        omega
      have hstep_eq : ∀ x : Fin D,
          S.sampledStep (resp' r v) B' D r v x =
            S.sampledStep (resp r v) B' D r v x := by
        intro x
        simp only [SaddleSystem.sampledStep, hfun_eq]
      have hsum_eq :
          (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
            S.lyap rs vs (S.sampledStep (resp' r v) B' D r v x).1
              (S.sampledStep (resp' r v) B' D r v x).2) =
          ∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
            S.lyap rs vs (S.sampledStep (resp r v) B' D r v x).1
              (S.sampledStep (resp r v) B' D r v x).2 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hstep_eq x]
      rw [hsum_eq]
      have hdr := S.drift (D := D) hdom hsol (resp r v) (hresp r v hdom) hBpos hBstate
      have hkey : (1 / (D : ℝ)) *
          (∑ kk : Fin (S.p + S.q),
            (S.lyap rs vs (S.optStep (resp r v) r v kk).1
              (S.optStep (resp r v) r v kk).2 + S.lyap rs vs r v)) ≤
          ((S.p + S.q : ℝ) / D) * (2 * Q) + lam Y s * ε := by
        have hεterm : 0 ≤ lam Y s * ε := mul_nonneg hlam_nonneg hε
        linarith
      linarith [hdr, hkey, hρ_eq]
    · have hNpos : 0 < S.N := Nat.pos_of_ne_zero hN0
      let c0 : Fin S.N := ⟨0, hNpos⟩
      have hbi := hb r v hdom hlt
      have hb1 : ∀ i c, |resp r v i c| ≤ Y := fun i c => (hbi i c).1
      have hb2 : ∀ i c, |resp' r v i c| ≤ Y := fun i c => (hbi i c).2.1
      have hv1 : ∀ i j, |(S.blockStep r v i (resp r v i)).2 j| ≤ Y :=
        fun i j => (hbi i c0).2.2 j |>.1
      have hv2 : ∀ i j, |(S.blockStep r v i (resp' r v i)).2 j| ≤ Y :=
        fun i j => (hbi i c0).2.2 j |>.2
      have hdr := drift_inexact (S := S) (r := r) (v := v) (B' := B') (D := D)
        hdom hsol
        (resp r v) (resp' r v) (fun i => hresp r v hdom i)
        (fun i c hc => hoff r v hdom hlt i c hc)
        hY hs0 hs hrs hvs hb1 hb2 hv1 hv2
        (fun i => hclose r v hdom hlt i) hε hBpos hBstate
      linarith [hdr, herror, hρ_eq]
  have htail_with : ∀ (κ' : ℝ), 0 ≤ κ' → κ' ≤ 1 →
      (∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ), S.Dom st.1 → P.stop st = false →
        (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
          S.lyap rs vs (P.step st x).1 (P.step st x).2) ≤
        (1 - κ') * S.lyap rs vs st.1 st.2 + ρ) →
      ((Law.uniform (Fin D)).probability K
        (fun xs => P.stop (P.run xs (r₀, v₀)) = true ∨
          ζ ≤ S.lyap rs vs (P.run xs (r₀, v₀)).1 (P.run xs (r₀, v₀)).2) : ℝ) ≤
        (E₀ + K * ρ) / T + ((1 - κ') ^ K * E₀ + K * ρ) / ζ := by
    intro κ' hκ'0 hκ'1 hdr'
    have htail := Gen.Contraction.stopped_tail P (Law.uniform (Fin D))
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
        rw [D_eq_sum_D1_inexact]
        apply Finset.sum_eq_zero
        intro j _
        have hj := j.isLt
        omega
      have hDr : BlockFlow.D rs r₀ = 0 := by
        rw [D_eq_sum_D1_inexact]
        apply Finset.sum_eq_zero
        intro c _
        have hc := c.isLt
        omega
      rw [hDv, hDr]
      ring
    have hdrift_one : ∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ),
        S.Dom st.1 → P.stop st = false →
        (∑ x : Fin D, ((Law.uniform (Fin D)).mass x : ℝ) *
          S.lyap rs vs (P.step st x).1 (P.step st x).2) ≤
        (1 - (1 : ℝ)) * S.lyap rs vs st.1 st.2 + ρ := by
      intro st hdom hstop
      have h1 := drift st hdom hstop
      have hEpos : 0 ≤ S.lyap rs vs st.1 st.2 := by
        unfold SaddleSystem.lyap
        exact add_nonneg (BlockFlow.D_nonneg vs st.2) (BlockFlow.D_nonneg rs st.1)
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

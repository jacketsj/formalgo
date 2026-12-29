import BlockFlow.Gen.BracketSearch
import BlockFlow.Ipm.Bracket

/-!
# Logarithmic search caps for the linear-cost block equation (task G16)

For `φ = phiS A B R h ρ` (`φ(t) = H t + (A − B/(1+ht))/R − ρ`, P6b) with `|A − B| ≤ R` (the
block rate dominates `‖F_i(0)‖₁ = |A − B|`): caps
* `nUp ≥ ⌈|ρ|⌉₊ + 2`                         (`H(2^j) ≥ j`),
* `nDown` with `|A| + R|ρ| ≤ B·2^nDown`        (the barrier at `1 + h t = 2^{-nDown}`),
* `nBis` with `L (2^nUp + 1/h) / 2^nBis ≤ ω`, `L = 1 + B h 4^nDown / R`,
make `respVal φ (−1/h) nUp nDown nBis` an `ω`-root. All three are logarithmic in the
polynomially bounded quantities: this is the polylogarithmic local solve of paper §5.2.

Frozen (manager-written, PLAN D11).
-/

namespace BlockFlow.Gen.PhiSearch

open BlockFlow BlockFlow.Impl BlockFlow.Ipm.Bracket

private lemma H_lip (a b : ℝ) : |H a - H b| ≤ |a - b| := by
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

-- Sketch: apply `Gen.BracketSearch.respVal_root` with lo = −1/h. (mono) H monotone and
-- t ↦ −B/(1+ht) increasing on 1 + ht > 0. (hup) H(2^nUp) ≥ nUp (H monotone, H(2^j − 1) = j:
-- see Gen/Breg.lean) and A − B/(1+ht) ≥ A − B ≥ −R at t ≥ 0. (hdown) at t = lo(1 − 2^{-nDown}),
-- 1 + ht = 2^{-nDown}, H t ≤ 0 (t ≤ 0), so φ ≤ (A − B 2^nDown)/R + |ρ| ≤ 0. (hlip) H is
-- 1-Lipschitz (`Ipm.Bracket` has `H_lipschitz_diff` privately: re-prove) and
-- |B/(1+hx) − B/(1+hy)| = B h |x − y| / ((1+hx)(1+hy)) ≤ B h 4^nDown |x − y| on the bracket
-- (1 + hx ≥ 2^{-nDown}); divide by R. (hn) 2^nUp − lo = 2^nUp + 1/h.
/-- **Logarithmic caps suffice.** -/
theorem caps_root {A B R h ρ ω : ℝ} (hB : 0 < B) (hR : 0 < R) (hh : 0 < h)
    (hAB : |A - B| ≤ R) (nUp nDown nBis : ℕ) (hup : ⌈|ρ|⌉₊ + 2 ≤ nUp)
    (hdown : |A| + R * |ρ| ≤ B * 2 ^ nDown)
    (hn : (1 + B * h * 4 ^ nDown / R) * (2 ^ nUp + 1 / h) / 2 ^ nBis ≤ ω) :
    let t := respVal (phiS A B R h ρ) (-1 / h) nUp nDown nBis
    (-1) / h * (1 - (1 / 2) ^ nDown) ≤ t ∧ t ≤ 2 ^ nUp ∧ |phiS A B R h ρ t| ≤ ω := by
  intro t
  set φ : ℝ → ℝ := phiS A B R h ρ with hφ
  set lo : ℝ := (-1) / h with hlo_def
  set L : ℝ := 1 + B * h * 4 ^ nDown / R with hL_def
  have hlo_neg : lo < 0 := by
    rw [hlo_def]
    have hpos : (0 : ℝ) < 1 / h := div_pos one_pos hh
    have : (-1 : ℝ) / h = -(1 / h) := by ring
    rw [this]
    linarith
  have hL_nonneg : 0 ≤ L := by
    rw [hL_def]
    positivity
  have hmono : MonotoneOn φ (Set.Ioi lo) := by
    intro x hx y hy hxy
    have hx_lo : -1 / h < x := by simpa [hlo_def] using hx
    have hy_lo : -1 / h < y := by simpa [hlo_def] using hy
    have hx_pos : 0 < 1 + h * x := by
      have hm := mul_lt_mul_of_pos_left hx_lo hh
      have hcalc : h * (-1 / h) = -1 := by field_simp [hh.ne']
      linarith
    have hy_pos : 0 < 1 + h * y := by
      have hm := mul_lt_mul_of_pos_left hy_lo hh
      have hcalc : h * (-1 / h) = -1 := by field_simp [hh.ne']
      linarith
    have hHxy : H x ≤ H y := H_strictMono.monotone hxy
    have hbar : 1 / (1 + h * x) ≥ 1 / (1 + h * y) := by
      rw [ge_iff_le, div_le_div_iff₀ hy_pos hx_pos]
      nlinarith
    have hdiff : φ y - φ x =
        (H y - H x) + (B / R) * (1 / (1 + h * x) - 1 / (1 + h * y)) := by
      rw [hφ]
      dsimp [phiS]
      field_simp [hh.ne', hx_pos.ne', hy_pos.ne']
      ring
    have hnonneg : 0 ≤ φ y - φ x := by
      rw [hdiff]
      have : 0 ≤ B / R * (1 / (1 + h * x) - 1 / (1 + h * y)) :=
        mul_nonneg (div_nonneg hB.le hR.le) (by linarith)
      linarith
    linarith
  have hup_pos : 0 < φ (2 ^ nUp) := by
    have hu_pos : (0 : ℝ) < 2 ^ nUp := pow_pos (by norm_num) nUp
    have hu_ge_one : (1 : ℝ) ≤ 2 ^ nUp := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hHpow : (nUp : ℝ) ≤ H (2 ^ nUp) := by
      have hle : H ((2 : ℝ) ^ nUp - 1) ≤ H ((2 : ℝ) ^ nUp) :=
        H_strictMono.monotone (by linarith)
      rw [H_on_powers nUp] at hle
      exact hle
    have hceil : |ρ| ≤ (⌈|ρ|⌉₊ : ℝ) := Nat.le_ceil |ρ|
    have hupR : (⌈|ρ|⌉₊ : ℝ) + 2 ≤ (nUp : ℝ) := by exact_mod_cast hup
    have hden_pos : 0 < 1 + h * (2 ^ nUp) := by
      nlinarith [mul_pos hh hu_pos]
    have hBdiv : B / (1 + h * (2 ^ nUp)) ≤ B := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [mul_nonneg hB.le (mul_nonneg hh.le hu_pos.le)]
    have hABlow : -R ≤ A - B := by
      have := neg_le_abs (A - B)
      linarith [hAB, this]
    have hratio : -1 ≤ (A - B / (1 + h * (2 ^ nUp))) / R := by
      rw [le_div_iff₀ hR]
      nlinarith
    have hnegρ : -|ρ| ≤ -ρ := by linarith [le_abs_self ρ]
    rw [hφ]
    dsimp [phiS]
    linarith
  have hdown_nonpos : φ (lo * (1 - (1 / 2) ^ nDown)) ≤ 0 := by
    set a : ℝ := lo * (1 - (1 / 2) ^ nDown) with ha_def
    have hqpos : 0 < (1 / 2 : ℝ) ^ nDown := by positivity
    have hqle : (1 / 2 : ℝ) ^ nDown ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hfac_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ nDown := by linarith
    have ha_nonpos : a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlo_neg.le hfac_nonneg
    have hHa : H a ≤ 0 := H_nonpos_of_nonpos ha_nonpos
    have hfac : 1 + h * a = (1 / 2 : ℝ) ^ nDown := by
      rw [ha_def, hlo_def]
      field_simp [hh.ne']
      ring
    have hBdiv : B / (1 + h * a) = B * 2 ^ nDown := by
      rw [hfac]
      have hqne : ((1 / 2 : ℝ) ^ nDown) ≠ 0 := by positivity
      have hmul : (2 : ℝ) ^ nDown * (1 / 2 : ℝ) ^ nDown = 1 := by
        rw [mul_comm, ← mul_pow]
        norm_num
      rw [div_eq_iff hqne]
      calc
        B = B * ((2 : ℝ) ^ nDown * (1 / 2 : ℝ) ^ nDown) := by rw [hmul, mul_one]
        _ = B * (2 : ℝ) ^ nDown * (1 / 2 : ℝ) ^ nDown := by ring
    have hA_le : A ≤ |A| := le_abs_self A
    have hratio : (A - B * 2 ^ nDown) / R ≤ -|ρ| := by
      rw [div_le_iff₀ hR]
      nlinarith
    have hnegρ : -ρ ≤ |ρ| := neg_le_abs ρ
    rw [hφ]
    dsimp [phiS]
    rw [hBdiv]
    linarith
  have ha_gt_lo : lo < lo * (1 - (1 / 2) ^ nDown) := by
    have hqpos : 0 < (1 / 2 : ℝ) ^ nDown := by positivity
    have hdiff : lo * (1 - (1 / 2) ^ nDown) - lo = -lo * (1 / 2) ^ nDown := by ring
    have hpos : 0 < -lo * (1 / 2 : ℝ) ^ nDown :=
      mul_pos (neg_pos.mpr hlo_neg) hqpos
    linarith
  have hlip : ∀ x ∈ Set.Icc (lo * (1 - (1 / 2) ^ nDown)) (2 ^ nUp),
      ∀ y ∈ Set.Icc (lo * (1 - (1 / 2) ^ nDown)) (2 ^ nUp),
      |φ x - φ y| ≤ L * |x - y| := by
    intro x hx y hy
    set a : ℝ := lo * (1 - (1 / 2) ^ nDown) with ha_def
    have hx_lo : lo < x := lt_of_lt_of_le ha_gt_lo hx.1
    have hy_lo : lo < y := lt_of_lt_of_le ha_gt_lo hy.1
    have hx_pos : 0 < 1 + h * x := by
      have hx' : -1 / h < x := by simpa [hlo_def] using hx_lo
      have hm := mul_lt_mul_of_pos_left hx' hh
      have hcalc : h * (-1 / h) = -1 := by field_simp [hh.ne']
      linarith
    have hy_pos : 0 < 1 + h * y := by
      have hy' : -1 / h < y := by simpa [hlo_def] using hy_lo
      have hm := mul_lt_mul_of_pos_left hy' hh
      have hcalc : h * (-1 / h) = -1 := by field_simp [hh.ne']
      linarith
    have hfac_a : 1 + h * a = (1 / 2 : ℝ) ^ nDown := by
      rw [ha_def, hlo_def]
      field_simp [hh.ne']
      ring
    have hqx : (1 / 2 : ℝ) ^ nDown ≤ 1 + h * x := by
      have hax : a ≤ x := hx.1
      have : 1 + h * a ≤ 1 + h * x := by nlinarith
      linarith
    have hqy : (1 / 2 : ℝ) ^ nDown ≤ 1 + h * y := by
      have hay : a ≤ y := hy.1
      have : 1 + h * a ≤ 1 + h * y := by nlinarith
      linarith
    have hq_nonneg : 0 ≤ (1 / 2 : ℝ) ^ nDown := by positivity
    have hmul := mul_le_mul hqx hqy hq_nonneg hx_pos.le
    have hq2 : ((1 / 2 : ℝ) ^ nDown) * ((1 / 2 : ℝ) ^ nDown) =
        1 / (4 : ℝ) ^ nDown := by
      rw [← mul_pow]
      have hbase : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
      rw [hbase, div_pow]
      simp
    rw [hq2] at hmul
    have hprod_pos : 0 < (1 + h * x) * (1 + h * y) := mul_pos hx_pos hy_pos
    have hcoef : B * h / (R * (1 + h * x) * (1 + h * y)) ≤
        B * h * 4 ^ nDown / R := by
      have hden_le : R * (1 / (4 : ℝ) ^ nDown) ≤ R * ((1 + h * x) * (1 + h * y)) :=
        mul_le_mul_of_nonneg_left hmul hR.le
      have hstep : B * h / (R * (1 + h * x) * (1 + h * y)) ≤
          B * h / (R * (1 / (4 : ℝ) ^ nDown)) := by
        apply div_le_div_of_nonneg_left (by positivity : 0 ≤ B * h)
        · positivity
        · nlinarith [hden_le]
      have heq : B * h / (R * (1 / (4 : ℝ) ^ nDown)) = B * h * 4 ^ nDown / R := by
        have h4 : ((4 : ℝ) ^ nDown) ≠ 0 := by positivity
        field_simp [hR.ne', h4]
      linarith
    have hHxy : |H x - H y| ≤ |x - y| := H_lip x y
    have hident : φ x - φ y =
        (H x - H y) + (B * h / (R * (1 + h * x) * (1 + h * y))) * (x - y) := by
      rw [hφ]
      dsimp [phiS]
      field_simp [hh.ne', hx_pos.ne', hy_pos.ne']
      ring
    have hc_nonneg : 0 ≤ B * h / (R * (1 + h * x) * (1 + h * y)) := by positivity
    calc
      |φ x - φ y|
          = |(H x - H y) +
              (B * h / (R * (1 + h * x) * (1 + h * y))) * (x - y)| := by rw [hident]
      _ ≤ |H x - H y| +
            |(B * h / (R * (1 + h * x) * (1 + h * y))) * (x - y)| := abs_add_le _ _
      _ = |H x - H y| +
            (B * h / (R * (1 + h * x) * (1 + h * y))) * |x - y| := by
          rw [abs_mul, abs_of_nonneg hc_nonneg]
      _ ≤ |x - y| + (B * h * 4 ^ nDown / R) * |x - y| := by
          gcongr
      _ = (1 + B * h * 4 ^ nDown / R) * |x - y| := by ring
      _ = L * |x - y| := by rw [hL_def]
  have hn' : L * (2 ^ nUp - lo) / 2 ^ nBis ≤ ω := by
    rw [hL_def, hlo_def]
    have hsub : (2 : ℝ) ^ nUp - (-1) / h = 2 ^ nUp + 1 / h := by ring
    rw [hsub]
    exact hn
  have hroot := BlockFlow.Gen.BracketSearch.respVal_root (φ := φ) (lo := lo) (L := L) (ω := ω) hlo_neg hL_nonneg
    nUp nDown nBis hmono hup_pos hdown_nonpos hlip hn'
  simpa [t, φ, lo] using hroot

end BlockFlow.Gen.PhiSearch

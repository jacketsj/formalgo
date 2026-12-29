import BlockFlow.Impl.BlockResponse

/-!
# Bracket search suffices (task G15)

For an increasing function `φ` on `(lo, ∞)` (`lo < 0`): if the doubling search can reach a
positive value within `nUp` doublings (`φ (2^nUp) > 0`), and the halving search a nonpositive
value within `nDown` halvings (`φ (lo (1 − 2^{-nDown})) ≤ 0`), and `φ` is `L`-Lipschitz on the
largest possible bracket, then `respVal` is an `ω`-root inside `(lo, 2^nUp]` once
`L (2^nUp − lo) / 2^nBis ≤ ω`. The step counts are logarithmic in the bracket size: this is
what keeps the local solve polylogarithmic (paper §5.2).

Frozen (manager-written, PLAN D11).
-/

namespace BlockFlow.Gen.BracketSearch

open BlockFlow BlockFlow.Impl

private lemma searchUp_spec (φ : ℝ → ℝ) (j k : ℕ) (h : 0 < φ (2 ^ (j + k))) :
    0 < φ (searchUp φ (2 ^ j) k) ∧ searchUp φ (2 ^ j) k ≤ 2 ^ (j + k) := by
  induction k generalizing j with
  | zero =>
    simp only [searchUp, Nat.add_zero]
    exact ⟨h, le_rfl⟩
  | succ k ih =>
    simp only [searchUp]
    split_ifs with hle
    · have hpow : (2 : ℝ) * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
      have h' : 0 < φ (2 ^ (j + 1 + k)) := by
        have he : j + 1 + k = j + (k + 1) := by omega
        rwa [he]
      obtain ⟨hpos, hbound⟩ := ih (j + 1) h'
      rw [hpow]
      refine ⟨hpos, ?_⟩
      have he : j + 1 + k = j + (k + 1) := by omega
      rwa [he] at hbound
    · have hpos : 0 < φ (2 ^ j) := lt_of_not_ge hle
      refine ⟨hpos, ?_⟩
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right j (k + 1))

private lemma sd_mid (lo : ℝ) (j : ℕ) :
    (lo * (1 - (1 / 2) ^ j) + lo) / 2 = lo * (1 - (1 / 2) ^ (j + 1)) := by
  rw [pow_succ]
  ring

private lemma sd_anti {lo : ℝ} (hlo : lo < 0) {a b : ℕ} (hab : a ≤ b) :
    lo * (1 - (1 / 2) ^ b) ≤ lo * (1 - (1 / 2) ^ a) := by
  have hpow : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ a :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have hfac : (1 : ℝ) - (1 / 2) ^ a ≤ 1 - (1 / 2) ^ b := by linarith
  exact mul_le_mul_of_nonpos_left hfac (le_of_lt hlo)

private lemma searchDown_spec (φ : ℝ → ℝ) (lo : ℝ) (hlo : lo < 0) (j k : ℕ)
    (h : φ (lo * (1 - (1 / 2) ^ (j + k))) ≤ 0) :
    φ (searchDown φ lo (lo * (1 - (1 / 2) ^ j)) k) ≤ 0 ∧
      lo * (1 - (1 / 2) ^ (j + k)) ≤
        searchDown φ lo (lo * (1 - (1 / 2) ^ j)) k ∧
      searchDown φ lo (lo * (1 - (1 / 2) ^ j)) k ≤
        lo * (1 - (1 / 2) ^ j) := by
  induction k generalizing j with
  | zero =>
    simp only [searchDown, Nat.add_zero]
    exact ⟨h, le_rfl, le_rfl⟩
  | succ k ih =>
    simp only [searchDown]
    split_ifs with hle
    · refine ⟨hle, ?_, le_rfl⟩
      exact sd_anti hlo (Nat.le_add_right j (k + 1))
    · have hmid := sd_mid lo j
      rw [hmid]
      have h' : φ (lo * (1 - (1 / 2) ^ (j + 1 + k))) ≤ 0 := by
        have he : j + 1 + k = j + (k + 1) := by omega
        rwa [he]
      obtain ⟨hpos, hlow, hhigh⟩ := ih (j + 1) h'
      refine ⟨hpos, ?_, ?_⟩
      · have he : j + 1 + k = j + (k + 1) := by omega
        rwa [he] at hlow
      · exact le_trans hhigh (sd_anti hlo (Nat.le_succ j))

private lemma searchUp_pos (φ : ℝ → ℝ) (j k : ℕ) : 0 < searchUp φ (2 ^ j) k := by
  induction k generalizing j with
  | zero => simp [searchUp]
  | succ k ih =>
    simp only [searchUp]
    split_ifs with hle
    · have hpow : (2 : ℝ) * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
      rw [hpow]
      exact ih (j + 1)
    · positivity

-- Sketch: (searchUp) by induction: the result is `2^j` for the first j ≤ nUp with φ(2^j) > 0, or
-- `2^nUp`; in either case φ > 0 there (monotone: φ(2^j) ≤ 0 for all j < nUp forces reaching
-- 2^nUp, where φ > 0 by hypothesis). Same for searchDown with points lo(1 − 2^{-j}) (all in
-- (lo, 0]). Then `Rbcd.SaddleSystem.bisect_root` / `Gen.Bisection` facts: the bisection
-- result a* lies in [a, b] and |φ a*| ≤ L (b − a)/2^nBis ≤ L (2^nUp − lo)/2^nBis ≤ ω.
/-- **The searched bracket is valid and the response is an `ω`-root.** -/
theorem respVal_root (φ : ℝ → ℝ) {lo L ω : ℝ} (hlo : lo < 0) (hL : 0 ≤ L)
    (nUp nDown nBis : ℕ)
    (hmono : MonotoneOn φ (Set.Ioi lo))
    (hup : 0 < φ (2 ^ nUp)) (hdown : φ (lo * (1 - (1 / 2) ^ nDown)) ≤ 0)
    (hlip : ∀ x ∈ Set.Icc (lo * (1 - (1 / 2) ^ nDown)) (2 ^ nUp),
      ∀ y ∈ Set.Icc (lo * (1 - (1 / 2) ^ nDown)) (2 ^ nUp), |φ x - φ y| ≤ L * |x - y|)
    (hn : L * (2 ^ nUp - lo) / 2 ^ nBis ≤ ω) :
    let t := respVal φ lo nUp nDown nBis
    lo * (1 - (1 / 2) ^ nDown) ≤ t ∧ t ≤ 2 ^ nUp ∧ |φ t| ≤ ω := by
  intro t
  set a : ℝ := lo * (1 - (1 / 2) ^ nDown) with ha_def
  set b : ℝ := searchUp φ 1 nUp with hb_def
  have hup_search : 0 < φ b ∧ b ≤ 2 ^ nUp := by
    have h := searchUp_spec φ 0 nUp (by simpa using hup)
    simpa [hb_def] using h
  obtain ⟨hφb, hble⟩ := hup_search
  have hbpos : 0 < b := by
    simpa [hb_def] using searchUp_pos φ 0 nUp
  set a' : ℝ := searchDown φ lo 0 nDown with ha'_def
  have hdown_search : φ a' ≤ 0 ∧ a ≤ a' ∧ a' ≤ 0 := by
    have h := searchDown_spec φ lo hlo 0 nDown (by simpa [ha_def] using hdown)
    simpa [ha'_def, ha_def] using h
  obtain ⟨hφa', hale, ha'nonpos⟩ := hdown_search
  have ha_gt_lo : lo < a := by
    have hp : 0 < (1 / 2 : ℝ) ^ nDown := by positivity
    have hle1 : (1 / 2 : ℝ) ^ nDown ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hfac : 1 - (1 / 2 : ℝ) ^ nDown < 1 := by linarith
    have hdiff : a - lo = -lo * (1 / 2 : ℝ) ^ nDown := by
      rw [ha_def]
      ring
    have hprod : 0 < -lo * (1 / 2 : ℝ) ^ nDown := mul_pos (neg_pos.mpr hlo) hp
    linarith
  have ha'b : a' ≤ b := le_trans ha'nonpos (le_of_lt hbpos)
  have hb_gt_lo : lo < b := lt_trans hlo hbpos
  -- unfold the response value as bisection on [a', b]
  have ht_bisect : t = Gen.Bisection.bisect a' b (fun x => φ x ≤ 0) nBis := by
    simp [t, respVal, ha'_def, hb_def]
  set P : ℝ → Prop := fun x => φ x ≤ 0 with hP_def
  letI : DecidablePred P := Classical.decPred P
  have hlow := Gen.Bisection.bisectInterval_lower a' b P nBis (by simpa [P] using hφa')
  have hupp := Gen.Bisection.bisectInterval_upper a' b P nBis (by
    show ¬ (φ b ≤ 0)
    exact not_le_of_gt hφb)
  have hmem := Gen.Bisection.bisectInterval_mem a' b P nBis ha'b
  have hwidth := Gen.Bisection.bisectInterval_width a' b P nBis
  set I := Gen.Bisection.bisectInterval a' b P nBis with hI_def
  have ht_eq : t = I.1 := by
    rw [ht_bisect]
    rfl
  have htP : φ t ≤ 0 := by
    have : P I.1 := hlow
    simpa [ht_eq, P] using this
  have huPP : ¬ φ I.2 ≤ 0 := by
    have : ¬ P I.2 := hupp
    simpa [P] using this
  have hφu : 0 < φ I.2 := lt_of_not_ge huPP
  have hI1 : a' ≤ I.1 := hmem.1
  have hInonneg : 0 ≤ I.2 - I.1 := by
    rw [hwidth]
    have hb1 : 0 ≤ b - a' := by linarith
    exact div_nonneg hb1 (by positivity)
  have hI12 : I.1 ≤ I.2 := by linarith
  have ht_ge_a : a ≤ t := by
    rw [ht_eq]
    exact le_trans hale hI1
  have ht_le_b : t ≤ b := by
    rw [ht_eq]
    exact le_trans hI12 hmem.2
  have ht_le_up : t ≤ 2 ^ nUp := le_trans ht_le_b hble
  have hu_ge_a : a ≤ I.2 := le_trans ht_ge_a (by rw [ht_eq]; exact hI12)
  have hu_le_up : I.2 ≤ 2 ^ nUp := le_trans hmem.2 hble
  have ht_gt_lo : lo < t := lt_of_lt_of_le ha_gt_lo ht_ge_a
  have hu_gt_lo : lo < I.2 := lt_of_lt_of_le ha_gt_lo hu_ge_a
  have hmono_tu : φ t ≤ φ I.2 := by
    have htu : t ≤ I.2 := by rw [ht_eq]; exact hI12
    have := hmono (by simpa using ht_gt_lo) (by simpa using hu_gt_lo) htu
    simpa [ht_eq] using this
  -- Lipschitz bound at the final interval
  have hlip_tu : |φ t - φ I.2| ≤ L * |t - I.2| := by
    apply hlip
    · exact ⟨ht_ge_a, ht_le_up⟩
    · exact ⟨hu_ge_a, hu_le_up⟩
  have hdiff_nonpos : φ t - φ I.2 ≤ 0 := by linarith
  have htu_nonpos : t - I.2 ≤ 0 := by linarith
  have habs1 : |φ t - φ I.2| = φ I.2 - φ t := by
    rw [abs_of_nonpos hdiff_nonpos]
    ring
  have habs2 : |t - I.2| = I.2 - t := by
    rw [abs_of_nonpos htu_nonpos]
    ring
  have hdiff_le : φ I.2 - φ t ≤ L * (I.2 - t) := by
    rw [habs1, habs2] at hlip_tu
    exact hlip_tu
  have ha_ge_lo : lo ≤ a := le_of_lt ha_gt_lo
  have hbracket_le : b - a' ≤ 2 ^ nUp - lo := by
    have ha'ge_lo : lo ≤ a' := le_trans ha_ge_lo hale
    linarith
  have hwidth_le : I.2 - t ≤ (2 ^ nUp - lo) / 2 ^ nBis := by
    rw [ht_eq, hwidth]
    exact div_le_div_of_nonneg_right hbracket_le (by positivity)
  have hLwidth : L * (I.2 - t) ≤ L * ((2 ^ nUp - lo) / 2 ^ nBis) :=
    mul_le_mul_of_nonneg_left hwidth_le hL
  have hLwidth' : L * ((2 ^ nUp - lo) / 2 ^ nBis) =
      L * (2 ^ nUp - lo) / 2 ^ nBis := by ring
  have hrange_nonneg : 0 ≤ 2 ^ nUp - lo := by
    have := pow_pos (by norm_num : (0 : ℝ) < 2) nUp
    linarith
  have hω_nonneg : 0 ≤ ω := by
    have hleft : 0 ≤ L * (2 ^ nUp - lo) / 2 ^ nBis :=
      div_nonneg (mul_nonneg hL hrange_nonneg) (by positivity)
    linarith
  have hneg_le : -φ t ≤ ω := by
    have h1 : -φ t ≤ φ I.2 - φ t := by linarith
    have h2 : φ I.2 - φ t ≤ L * (2 ^ nUp - lo) / 2 ^ nBis := by
      have := le_trans hdiff_le hLwidth
      linarith
    linarith
  have hφt_le : φ t ≤ ω := le_trans htP hω_nonneg
  have habs_le : |φ t| ≤ ω := by
    rw [abs_of_nonpos htP]
    exact hneg_le
  exact ⟨le_trans (le_refl a) (by simpa [ht_eq] using ht_ge_a), ht_le_up, habs_le⟩

end BlockFlow.Gen.BracketSearch

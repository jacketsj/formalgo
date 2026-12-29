import BlockFlow.Ipm.Progress

/-!
# Reducing a large sum (paper Lemma 3.1), task P4 (mathematics)

Trimming scales the flows of a group `j` by `f'_e = f_e / (1 + λ_j a_e f_e)`, leaving slacks
and loads unchanged. With `λ_j ∈ [0, k_j/z_j]`, and `2 z_j ≤ (P f')_j` whenever `λ_j > 0`:
* `J(X') ≤ J(X) + 4 · barrierPart(X)` (only flow barrier terms change);
* the weighted residual grows by at most `Σ_e (1 − f'_e/f_e)` (prices fixed);
* `G(X') ≤ G(X)`;
* the per-group scalar existence of `λ` (intermediate value theorem).
The algorithmic choice of `λ` by bisection is task P4b (with P8).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Trim

open BlockFlow Finset

variable {I : BlockInstance}

/-- The trimmed point: flows scaled per group by `λ`, slacks and loads unchanged. -/
noncomputable def trimmed (I : BlockInstance) (X : I.Coord → ℝ) (lam : Fin I.J → ℝ) :
    I.Coord → ℝ
  | .inl e => X (.inl e) / (1 + lam (I.group e) * I.coeff e * X (.inl e))
  | .inr (.inl e) => X (.inr (.inl e))
  | .inr (.inr j) => X (.inr (.inr j))

/-- Admissible trimming parameters for `X`: `0 ≤ λ_j ≤ k_j / z_j`, and if `λ_j > 0` the new
group sum is at least `2 z_j`. -/
def Admissible (I : BlockInstance) (X : I.Coord → ℝ) (lam : Fin I.J → ℝ) : Prop :=
  ∀ j, 0 ≤ lam j ∧ lam j * I.loadOf X j ≤ I.groupSize j ∧
    (0 < lam j → 2 * I.loadOf X j ≤ I.P (I.flowOf (trimmed I X lam)) j)

section TrimmedFacts

variable {I : BlockInstance}

lemma trimmed_inl_eq (X : I.Coord → ℝ) (lam : Fin I.J → ℝ) (e : Fin I.m) :
    trimmed I X lam (.inl e) =
      X (.inl e) / (1 + lam (I.group e) * I.coeff e * X (.inl e)) := rfl

lemma trimmed_slack_eq (X : I.Coord → ℝ) (lam : Fin I.J → ℝ) (e : Fin I.m) :
    trimmed I X lam (.inr (.inl e)) = X (.inr (.inl e)) := rfl

lemma trimmed_load_eq (X : I.Coord → ℝ) (lam : Fin I.J → ℝ) (j : Fin I.J) :
    trimmed I X lam (.inr (.inr j)) = X (.inr (.inr j)) := rfl

lemma trimmed_denom_pos {X : I.Coord → ℝ} (hX : I.Pos X) {lam : Fin I.J → ℝ}
    (hlam : Admissible I X lam) (e : Fin I.m) :
    0 < 1 + lam (I.group e) * I.coeff e * X (.inl e) := by
  have hf : 0 < X (.inl e) := hX _
  have hlam0 : 0 ≤ lam (I.group e) := (hlam (I.group e)).1
  have ha : 0 < I.coeff e := I.coeff_pos e
  have hprod : 0 ≤ lam (I.group e) * I.coeff e * X (.inl e) :=
    mul_nonneg (mul_nonneg hlam0 (le_of_lt ha)) (le_of_lt hf)
  linarith

lemma trimmed_flow_pos {X : I.Coord → ℝ} (hX : I.Pos X) {lam : Fin I.J → ℝ}
    (hlam : Admissible I X lam) (e : Fin I.m) :
    0 < trimmed I X lam (.inl e) := by
  rw [trimmed_inl_eq]
  exact div_pos (hX _) (trimmed_denom_pos hX hlam e)

lemma trimmed_flow_le {X : I.Coord → ℝ} (hX : I.Pos X) {lam : Fin I.J → ℝ}
    (hlam : Admissible I X lam) (e : Fin I.m) :
    trimmed I X lam (.inl e) ≤ X (.inl e) := by
  rw [trimmed_inl_eq]
  have hf : 0 < X (.inl e) := hX _
  have hd : 0 < 1 + lam (I.group e) * I.coeff e * X (.inl e) :=
    trimmed_denom_pos hX hlam e
  rw [div_le_iff₀ hd]
  have hlam0 : 0 ≤ lam (I.group e) := (hlam (I.group e)).1
  have ha : 0 ≤ I.coeff e := le_of_lt (I.coeff_pos e)
  have hprod : 0 ≤ X (.inl e) * (lam (I.group e) * I.coeff e * X (.inl e)) :=
    mul_nonneg (le_of_lt hf) (mul_nonneg (mul_nonneg hlam0 ha) (le_of_lt hf))
  nlinarith

lemma inv_trimmed_sub_inv {X : I.Coord → ℝ} (hX : I.Pos X) {lam : Fin I.J → ℝ}
    (hlam : Admissible I X lam) (e : Fin I.m) :
    1 / trimmed I X lam (.inl e) - 1 / X (.inl e)
      = lam (I.group e) * I.coeff e := by
  rw [trimmed_inl_eq]
  have hf : X (.inl e) ≠ 0 := ne_of_gt (hX _)
  have hd : 1 + lam (I.group e) * I.coeff e * X (.inl e) ≠ 0 :=
    ne_of_gt (trimmed_denom_pos hX hlam e)
  field_simp [hf, hd]
  ring

lemma sub_trimmed_eq {X : I.Coord → ℝ} (hX : I.Pos X) {lam : Fin I.J → ℝ}
    (hlam : Admissible I X lam) (e : Fin I.m) :
    X (.inl e) - trimmed I X lam (.inl e)
      = lam (I.group e) * I.coeff e * X (.inl e) * trimmed I X lam (.inl e) := by
  rw [trimmed_inl_eq]
  have hf : X (.inl e) ≠ 0 := ne_of_gt (hX _)
  have hd : 1 + lam (I.group e) * I.coeff e * X (.inl e) ≠ 0 :=
    ne_of_gt (trimmed_denom_pos hX hlam e)
  field_simp [hf, hd]
  have hd' : 1 + X (.inl e) * lam (I.group e) * I.coeff e ≠ 0 := by
    rw [show 1 + X (.inl e) * lam (I.group e) * I.coeff e =
        1 + lam (I.group e) * I.coeff e * X (.inl e) by ring]
    exact hd
  field_simp [hd']
  ring

lemma trimmed_flow_le_self_ratio {X : I.Coord → ℝ} (hX : I.Pos X) {lam : Fin I.J → ℝ}
    (hlam : Admissible I X lam) (e : Fin I.m) :
    0 < trimmed I X lam (.inl e) / X (.inl e) ∧
      trimmed I X lam (.inl e) / X (.inl e) ≤ 1 := by
  constructor
  · exact div_pos (trimmed_flow_pos hX hlam e) (hX _)
  · exact (div_le_one (hX _)).mpr (trimmed_flow_le hX hlam e)

end TrimmedFacts

-- Sketch: q(λ) = Σ_{group e = j} a_e f_e/(1 + λ a_e f_e) is continuous on [0, ∞)
-- (finite sum of continuous functions, denominators ≥ 1), q(0) = (P f)_j > 3z, and at
-- λ₁ = k/z each term is < z/k (a f/(1 + (k/z) a f) < z/k), so q(λ₁) < z (k terms; use
-- groupSize ≥ 1 from group_nonempty). IVT (`intermediate_value_Icc'`) on [0, λ₁] for the value
-- 5z/2 gives λ with q(λ) = 5z/2 ∈ [2z, 3z].
/-- Paper Lemma 3.1: a suitable `λ_j` exists for an offending group. -/
theorem exists_lambda (X : I.Coord → ℝ) (hX : I.Pos X) (j : Fin I.J)
    (hbig : 3 * I.loadOf X j < I.P (I.flowOf X) j) :
    ∃ l : ℝ, 0 ≤ l ∧ l * I.loadOf X j ≤ I.groupSize j ∧
      2 * I.loadOf X j ≤ ∑ e with I.group e = j,
          I.coeff e * (X (.inl e) / (1 + l * I.coeff e * X (.inl e))) ∧
      ∑ e with I.group e = j, I.coeff e * (X (.inl e) / (1 + l * I.coeff e * X (.inl e)))
        ≤ 3 * I.loadOf X j := by
  classical
  set z : ℝ := I.loadOf X j with hzdef
  have hz : 0 < z := by rw [hzdef]; exact hX (.inr (.inr j))
  set k : ℕ := I.groupSize j with hkdef
  have hkpos_nat : 0 < k := by
    rw [hkdef]
    unfold BlockInstance.groupSize
    rcases I.group_nonempty j with ⟨e, he⟩
    exact Finset.card_pos.mpr ⟨e, by simp [he]⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hkpos_nat
  set lam1 : ℝ := (k : ℝ) / z with hlam1def
  have hlam1_nonneg : 0 ≤ lam1 := div_nonneg (le_of_lt hkpos) (le_of_lt hz)
  let q : ℝ → ℝ := fun l =>
    ∑ e with I.group e = j, I.coeff e * (X (.inl e) / (1 + l * I.coeff e * X (.inl e)))
  have hq_cont : ContinuousOn q (Set.Icc 0 lam1) := by
    unfold q
    apply continuousOn_finsetSum
    intro e _
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.add
        ((continuousOn_id.mul continuousOn_const).mul continuousOn_const)
    · intro l hl
      have hf : 0 < X (.inl e) := hX _
      have ha : 0 < I.coeff e := I.coeff_pos e
      have hl0 : 0 ≤ l := hl.1
      have hprod : 0 ≤ l * I.coeff e * X (.inl e) :=
        mul_nonneg (mul_nonneg hl0 (le_of_lt ha)) (le_of_lt hf)
      linarith
  have hq0 : q 0 = I.P (I.flowOf X) j := by
    simp [q, BlockInstance.P, BlockInstance.flowOf]
  have hq1 : q lam1 ≤ z := by
    have hterm : ∀ e, I.group e = j →
        I.coeff e * (X (.inl e) / (1 + lam1 * I.coeff e * X (.inl e))) ≤
          z / (k : ℝ) := by
      intro e _
      have hf : 0 < X (.inl e) := hX _
      have ha : 0 < I.coeff e := I.coeff_pos e
      have hdenpos : 0 < 1 + lam1 * I.coeff e * X (.inl e) := by
        rw [hlam1def]
        have hprod : 0 ≤ ((k : ℝ) / z) * I.coeff e * X (.inl e) :=
          mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hkpos) (le_of_lt hz))
            (le_of_lt ha)) (le_of_lt hf)
        linarith
      rw [← mul_div_assoc, div_le_iff₀ hdenpos]
      rw [hlam1def]
      have hcalc : (z / (k : ℝ)) *
           (1 + ((k : ℝ) / z) * I.coeff e * X (.inl e)) =
          z / (k : ℝ) + I.coeff e * X (.inl e) := by
        field_simp [ne_of_gt hkpos, ne_of_gt hz]
      rw [hcalc]
      have hzk : 0 ≤ z / (k : ℝ) := div_nonneg (le_of_lt hz) (le_of_lt hkpos)
      linarith
    calc q lam1 = ∑ e with I.group e = j,
          I.coeff e * (X (.inl e) / (1 + lam1 * I.coeff e * X (.inl e))) := rfl
      _ ≤ ∑ e with I.group e = j, z / (k : ℝ) :=
          Finset.sum_le_sum fun e he => hterm e (by simpa using he)
      _ = z := by
          rw [Finset.sum_const, nsmul_eq_mul]
          change (I.groupSize j : ℝ) * (z / (k : ℝ)) = z
          rw [← hkdef]
          field_simp [ne_of_gt hkpos, ne_of_gt hz]
  have htarget_mem : (5 * z / 2) ∈ Set.Icc (q lam1) (q 0) := by
    constructor
    · have : z ≤ 5 * z / 2 := by nlinarith
      linarith
    · have hbig' : 3 * z < q 0 := by
        rw [hq0]
        simpa [hzdef] using hbig
      nlinarith
  rcases (intermediate_value_Icc' hlam1_nonneg hq_cont) htarget_mem with ⟨l, hl, hql⟩
  refine ⟨l, hl.1, ?_, ?_, ?_⟩
  · have hl2 : l ≤ lam1 := hl.2
    have hmul : l * z ≤ lam1 * z := mul_le_mul_of_nonneg_right hl2 (le_of_lt hz)
    have hlam1z : lam1 * z = (k : ℝ) := by
      rw [hlam1def]
      field_simp [ne_of_gt hz]
    have hkcast : (k : ℝ) = (I.groupSize j : ℝ) := by rw [hkdef]
    linarith
  · have hql' : q l = 5 * z / 2 := hql
    change 2 * z ≤ q l
    rw [hql']
    nlinarith
  · have hql' : q l = 5 * z / 2 := hql
    change q l ≤ 3 * z
    rw [hql']
    nlinarith

-- Sketch: Case f* ≥ f: 1 − f'/f ≤ 1 − f'/f* = |1 − f'/f*| (f' ≤ f ≤ f*). Case f* < f:
-- 1 − f'/f = (1 − f*/f) + (f*/f)(1 − f'/f*) ≤ |1 − f*/f| + |1 − f'/f*| since 0 < f*/f < 1.
/-- The splitting inequality in the proof of Lemma 3.1. -/
theorem one_sub_ratio_le {f f' fs : ℝ} (hf' : 0 < f') (hle : f' ≤ f) (hfs : 0 < fs) :
    1 - f' / f ≤ |1 - fs / f| + |1 - f' / fs| := by
  have hf : 0 < f := lt_of_lt_of_le hf' hle
  rcases le_total f fs with hfsle | hlefs
  · have h3 : 1 - f' / f ≤ 1 - f' / fs := by
      have hdiv : f' / fs ≤ f' / f :=
        div_le_div_of_nonneg_left (le_of_lt hf') hf hfsle
      linarith
    have h4 : 0 ≤ 1 - f' / fs := by
      have hle1 : f' / fs ≤ 1 := (div_le_one hfs).mpr (le_trans hle hfsle)
      linarith
    have habs : |1 - f' / fs| = 1 - f' / fs := abs_of_nonneg h4
    calc 1 - f' / f ≤ 1 - f' / fs := h3
      _ = |1 - f' / fs| := habs.symm
      _ ≤ |1 - fs / f| + |1 - f' / fs| := by
          linarith [abs_nonneg (1 - fs / f)]
  · have hA : 1 - f' / f = (1 - fs / f) + (fs / f) * (1 - f' / fs) := by
      field_simp [ne_of_gt hf, ne_of_gt hfs]
      ring
    have hnonneg : 0 ≤ 1 - fs / f := by
      have hle1 : fs / f ≤ 1 := (div_le_one hf).mpr hlefs
      linarith
    have hratio_pos : 0 < fs / f := div_pos hfs hf
    have hratio_le_one : fs / f ≤ 1 := (div_le_one hf).mpr hlefs
    have hbound : (fs / f) * (1 - f' / fs) ≤ |1 - f' / fs| := by
      by_cases hx : 0 ≤ 1 - f' / fs
      · rw [abs_of_nonneg hx]
        nlinarith [mul_nonneg hx (sub_nonneg.mpr hratio_le_one)]
      · have hxneg : 1 - f' / fs < 0 := lt_of_not_ge hx
        have hneg : (fs / f) * (1 - f' / fs) < 0 := mul_neg_of_pos_of_neg hratio_pos hxneg
        rw [abs_of_neg hxneg]
        linarith
    have habsA : |1 - fs / f| = 1 - fs / f := abs_of_nonneg hnonneg
    calc 1 - f' / f = (1 - fs / f) + (fs / f) * (1 - f' / fs) := hA
      _ ≤ |1 - fs / f| + |1 - f' / fs| := by rw [habsA]; linarith

lemma barrierPart_decomp (Xs Y : I.Coord → ℝ) :
    Progress.barrierPart I Xs Y =
      (∑ e : Fin I.m, Gen.Barrier.j (Y (.inl e) / Xs (.inl e))) +
      (∑ e : Fin I.m, Gen.Barrier.j (Y (.inr (.inl e)) / Xs (.inr (.inl e)))) +
      (∑ j : Fin I.J, (I.groupSize j : ℝ) *
        Gen.Barrier.j (Y (.inr (.inr j)) / Xs (.inr (.inr j)))) := by
  unfold Progress.barrierPart
  simp only [Fintype.sum_sum_type, BlockInstance.mult]
  ring

lemma ratio_le_four_j {z zs : ℝ} (hz : 0 < z) (hzs : 0 < zs) (h : 2 * z < zs) :
    zs / z ≤ 4 * Gen.Barrier.j (z / zs) := by
  set t : ℝ := z / zs with htdef
  have ht_pos : 0 < t := div_pos hz hzs
  have ht_lt : t < 1 / 2 := by
    rw [htdef, div_lt_iff₀ hzs]
    linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht_inv : t⁻¹ = zs / z := by
    rw [htdef, inv_div]
  have hpoly : 0 ≤ (2 * t - 1) * (2 * t - 3) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hkey : 1 / t ≤ 4 * (t + 1 / t - 2) := by
    rw [div_le_iff₀ ht_pos]
    field_simp [ht_ne]
    nlinarith [hpoly]
  calc zs / z = 1 / t := by rw [htdef, one_div, inv_div]
    _ ≤ 4 * (t + 1 / t - 2) := hkey
    _ = 4 * Gen.Barrier.j t := by rw [Gen.Barrier.j, one_div]
    _ = 4 * Gen.Barrier.j (z / zs) := by rw [htdef]

lemma group_barrier_diff_le (Xs X : I.Coord → ℝ) (hXs : I.Pos Xs) (hslice : I.OnSlice Xs)
    (hX : I.Pos X) {lam : Fin I.J → ℝ} (hlam : Admissible I X lam) (j : Fin I.J) :
    (∑ e with I.group e = j,
        Gen.Barrier.j ((trimmed I X lam) (.inl e) / Xs (.inl e))) -
      (∑ e with I.group e = j, Gen.Barrier.j (X (.inl e) / Xs (.inl e))) ≤
      4 * ((I.groupSize j : ℝ) *
        Gen.Barrier.j (X (.inr (.inr j)) / Xs (.inr (.inr j)))) := by
  classical
  let S : Finset (Fin I.m) := Finset.univ.filter (fun e => I.group e = j)
  change (∑ e ∈ S, Gen.Barrier.j ((trimmed I X lam) (.inl e) / Xs (.inl e))) -
      (∑ e ∈ S, Gen.Barrier.j (X (.inl e) / Xs (.inl e))) ≤
    4 * ((I.groupSize j : ℝ) *
      Gen.Barrier.j (X (.inr (.inr j)) / Xs (.inr (.inr j))))
  have hS_mem : ∀ e ∈ S, I.group e = j := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hzstar : I.loadOf Xs j = ∑ e ∈ S, I.coeff e * Xs (.inl e) := by
    have hrow := hslice (.inr (.inr j))
    simp only [BlockInstance.A, BlockInstance.rhs, BlockInstance.P, BlockInstance.flowOf] at hrow
    have hS' : (∑ e with I.group e = j, I.coeff e * Xs (.inl e)) =
        ∑ e ∈ S, I.coeff e * Xs (.inl e) := rfl
    rw [hS'] at hrow
    linarith
  have hdiff_e : ∀ e ∈ S,
      Gen.Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e)) -
        Gen.Barrier.j (X (.inl e) / Xs (.inl e))
      = lam j * I.coeff e *
          (Xs (.inl e) - X (.inl e) * trimmed I X lam (.inl e) / Xs (.inl e)) := by
    intro e he
    have hgroup : I.group e = j := hS_mem e he
    have hrel : 1 / trimmed I X lam (.inl e) - 1 / X (.inl e) =
        lam j * I.coeff e := by
      simpa [hgroup] using inv_trimmed_sub_inv hX hlam e
    have hsub : X (.inl e) - trimmed I X lam (.inl e)
        = lam j * I.coeff e * X (.inl e) * trimmed I X lam (.inl e) := by
      simpa [hgroup] using sub_trimmed_eq hX hlam e
    have h1 : Xs (.inl e) / trimmed I X lam (.inl e) - Xs (.inl e) / X (.inl e)
        = Xs (.inl e) * (lam j * I.coeff e) := by
      have hrel' : (trimmed I X lam (.inl e))⁻¹ - (X (.inl e))⁻¹ =
          lam j * I.coeff e := by
        simpa [one_div] using hrel
      calc Xs (.inl e) / trimmed I X lam (.inl e) - Xs (.inl e) / X (.inl e)
          = Xs (.inl e) * (trimmed I X lam (.inl e))⁻¹ -
              Xs (.inl e) * (X (.inl e))⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv]
        _ = Xs (.inl e) * ((trimmed I X lam (.inl e))⁻¹ - (X (.inl e))⁻¹) := by ring
        _ = Xs (.inl e) * (lam j * I.coeff e) := by rw [hrel']
    unfold Gen.Barrier.j
    rw [inv_div, inv_div]
    have hleft :
        (trimmed I X lam (.inl e) / Xs (.inl e) +
            Xs (.inl e) / trimmed I X lam (.inl e) - 2) -
          (X (.inl e) / Xs (.inl e) + Xs (.inl e) / X (.inl e) - 2) =
        (trimmed I X lam (.inl e) - X (.inl e)) / Xs (.inl e) +
          (Xs (.inl e) / trimmed I X lam (.inl e) - Xs (.inl e) / X (.inl e)) := by
      ring
    rw [hleft, h1]
    have hsub' : trimmed I X lam (.inl e) - X (.inl e)
        = -(lam j * I.coeff e * X (.inl e) * trimmed I X lam (.inl e)) := by
      linarith
    rw [hsub']
    have hfs : Xs (.inl e) ≠ 0 := ne_of_gt (hXs _)
    field_simp [hfs]
    ring
  have hsum_eq :
      (∑ e ∈ S, Gen.Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e))) -
        (∑ e ∈ S, Gen.Barrier.j (X (.inl e) / Xs (.inl e)))
      = lam j * ((∑ e ∈ S, I.coeff e * Xs (.inl e)) -
          ∑ e ∈ S, I.coeff e * X (.inl e) * trimmed I X lam (.inl e) / Xs (.inl e)) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ e ∈ S, (Gen.Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e)) -
            Gen.Barrier.j (X (.inl e) / Xs (.inl e)))
        = ∑ e ∈ S, lam j * I.coeff e *
            (Xs (.inl e) - X (.inl e) * trimmed I X lam (.inl e) / Xs (.inl e)) := by
          exact Finset.sum_congr rfl (fun e he => hdiff_e e he)
      _ = ∑ e ∈ S, (lam j * (I.coeff e * Xs (.inl e)) -
            lam j * (I.coeff e * X (.inl e) * trimmed I X lam (.inl e) / Xs (.inl e))) := by
          apply Finset.sum_congr rfl
          intro e he
          ring
      _ = lam j * (∑ e ∈ S, I.coeff e * Xs (.inl e)) -
            lam j * (∑ e ∈ S, I.coeff e * X (.inl e) * trimmed I X lam (.inl e) /
              Xs (.inl e)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = lam j * ((∑ e ∈ S, I.coeff e * Xs (.inl e)) -
            ∑ e ∈ S, I.coeff e * X (.inl e) * trimmed I X lam (.inl e) /
              Xs (.inl e)) := by ring
  have hfs_pos : ∀ e ∈ S, 0 < I.coeff e * Xs (.inl e) := by
    intro e _
    exact mul_pos (I.coeff_pos e) (hXs _)
  have htitu := Finset.sq_sum_div_le_sum_sq_div (s := S)
    (f := fun e => I.coeff e * trimmed I X lam (.inl e))
    (g := fun e => I.coeff e * Xs (.inl e)) hfs_pos
  have hq'_sq_div :
      (∑ e ∈ S, I.coeff e * trimmed I X lam (.inl e)) ^ 2 /
          (∑ e ∈ S, I.coeff e * Xs (.inl e)) ≤
        ∑ e ∈ S, I.coeff e * X (.inl e) * trimmed I X lam (.inl e) /
          Xs (.inl e) := by
    calc
      (∑ e ∈ S, I.coeff e * trimmed I X lam (.inl e)) ^ 2 /
          (∑ e ∈ S, I.coeff e * Xs (.inl e))
          ≤ ∑ e ∈ S, (I.coeff e * trimmed I X lam (.inl e)) ^ 2 /
              (I.coeff e * Xs (.inl e)) := htitu
      _ = ∑ e ∈ S, I.coeff e * (trimmed I X lam (.inl e)) ^ 2 /
              Xs (.inl e) := by
          apply Finset.sum_congr rfl
          intro e _
          have hc : I.coeff e ≠ 0 := ne_of_gt (I.coeff_pos e)
          have hfs : Xs (.inl e) ≠ 0 := ne_of_gt (hXs _)
          field_simp [hc, hfs]
      _ ≤ ∑ e ∈ S, I.coeff e * X (.inl e) * trimmed I X lam (.inl e) /
              Xs (.inl e) := by
          apply Finset.sum_le_sum
          intro e _
          have hf : trimmed I X lam (.inl e) ≤ X (.inl e) := trimmed_flow_le hX hlam e
          have hc : 0 ≤ I.coeff e := le_of_lt (I.coeff_pos e)
          have hf'pos : 0 ≤ trimmed I X lam (.inl e) :=
            le_of_lt (trimmed_flow_pos hX hlam e)
          have hleNum : I.coeff e * (trimmed I X lam (.inl e)) ^ 2 ≤
              I.coeff e * X (.inl e) * trimmed I X lam (.inl e) := by
            have hdiff : 0 ≤ I.coeff e * (X (.inl e) - trimmed I X lam (.inl e)) *
                trimmed I X lam (.inl e) :=
              mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hf)) hf'pos
            nlinarith
          exact div_le_div_of_nonneg_right hleNum (le_of_lt (hXs _))
  let R : ℝ := ∑ e ∈ S, I.coeff e * X (.inl e) * trimmed I X lam (.inl e) / Xs (.inl e)
  let q' : ℝ := ∑ e ∈ S, I.coeff e * trimmed I X lam (.inl e)
  have hsum_eq' :
      (∑ e ∈ S, Gen.Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e))) -
        (∑ e ∈ S, Gen.Barrier.j (X (.inl e) / Xs (.inl e)))
      = lam j * (I.loadOf Xs j - R) := by
    rw [hsum_eq, hzstar]
  have hq'_sq : q' ^ 2 / I.loadOf Xs j ≤ R := by
    simpa [q', R, hzstar] using hq'_sq_div
  have hk_nonneg : 0 ≤ (I.groupSize j : ℝ) := by
    have : (0 : ℝ) < I.mult (.inr (.inr j)) := I.mult_pos _
    simpa [BlockInstance.mult] using le_of_lt this
  have hbar_nonneg : 0 ≤ 4 * ((I.groupSize j : ℝ) *
      Gen.Barrier.j (X (.inr (.inr j)) / Xs (.inr (.inr j)))) := by
    apply mul_nonneg (by norm_num)
    exact mul_nonneg hk_nonneg
      (Gen.Barrier.j_nonneg (div_pos (hX _) (hXs _)))
  by_cases hlam0 : lam j = 0
  · have hdiff0 : (∑ e ∈ S, Gen.Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e))) -
        (∑ e ∈ S, Gen.Barrier.j (X (.inl e) / Xs (.inl e))) = 0 := by
      rw [hsum_eq']
      simp [hlam0]
    linarith
  · have hlam_pos : 0 < lam j := lt_of_le_of_ne (hlam j).1 (Ne.symm hlam0)
    have hq'ge : 2 * I.loadOf X j ≤ q' := by
      have h := (hlam j).2.2 hlam_pos
      simpa [q', BlockInstance.P, BlockInstance.flowOf, S] using h
    have hzpos : 0 < I.loadOf X j := by
      change 0 < X (.inr (.inr j))
      exact hX _
    have hq'_pos : 0 < q' := lt_of_lt_of_le (by linarith) hq'ge
    have hdiff_le : (∑ e ∈ S, Gen.Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e))) -
        (∑ e ∈ S, Gen.Barrier.j (X (.inl e) / Xs (.inl e))) ≤
        lam j * (I.loadOf Xs j - q' ^ 2 / I.loadOf Xs j) := by
      rw [hsum_eq']
      apply mul_le_mul_of_nonneg_left _ (hlam j).1
      linarith [hq'_sq]
    by_cases hzs : I.loadOf Xs j ≤ 2 * I.loadOf X j
    · have hq_ge_zs : I.loadOf Xs j ≤ q' := le_trans hzs hq'ge
      have hzs_pos : 0 < I.loadOf Xs j := by
        change 0 < Xs (.inr (.inr j))
        exact hXs _
      have hq_ge_zs' : Xs (.inr (.inr j)) ≤ q' := by
        change I.loadOf Xs j ≤ q'
        exact hq_ge_zs
      have hzs_nonneg : 0 ≤ Xs (.inr (.inr j)) :=
        le_of_lt (hXs (.inr (.inr j)))
      have hratio_ge : I.loadOf Xs j ≤ q' ^ 2 / I.loadOf Xs j := by
        change Xs (.inr (.inr j)) ≤ q' ^ 2 / Xs (.inr (.inr j))
        rw [le_div_iff₀ (hXs (.inr (.inr j)))]
        nlinarith [hq_ge_zs', hq'_pos, hzs_nonneg]
      have hdiff_nonpos :
          (∑ e ∈ S, Gen.Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e))) -
            (∑ e ∈ S, Gen.Barrier.j (X (.inl e) / Xs (.inl e))) ≤ 0 := by
        have hsub_nonpos : I.loadOf Xs j - q' ^ 2 / I.loadOf Xs j ≤ 0 := by linarith
        have hmul_nonpos : lam j * (I.loadOf Xs j - q' ^ 2 / I.loadOf Xs j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hlam j).1 hsub_nonpos
        linarith [hdiff_le]
      linarith [hbar_nonneg]
    · have hzs_gt : 2 * I.loadOf X j < I.loadOf Xs j := lt_of_not_ge hzs
      have hdiff_le2 :
          (∑ e ∈ S, Gen.Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e))) -
            (∑ e ∈ S, Gen.Barrier.j (X (.inl e) / Xs (.inl e))) ≤
            lam j * I.loadOf Xs j := by
        have hnonneg_q : 0 ≤ q' ^ 2 / I.loadOf Xs j :=
          div_nonneg (sq_nonneg q') (le_of_lt (hXs _))
        have h1 : I.loadOf Xs j - q' ^ 2 / I.loadOf Xs j ≤ I.loadOf Xs j := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (hlam j).1
        linarith [hdiff_le]
      have hlamz : lam j * I.loadOf X j ≤ (I.groupSize j : ℝ) := (hlam j).2.1
      have hzpos : 0 < I.loadOf X j := hX _
      have hstep : lam j * I.loadOf Xs j ≤
          (I.groupSize j : ℝ) * (I.loadOf Xs j / I.loadOf X j) := by
        have heq : lam j * I.loadOf Xs j =
            (lam j * I.loadOf X j) * (I.loadOf Xs j / I.loadOf X j) := by
          field_simp [ne_of_gt hzpos]
        rw [heq]
        exact mul_le_mul_of_nonneg_right hlamz
          (div_nonneg (le_of_lt (hXs _)) (le_of_lt hzpos))
      have hratio := ratio_le_four_j hzpos (hXs _) hzs_gt
      have hprod_le : (I.groupSize j : ℝ) * (I.loadOf Xs j / I.loadOf X j) ≤
          (I.groupSize j : ℝ) *
            (4 * Gen.Barrier.j (I.loadOf X j / I.loadOf Xs j)) :=
        mul_le_mul_of_nonneg_left hratio hk_nonneg
      have hgoal : (∑ e ∈ S, Gen.Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e))) -
          (∑ e ∈ S, Gen.Barrier.j (X (.inl e) / Xs (.inl e))) ≤
          4 * ((I.groupSize j : ℝ) *
            Gen.Barrier.j (X (.inr (.inr j)) / Xs (.inr (.inr j)))) := by
        change (∑ e ∈ S, Gen.Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e))) -
            (∑ e ∈ S, Gen.Barrier.j (X (.inl e) / Xs (.inl e))) ≤
            4 * ((I.groupSize j : ℝ) *
              Gen.Barrier.j (I.loadOf X j / I.loadOf Xs j))
        nlinarith [hdiff_le2, hstep, hprod_le]
      exact hgoal

-- Sketch: J_eq for X and X' (both positive; trimmed flows positive since λ ≥ 0): the τ terms
-- coincide (loadOf X' = loadOf X) and slack/load barrier terms coincide, so the difference is
-- Σ_e [j(f'_e/f*_e) − j(f_e/f*_e)]. Group by j. With 1/f' − 1/f = λ a: the group's change is
-- λ_j(z*_j − Σ a f f'/f*) where z*_j = (P f*)_j (Xs on the slice, load row). Cauchy–Schwarz
-- (`inner_mul_le_norm_mul_norm` or `Finset.sum_mul_sq_le_sq_mul_sq`) and f ≥ f' give
-- Σ a f f'/f* ≥ q'²/z*, so the change ≤ λ(z* − q'²/z*). If λ = 0: 0. If z* ≤ 2z: q' ≥ 2z ≥ z*
-- so ≤ 0. Else ≤ λ z* ≤ k z*/z ≤ 4k·j(z*/z) (j(t) ≥ t/4 for t ≥ 2) = 4·k·j(z/z*) (`j_inv`),
-- which is 4 × the load-j barrier term of barrierPart(X). Sum over groups.
/-- Paper Lemma 3.1: trimming raises `J` by at most four times the barrier part. -/
theorem trim_J (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs) (hslice : I.OnSlice Xs) (hX : I.Pos X)
    {lam : Fin I.J → ℝ} (hlam : Admissible I X lam) :
    I.Jmeas gC st Xs (trimmed I X lam) ≤
      I.Jmeas gC st Xs X + 4 * Progress.barrierPart I Xs X := by
  set Y : I.Coord → ℝ := trimmed I X lam with hYdef
  have hYpos : I.Pos Y := by
    intro i
    rw [hYdef]
    rcases i with e | e | j
    · exact trimmed_flow_pos hX hlam e
    · rw [trimmed_slack_eq]
      exact hX _
    · rw [trimmed_load_eq]
      exact hX _
  have hYslack : ∀ e : Fin I.m, Y (.inr (.inl e)) = X (.inr (.inl e)) := by
    intro e
    rw [hYdef]
    rfl
  have hYloadcoord : ∀ j : Fin I.J, Y (.inr (.inr j)) = X (.inr (.inr j)) := by
    intro j
    rw [hYdef]
    rfl
  have hloadY : I.loadOf Y = I.loadOf X := by
    funext k
    exact hYloadcoord k
  have hBle : Progress.barrierPart I Xs Y ≤
      Progress.barrierPart I Xs X + 4 * Progress.barrierPart I Xs X := by
    have hBX := barrierPart_decomp Xs X
    have hBY := barrierPart_decomp Xs Y
    have hslack_eq :
        (∑ e : Fin I.m, Gen.Barrier.j (Y (.inr (.inl e)) / Xs (.inr (.inl e)))) =
        ∑ e : Fin I.m, Gen.Barrier.j (X (.inr (.inl e)) / Xs (.inr (.inl e))) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hYslack e]
    have hload_eq :
        (∑ j : Fin I.J, (I.groupSize j : ℝ) *
          Gen.Barrier.j (Y (.inr (.inr j)) / Xs (.inr (.inr j)))) =
        ∑ j : Fin I.J, (I.groupSize j : ℝ) *
          Gen.Barrier.j (X (.inr (.inr j)) / Xs (.inr (.inr j))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hYloadcoord j]
    let FY : ℝ := ∑ e : Fin I.m, Gen.Barrier.j (Y (.inl e) / Xs (.inl e))
    let FX : ℝ := ∑ e : Fin I.m, Gen.Barrier.j (X (.inl e) / Xs (.inl e))
    let SX : ℝ := ∑ e : Fin I.m,
      Gen.Barrier.j (X (.inr (.inl e)) / Xs (.inr (.inl e)))
    let L : ℝ := ∑ j : Fin I.J, (I.groupSize j : ℝ) *
      Gen.Barrier.j (X (.inr (.inr j)) / Xs (.inr (.inr j)))
    have hflow_diff : FY - FX =
        ∑ j : Fin I.J,
          ((∑ e with I.group e = j,
              Gen.Barrier.j (Y (.inl e) / Xs (.inl e))) -
            (∑ e with I.group e = j,
              Gen.Barrier.j (X (.inl e) / Xs (.inl e)))) := by
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin I.m))) I.group
        (fun e => Gen.Barrier.j (Y (.inl e) / Xs (.inl e)) -
          Gen.Barrier.j (X (.inl e) / Xs (.inl e)))]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_sub_distrib]
    have hgroup_le : (∑ j : Fin I.J,
          ((∑ e with I.group e = j,
              Gen.Barrier.j (Y (.inl e) / Xs (.inl e))) -
            (∑ e with I.group e = j,
              Gen.Barrier.j (X (.inl e) / Xs (.inl e))))) ≤
        ∑ j : Fin I.J, 4 * ((I.groupSize j : ℝ) *
          Gen.Barrier.j (X (.inr (.inr j)) / Xs (.inr (.inr j)))) := by
      apply Finset.sum_le_sum
      intro j _
      have h := group_barrier_diff_le Xs X hXs hslice hX hlam j
      simpa [hYdef] using h
    have hflow_le : FY - FX ≤ 4 * L := by
      calc FY - FX = ∑ j : Fin I.J,
            ((∑ e with I.group e = j,
                Gen.Barrier.j (Y (.inl e) / Xs (.inl e))) -
              (∑ e with I.group e = j,
                Gen.Barrier.j (X (.inl e) / Xs (.inl e)))) := hflow_diff
        _ ≤ ∑ j : Fin I.J, 4 * ((I.groupSize j : ℝ) *
              Gen.Barrier.j (X (.inr (.inr j)) / Xs (.inr (.inr j)))) := hgroup_le
        _ = 4 * L := by
            rw [← Finset.mul_sum]
    have hF_nonneg : 0 ≤ FX := by
      apply Finset.sum_nonneg
      intro e _
      exact Gen.Barrier.j_nonneg (div_pos (hX _) (hXs _))
    have hS_nonneg : 0 ≤ SX := by
      apply Finset.sum_nonneg
      intro e _
      exact Gen.Barrier.j_nonneg (div_pos (hX _) (hXs _))
    have hBXeq : Progress.barrierPart I Xs X = FX + SX + L := by
      rw [hBX]
    have hBYeq : Progress.barrierPart I Xs Y = FY + SX + L := by
      rw [hBY, hslack_eq, hload_eq]
    rw [hBXeq, hBYeq]
    have hL_le : L ≤ FX + SX + L := by linarith
    nlinarith [hflow_le, hL_le]
  have hJY := Progress.J_eq gC st hXs hYpos
  have hJX := Progress.J_eq gC st hXs hX
  rw [hJY, hJX, hloadY]
  linarith [hBle]

-- Sketch: only flow coordinates change. With ρ_e = c_e − (AT y)_e (unchanged: it depends on
-- y and c only — note AT y does not depend on X), (W e)_e = f_e ρ_e − 1 and the new value is
-- f'_e ρ_e − 1 = (f'/f)(f ρ − 1) − (1 − f'/f). Hence |new| ≤ (f'/f)|old| + (1 − f'/f) ≤
-- |old| + (1 − f'/f) since 0 < f'/f ≤ 1. Load coordinates: z and the gradient at z unchanged.
/-- Paper Lemma 3.1: with prices fixed, the weighted residual grows by at most
`Σ_e (1 − f'_e / f_e)`. -/
theorem trim_residual (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    {X : I.Coord → ℝ} (hX : I.Pos X) (y : I.Row → ℝ)
    {lam : Fin I.J → ℝ} (hlam : Admissible I X lam) :
    I.weightedResidual gC st (trimmed I X lam) y ≤
      I.weightedResidual gC st X y +
        ∑ e, (1 - trimmed I X lam (.inl e) / X (.inl e)) := by
  set Y : I.Coord → ℝ := trimmed I X lam with hYdef
  have hflow : ∀ e : Fin I.m,
      |Y (.inl e) * I.residual gC st Y y (.inl e)| ≤
        |X (.inl e) * I.residual gC st X y (.inl e)| +
          (1 - Y (.inl e) / X (.inl e)) := by
    intro e
    have hf : 0 < X (.inl e) := hX _
    have hf' : 0 < Y (.inl e) := by
      rw [hYdef]
      exact trimmed_flow_pos hX hlam e
    have hle : Y (.inl e) ≤ X (.inl e) := by
      rw [hYdef]
      exact trimmed_flow_le hX hlam e
    let rho : ℝ := st.c (.inl e) - I.AT y (.inl e)
    have hresX : I.residual gC st X y (.inl e) = rho - 1 / X (.inl e) := by
      simp [BlockInstance.residual, BlockInstance.gradPsi, rho]
      ring
    have hresY : I.residual gC st Y y (.inl e) = rho - 1 / Y (.inl e) := by
      simp [BlockInstance.residual, BlockInstance.gradPsi, rho]
      ring
    set r : ℝ := Y (.inl e) / X (.inl e) with hrdef
    set old : ℝ := X (.inl e) * rho - 1 with holddef
    have hXprod : X (.inl e) * I.residual gC st X y (.inl e) = old := by
      rw [hresX, holddef]
      field_simp [ne_of_gt hf]
    have hYprod : Y (.inl e) * I.residual gC st Y y (.inl e) = r * old - (1 - r) := by
      rw [hresY, hrdef, holddef]
      field_simp [ne_of_gt hf]
      ring
    have hratio_pos : 0 < r := by
      rw [hrdef]
      exact div_pos hf' hf
    have hratio_le : r ≤ 1 := by
      rw [hrdef]
      exact (div_le_one hf).mpr hle
    rw [hYprod, hXprod]
    have htri : |r * old - (1 - r)| ≤ |r * old| + |1 - r| := by
      calc |r * old - (1 - r)| = |r * old + (-(1 - r))| := by rw [sub_eq_add_neg]
        _ ≤ |r * old| + |-(1 - r)| := abs_add_le _ _
        _ = |r * old| + |1 - r| := by rw [abs_neg]
    have hr_abs : |r * old| = r * |old| := by
      rw [abs_mul, abs_of_pos hratio_pos]
    have h1r : |1 - r| = 1 - r := abs_of_nonneg (by linarith)
    have hrabs_le : r * |old| ≤ |old| := by
      nlinarith [abs_nonneg old]
    linarith
  have hYslack : ∀ e : Fin I.m, Y (.inr (.inl e)) = X (.inr (.inl e)) := by
    intro e
    rw [hYdef]
    rfl
  have hYloadcoord : ∀ j : Fin I.J, Y (.inr (.inr j)) = X (.inr (.inr j)) := by
    intro j
    rw [hYdef]
    rfl
  have hloadY : I.loadOf Y = I.loadOf X := by
    funext k
    exact hYloadcoord k
  have hslack : ∀ e : Fin I.m,
      Y (.inr (.inl e)) * I.residual gC st Y y (.inr (.inl e)) =
        X (.inr (.inl e)) * I.residual gC st X y (.inr (.inl e)) := by
    intro e
    simp only [BlockInstance.residual, BlockInstance.gradPsi, BlockInstance.AT, hYslack e]
  have hload : ∀ j : Fin I.J,
      Y (.inr (.inr j)) * I.residual gC st Y y (.inr (.inr j)) =
        X (.inr (.inr j)) * I.residual gC st X y (.inr (.inr j)) := by
    intro j
    simp only [BlockInstance.residual, BlockInstance.gradPsi, BlockInstance.AT,
      hYloadcoord j, hloadY]
  have hdecomp : ∀ (Z r : I.Coord → ℝ),
      (∑ i, |Z i * r i|) =
        (∑ e : Fin I.m, |Z (.inl e) * r (.inl e)|) +
        (∑ e : Fin I.m, |Z (.inr (.inl e)) * r (.inr (.inl e))|) +
        (∑ j : Fin I.J, |Z (.inr (.inr j)) * r (.inr (.inr j))|) := by
    intro Z r
    simp only [Fintype.sum_sum_type]
    ring
  have hflow_sum : (∑ e : Fin I.m,
        |Y (.inl e) * I.residual gC st Y y (.inl e)|) ≤
      (∑ e : Fin I.m, |X (.inl e) * I.residual gC st X y (.inl e)|) +
        ∑ e, (1 - Y (.inl e) / X (.inl e)) := by
    have h := Finset.sum_le_sum
      (s := (Finset.univ : Finset (Fin I.m))) (fun e _ => hflow e)
    rwa [Finset.sum_add_distrib] at h
  have hslack_sum : (∑ e : Fin I.m,
        |Y (.inr (.inl e)) * I.residual gC st Y y (.inr (.inl e))|) =
      ∑ e : Fin I.m,
        |X (.inr (.inl e)) * I.residual gC st X y (.inr (.inl e))| := by
    apply Finset.sum_congr rfl
    intro e _
    rw [hslack e]
  have hload_sum : (∑ j : Fin I.J,
        |Y (.inr (.inr j)) * I.residual gC st Y y (.inr (.inr j))|) =
      ∑ j : Fin I.J,
        |X (.inr (.inr j)) * I.residual gC st X y (.inr (.inr j))| := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hload j]
  unfold BlockInstance.weightedResidual
  change (∑ i, |Y i * I.residual gC st Y y i|) ≤
    (∑ i, |X i * I.residual gC st X y i|) +
      ∑ e, (1 - Y (.inl e) / X (.inl e))
  rw [hdecomp Y (I.residual gC st Y y), hdecomp X (I.residual gC st X y)]
  linarith [hflow_sum, hslack_sum, hload_sum]

-- Sketch: totalCost term unchanged (loads unchanged); Σ c_i X'_i ≤ Σ c_i X_i since c ≥ 0 and
-- X' ≤ X coordinatewise.
/-- Paper Lemma 3.1: trimming does not increase `G`. -/
theorem trim_G_le (st : I.Stage) (hc : ∀ i, 0 ≤ st.c i) {X : I.Coord → ℝ} (hX : I.Pos X)
    {lam : Fin I.J → ℝ} (hlam : Admissible I X lam) :
    I.Gval st (trimmed I X lam) ≤ I.Gval st X := by
  unfold BlockInstance.Gval
  have hload : I.loadOf (trimmed I X lam) = I.loadOf X := by
    funext j
    simp [BlockInstance.loadOf, trimmed_load_eq]
  rw [hload]
  have hsum : ∑ i, st.c i * trimmed I X lam i ≤ ∑ i, st.c i * X i := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hc i)
    rcases i with e | e | j
    · exact trimmed_flow_le hX hlam e
    · rw [trimmed_slack_eq]
    · rw [trimmed_load_eq]
  linarith

-- Sketch: f'_e > 0 (λ ≥ 0, a > 0, f > 0); loads/slacks unchanged.
theorem trimmed_pos {X : I.Coord → ℝ} (hX : I.Pos X) {lam : Fin I.J → ℝ}
    (hlam : Admissible I X lam) : I.Pos (trimmed I X lam) := by
  intro i
  rcases i with e | e | j
  · exact trimmed_flow_pos hX hlam e
  · rw [trimmed_slack_eq]
    exact hX _
  · rw [trimmed_load_eq]
    exact hX _

end BlockFlow.Ipm.Trim

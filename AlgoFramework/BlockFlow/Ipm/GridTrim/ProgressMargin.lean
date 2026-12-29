import BlockFlow.Ipm.Trim

/-! A sharpened version of the trim progress estimate, reserving room
for numerical rounding without changing the original trim contract.
Retaining the squared trimmed-load term in the group Cauchy estimate
bounds each increase by twice the load-coordinate barrier term. -/

namespace BlockFlow.Ipm.GridTrim

open BlockFlow.Ipm.Trim BlockFlow.Gen Finset

variable {I : BlockInstance}

private theorem ratio_margin {z zs : ℝ} (hz : 0 < z) (hzs : 0 < zs) :
    zs / z - 4 * z / zs ≤ 2 * Barrier.j (z / zs) := by
  rw [Barrier.j, inv_div]
  refine le_of_mul_le_mul_right ?_ (mul_pos hz hzs)
  field_simp
  nlinarith [sq_nonneg (zs - 2 * z)]

/-- Keep the negative squared-load contribution in the group change,
rather than dropping it before applying the barrier bound. -/
private theorem scalar_margin {z zs q k lam : ℝ} (hz : 0 < z) (hzs : 0 < zs)
    (hq : 2 * z ≤ q) (hk : 0 ≤ k) (hl : 0 ≤ lam) (hcap : lam * z ≤ k) :
    lam * (zs - q ^ 2 / zs) ≤ 2 * k * Barrier.j (z / zs) := by
  have hqpos : 0 < q := by linarith
  have hsq : 4 * z ^ 2 ≤ q ^ 2 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hsq hzs.le
  have h₁ : lam * (zs - q ^ 2 / zs) ≤ lam * (zs - 4 * z ^ 2 / zs) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv zs) hl
  have he : lam * (zs - 4 * z ^ 2 / zs) = (lam * z) * (zs / z - 4 * z / zs) := by
    field_simp
  rw [he] at h₁
  apply h₁.trans
  by_cases ht : 0 ≤ zs / z - 4 * z / zs
  · calc
      _ ≤ k * (zs / z - 4 * z / zs) := mul_le_mul_of_nonneg_right hcap ht
      _ ≤ k * (2 * Barrier.j (z / zs)) := mul_le_mul_of_nonneg_left (ratio_margin hz hzs) hk
      _ = _ := by ring
  · have hnon : (lam * z) * (zs / z - 4 * z / zs) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl hz.le) (le_of_not_ge ht)
    exact hnon.trans (mul_nonneg (by positivity) (Barrier.j_nonneg (div_pos hz hzs)))

private theorem scalar_delta {f g fs a lam : ℝ}
    (hinv : 1 / g - 1 / f = lam * a) (hdiff : f - g = lam * a * f * g) :
    Barrier.j (g / fs) - Barrier.j (f / fs) = lam * a * (fs - f * g / fs) := by
  calc
    _ = (g-f) / fs + fs * (1 / g - 1 / f) := by
      unfold Barrier.j
      rw [inv_div, inv_div]
      ring
    _ = _ := by
      rw [hinv, show g-f = -(lam * a * f * g) by linarith]
      ring

/-- Group barrier change is bounded by twice its original load barrier. -/
theorem group_barrier_margin (Xs X : I.Coord → ℝ) (hXs : I.Pos Xs) (hslice : I.OnSlice Xs)
    (hX : I.Pos X) {lam : Fin I.J → ℝ} (hlam : Admissible I X lam) (j : Fin I.J) :
    (∑ e with I.group e = j, Barrier.j (trimmed I X lam (.inl e) / Xs (.inl e))) -
      (∑ e with I.group e = j, Barrier.j (X (.inl e) / Xs (.inl e))) ≤
      2 * ((I.groupSize j : ℝ) * Barrier.j (I.loadOf X j / I.loadOf Xs j)) := by
  classical
  let S := univ.filter (fun e : Fin I.m => I.group e = j)
  let Y := trimmed I X lam
  let z := I.loadOf X j
  let zs := I.loadOf Xs j
  let q := I.P (I.flowOf Y) j
  let C := ∑ e ∈ S, I.coeff e * X (.inl e) * Y (.inl e) / Xs (.inl e)
  have hz : 0 < z := hX (.inr (.inr j))
  have hzs : 0 < zs := hXs (.inr (.inr j))
  have hsum : (∑ e ∈ S, I.coeff e * Xs (.inl e)) = zs := by
    have hrow := hslice (.inr (.inr j))
    simp only [BlockInstance.A, BlockInstance.rhs, BlockInstance.P, BlockInstance.flowOf] at hrow
    change Xs (.inr (.inr j)) - (∑ e ∈ S, I.coeff e * Xs (.inl e)) = 0 at hrow
    change _ = Xs (.inr (.inr j))
    linarith
  have he (e : Fin I.m) (he : e ∈ S) :
      Barrier.j (Y (.inl e) / Xs (.inl e)) - Barrier.j (X (.inl e) / Xs (.inl e)) =
        lam j * I.coeff e * (Xs (.inl e) - X (.inl e) * Y (.inl e) / Xs (.inl e)) := by
    have hg := (mem_filter.mp he).2
    exact scalar_delta (by simpa [Y, hg] using inv_trimmed_sub_inv hX hlam e)
      (by simpa [Y, hg] using sub_trimmed_eq hX hlam e)
  have hdelta : (∑ e ∈ S, Barrier.j (Y (.inl e) / Xs (.inl e))) -
      (∑ e ∈ S, Barrier.j (X (.inl e) / Xs (.inl e))) = lam j * (zs-C) := by
    rw [← sum_sub_distrib]
    calc
      _ = ∑ e ∈ S, lam j * (I.coeff e * Xs (.inl e) -
          I.coeff e * X (.inl e) * Y (.inl e) / Xs (.inl e)) := by
        apply sum_congr rfl
        intro e hmem
        rw [he e hmem]
        ring
      _ = _ := by rw [← mul_sum, sum_sub_distrib, hsum]
  have hqC : q ^ 2 / zs ≤ C := by
    have hT := Finset.sq_sum_div_le_sum_sq_div (s := S)
      (f := fun e => I.coeff e * Y (.inl e)) (g := fun e => I.coeff e * Xs (.inl e))
      (fun e _ => mul_pos (I.coeff_pos e) (hXs (.inl e)))
    change (∑ e ∈ S, I.coeff e * Y (.inl e)) ^ 2 /
      (∑ e ∈ S, I.coeff e * Xs (.inl e)) ≤ _ at hT
    rw [hsum] at hT
    apply hT.trans
    apply sum_le_sum
    intro e _
    have hcoeff := I.coeff_pos e
    have hfs := hXs (.inl e)
    have hy : 0 ≤ Y (.inl e) := (trimmed_flow_pos hX hlam e).le
    have hyx : Y (.inl e) ≤ X (.inl e) := trimmed_flow_le hX hlam e
    have hEq : (I.coeff e * Y (.inl e)) ^ 2 / (I.coeff e * Xs (.inl e)) =
        I.coeff e * (Y (.inl e)) ^ 2 / Xs (.inl e) := by field_simp
    rw [hEq]
    apply div_le_div_of_nonneg_right _ hfs.le
    have hyx' := mul_le_mul_of_nonneg_right hyx hy
    rw [pow_two]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hyx' hcoeff.le
  change _ ≤ 2 * ((I.groupSize j : ℝ) * Barrier.j (z / zs))
  rw [hdelta]
  by_cases hzero : lam j = 0
  · rw [hzero, zero_mul]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (Barrier.j_nonneg (div_pos hz hzs)))
  · have hpos := lt_of_le_of_ne (hlam j).1 (Ne.symm hzero)
    have hq : 2 * z ≤ q := (hlam j).2.2 hpos
    calc
      _ ≤ lam j * (zs - q ^ 2 / zs) := mul_le_mul_of_nonneg_left (sub_le_sub_left hqC zs) (hlam j).1
      _ ≤ 2 * (I.groupSize j : ℝ) * Barrier.j (z / zs) :=
        scalar_margin hz hzs hq (Nat.cast_nonneg _) (hlam j).1 (hlam j).2.1
      _ = _ := by ring

/-- A trim raises the progress measure by at most twice the original
barrier part. The cost-gradient part is unchanged because the lifted
loads are unchanged. -/
theorem trim_J_margin (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs) (hslice : I.OnSlice Xs) (hX : I.Pos X)
    {lam : Fin I.J → ℝ} (hlam : Admissible I X lam) :
    I.Jmeas gC st Xs (trimmed I X lam) ≤ I.Jmeas gC st Xs X + 2 * Progress.barrierPart I Xs X := by
  let Y := trimmed I X lam
  have hY : I.Pos Y := trimmed_pos hX hlam
  let FX := ∑ e : Fin I.m, Barrier.j (X (.inl e) / Xs (.inl e))
  let FY := ∑ e : Fin I.m, Barrier.j (Y (.inl e) / Xs (.inl e))
  let NX := ∑ e : Fin I.m, Barrier.j (X (.inr (.inl e)) / Xs (.inr (.inl e)))
  let LX := ∑ j : Fin I.J, (I.groupSize j : ℝ) * Barrier.j (I.loadOf X j / I.loadOf Xs j)
  have hflow : FY - FX ≤ 2 * LX := by
    have he : FY - FX = ∑ j : Fin I.J,
        ((∑ e with I.group e = j, Barrier.j (Y (.inl e) / Xs (.inl e))) -
          (∑ e with I.group e = j, Barrier.j (X (.inl e) / Xs (.inl e)))) := by
      rw [← sum_sub_distrib]
      rw [← sum_fiberwise (s := (univ : Finset (Fin I.m))) I.group
        (fun e => Barrier.j (Y (.inl e) / Xs (.inl e)) - Barrier.j (X (.inl e) / Xs (.inl e)))]
      apply sum_congr rfl
      intro j _
      rw [sum_sub_distrib]
    rw [he, mul_sum]
    exact sum_le_sum (fun j _ => group_barrier_margin Xs X hXs hslice hX hlam j)
  have hbX : Progress.barrierPart I Xs X = FX + NX + LX := barrierPart_decomp Xs X
  have hbY : Progress.barrierPart I Xs Y = FY + NX + LX := by
    rw [barrierPart_decomp]
    rfl
  have hNX : 0 ≤ NX := sum_nonneg (fun e _ => Barrier.j_nonneg (div_pos (hX _) (hXs _)))
  have hFX : 0 ≤ FX := sum_nonneg (fun e _ => Barrier.j_nonneg (div_pos (hX _) (hXs _)))
  have hloadY : I.loadOf Y = I.loadOf X := funext (fun j => trimmed_load_eq X lam j)
  rw [Progress.J_eq gC st hXs hY, Progress.J_eq gC st hXs hX, hloadY, hbX, hbY]
  linarith

end BlockFlow.Ipm.GridTrim

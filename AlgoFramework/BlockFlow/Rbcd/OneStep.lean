import BlockFlow.Rbcd.System

/-!
# One step of the block method contracts in expectation (paper Lemma 5.2), task R2

Expected next Lyapunov value, sampling price `j` with probability `P_j / W₀` and block `i`
with probability `R_i / W₀`, is `(Σ_j P_j E(price j) + Σ_i R_i E(block i)) / W₀`.
Paper Lemma 5.2 (`E[E⁺] ≤ (1 − µ/W₀) E`) is therefore the deterministic inequality
`one_step` below. The probability layer (R5) uses it with the sampling law.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset MeasureTheory

variable (S : SaddleSystem)

private lemma mBlock_nonneg (i : Fin S.q) (j : Fin S.p) : 0 ≤ S.mBlock i j := by
  unfold mBlock
  exact Finset.sum_nonneg fun c _ => abs_nonneg (S.M c j)

private lemma bCoef_nonneg (r : Fin S.N → ℝ) (i : Fin S.q) : 0 ≤ S.bCoef r i := by
  unfold bCoef
  have h1 : (0 : ℝ) ≤ ((univ.filter fun c => S.blk c = i).card : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ c with S.blk c = i, |r c| := Finset.sum_nonneg fun c _ => abs_nonneg _
  linarith

private lemma aCoef_ge_one (v : Fin S.p → ℝ) (j : Fin S.p) : 1 ≤ S.aCoef v j := by
  unfold aCoef
  linarith [abs_nonneg (v j)]

private lemma aCoef_pos (v : Fin S.p → ℝ) (j : Fin S.p) : 0 < S.aCoef v j := by
  have := S.aCoef_ge_one v j
  linarith

private lemma priceRate_pos (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    0 < S.priceRate r v j := by
  unfold priceRate
  have ha := S.aCoef_pos v j
  have hg : 0 ≤ |S.g j| := abs_nonneg _
  have hs : 0 ≤ ∑ i, S.mBlock i j * S.bCoef r i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (S.mBlock_nonneg i j) (S.bCoef_nonneg r i)
  nlinarith

private lemma blockRate_nonneg (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    0 ≤ S.blockRate r v i := by
  unfold blockRate
  have hb := S.bCoef_nonneg r i
  have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
    Finset.sum_nonneg fun c _ => abs_nonneg _
  have hs : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (S.mBlock_nonneg i j) (S.aCoef_pos v j).le
  nlinarith

private lemma sqrt_sum_sq_le_sum_abs {d : ℕ} (x : Fin d → ℝ) :
    Real.sqrt (∑ i, x i ^ 2) ≤ ∑ i, |x i| := by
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
    _ = (∑ i, |x i|) * (∑ j, |x j|) := by
      rw [Finset.sum_mul]
    _ = (∑ i, |x i|) ^ 2 := by ring

private lemma sum_abs_M_mul_le (r : Fin S.N → ℝ) (j : Fin S.p) :
    ∑ c, |S.M c j| * |r c| ≤ ∑ i, S.mBlock i j * S.bCoef r i := by
  have h1 : ∀ c, |S.M c j| * |r c| ≤ |S.M c j| * S.bCoef r (S.blk c) := by
    intro c
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold bCoef
    have hcard : (0 : ℝ) ≤ ((univ.filter fun d => S.blk d = S.blk c).card : ℝ) :=
      Nat.cast_nonneg _
    have hsum : |r c| ≤ ∑ d with S.blk d = S.blk c, |r d| := by
      apply Finset.single_le_sum (f := fun d => |r d|)
      · intro d _; exact abs_nonneg _
      · simp
    linarith
  calc
    ∑ c, |S.M c j| * |r c| ≤ ∑ c, |S.M c j| * S.bCoef r (S.blk c) :=
      Finset.sum_le_sum fun c _ => h1 c
    _ = ∑ i, ∑ c with S.blk c = i, |S.M c j| * S.bCoef r i := by
      rw [← Finset.sum_fiberwise univ S.blk (fun c => |S.M c j| * S.bCoef r (S.blk c))]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro c hc
      have hblk : S.blk c = i := (Finset.mem_filter.mp hc).2
      rw [hblk]
    _ = ∑ i, (∑ c with S.blk c = i, |S.M c j|) * S.bCoef r i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
    _ = ∑ i, S.mBlock i j * S.bCoef r i := rfl

private lemma priceResidual_abs_le (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    |S.priceResidual r v j| ≤ |S.g j| + ∑ c, |S.M c j| * |r c| + |v j| := by
  unfold priceResidual MT
  have hg : |S.g j + ∑ c, S.M c j * r c + S.mu * H (v j)| ≤
      |S.g j| + |∑ c, S.M c j * r c| + |S.mu * H (v j)| := by
    have h1 := abs_add_le (S.g j + ∑ c, S.M c j * r c) (S.mu * H (v j))
    have h2 := abs_add_le (S.g j) (∑ c, S.M c j * r c)
    linarith
  have hMT : |∑ c, S.M c j * r c| ≤ ∑ c, |S.M c j| * |r c| := by
    calc
      |∑ c, S.M c j * r c| ≤ ∑ c, |S.M c j * r c| :=
        Finset.abs_sum_le_sum_abs (fun c => S.M c j * r c) univ
      _ = ∑ c, |S.M c j| * |r c| := by
        apply Finset.sum_congr rfl
        intro c _
        exact abs_mul _ _
  have hmuH : |S.mu * H (v j)| ≤ |v j| := by
    rw [abs_mul, abs_of_pos S.mu_pos]
    have h1 := abs_H_le_abs (v j)
    have h2 : S.mu * |H (v j)| ≤ 1 * |H (v j)| :=
      mul_le_mul_of_nonneg_right S.mu_le_one (abs_nonneg _)
    linarith
  linarith

/-- Local movement of a prediction (proof of paper Lemma 5.2). -/
theorem predict_close (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    |H (S.predict r v j) - H (v j)| ≤ 1 / 100 ∧ 1 + |S.predict r v j| ≤ 2 * S.aCoef v j := by
  set P := S.priceRate r v j with hPdef
  have hPpos : 0 < P := S.priceRate_pos r v j
  have hres : |S.priceResidual r v j| ≤ P / 200 := by
    have h1 := S.priceResidual_abs_le r v j
    have h2 := S.sum_abs_M_mul_le r j
    have hP : P / 200 = S.aCoef v j + |S.g j| + ∑ i, S.mBlock i j * S.bCoef r i := by
      rw [hPdef]
      unfold priceRate
      field_simp
    have h3 : |S.g j| + ∑ c, |S.M c j| * |r c| + |v j| ≤ P / 200 := by
      have ha' : |v j| ≤ S.aCoef v j := by
        unfold aCoef
        linarith [abs_nonneg (v j)]
      rw [hP]
      linarith
    linarith
  have hdiffH : H (S.predict r v j) - H (v j) = -S.priceResidual r v j / P := by
    unfold predict
    rw [H_Hinv]
    ring
  have hfirst : |H (S.predict r v j) - H (v j)| ≤ 1 / 100 := by
    rw [hdiffH, abs_div, abs_neg, abs_of_pos hPpos]
    rw [div_le_iff₀ hPpos]
    have hPP : P / 200 ≤ P / 100 := by nlinarith [hPpos]
    linarith
  refine ⟨hfirst, ?_⟩
  have hl : |-(S.priceResidual r v j / P)| ≤ (1 / 4 : ℝ) := by
    rw [abs_neg, abs_div, abs_of_pos hPpos]
    have h : |S.priceResidual r v j| / P ≤ 1 / 200 := by
      rw [div_le_iff₀ hPpos]
      linarith [hres]
    linarith
  have hpert := Hinv_perturb (v j) (-(S.priceResidual r v j / P)) hl
  have hpredict : S.predict r v j = Hinv (H (v j) + -(S.priceResidual r v j / P)) := by
    unfold predict
    rw [← hPdef, sub_eq_add_neg]
  have hclose : |S.predict r v j - v j| ≤ S.aCoef v j / 100 := by
    rw [hpredict]
    have hlpe : |-(S.priceResidual r v j / P)| ≤ 1 / 200 := by
      rw [abs_neg, abs_div, abs_of_pos hPpos]
      rw [div_le_iff₀ hPpos]
      linarith [hres]
    have hc : 0 ≤ 2 * S.aCoef v j := by
      have := S.aCoef_pos v j; linarith
    have hmul := mul_le_mul_of_nonneg_left hlpe hc
    calc
      |Hinv (H (v j) + -(S.priceResidual r v j / P)) - v j|
          ≤ 2 * (1 + |v j|) * |-(S.priceResidual r v j / P)| := hpert
      _ = 2 * S.aCoef v j * |-(S.priceResidual r v j / P)| := rfl
      _ ≤ 2 * S.aCoef v j * (1 / 200) := hmul
      _ = S.aCoef v j / 100 := by ring
  have htri : |S.predict r v j| ≤ |v j| + |S.predict r v j - v j| := by
    have h := abs_add_le (v j) (S.predict r v j - v j)
    have heq : v j + (S.predict r v j - v j) = S.predict r v j := by ring
    rw [heq] at h
    exact h
  have ha := S.aCoef_ge_one v j
  have hv0 : 0 ≤ 1 + |v j| := by linarith [abs_nonneg (v j)]
  unfold aCoef at hclose ⊢
  linarith

private lemma F_block_mono {a b : Fin S.N → ℝ} (ha : S.Dom a) (hb : S.Dom b) (i : Fin S.q) :
    0 ≤ ∑ c with S.blk c = i, (S.F a c - S.F b c) * (a c - b c) := by
  let q : Fin S.N → ℝ := fun c => if S.blk c = i then a c else b c
  have hq : S.Dom q := by
    intro c
    dsimp [q]
    split_ifs
    · exact ha c
    · exact hb c
  have hmono := S.F_mono q b hq hb
  have hEq : ∑ c, (S.F q c - S.F b c) * (q c - b c) =
      ∑ c with S.blk c = i, (S.F a c - S.F b c) * (a c - b c) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : S.blk c = i
    · have hq_c : q c = a c := by dsimp [q]; rw [if_pos hc]
      have hFc : S.F q c = S.F a c := by
        apply S.F_local q a c
        intro c' hc'
        have hbij : S.blk c' = i := by rw [hc']; exact hc
        dsimp [q]
        rw [if_pos hbij]
      rw [hq_c, hFc, if_pos hc]
    · have hq_c : q c = b c := by dsimp [q]; rw [if_neg hc]
      rw [hq_c, if_neg hc]
      ring
  rw [← hEq]
  exact hmono

private lemma blockRate_pos_of_mem {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} {i : Fin S.q}
    {c : Fin S.N} (hc : S.blk c = i) : 0 < S.blockRate r v i := by
  unfold blockRate
  have hcard : 1 ≤ (univ.filter fun d => S.blk d = i).card := by
    apply Finset.card_pos.mpr
    exact ⟨c, by simp [hc]⟩
  have hcardR : (1 : ℝ) ≤ ((univ.filter fun d => S.blk d = i).card : ℝ) := by
    exact_mod_cast hcard
  have hsumr : 0 ≤ ∑ d with S.blk d = i, |r d| :=
    Finset.sum_nonneg fun d _ => abs_nonneg _
  have hsumf : 0 ≤ ∑ d with S.blk d = i, |S.F 0 d| :=
    Finset.sum_nonneg fun d _ => abs_nonneg _
  have hsuma : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (S.mBlock_nonneg i j) (S.aCoef_pos v j).le
  have hb : 1 ≤ S.bCoef r i := by
    unfold bCoef
    linarith
  have hbrk : 0 < S.bCoef r i + (∑ d with S.blk d = i, |S.F 0 d|) +
      ∑ j, S.mBlock i j * S.aCoef v j := by linarith
  nlinarith

private lemma block_l_bound {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} {i : Fin S.q}
    {r' : Fin S.N → ℝ} (hr : S.Dom r) (h : S.IsBlockResponse r v i r')
    {c : Fin S.N} (hc : S.blk c = i) :
    |(S.Mv (S.predict r v) c - S.mu * H (r c) - S.F 0 c) / S.blockRate r v i| ≤ 1 / 100 := by
  obtain ⟨-, -, heq⟩ := h
  set R := S.blockRate r v i with hRdef
  have hRpos : 0 < R := S.blockRate_pos_of_mem hc
  set Sfree := ∑ d with S.blk d = i, |S.F 0 d|
  set SumA := ∑ j, S.mBlock i j * S.aCoef v j
  have hsumr : 0 ≤ ∑ d with S.blk d = i, |r d| :=
    Finset.sum_nonneg fun d _ => abs_nonneg _
  have hfree : 0 ≤ Sfree := Finset.sum_nonneg fun d _ => abs_nonneg _
  have hsuma : 0 ≤ SumA :=
    Finset.sum_nonneg fun j _ => mul_nonneg (S.mBlock_nonneg i j) (S.aCoef_pos v j).le
  have hcard0 : (0 : ℝ) ≤ ((univ.filter fun d => S.blk d = i).card : ℝ) := Nat.cast_nonneg _
  have hMc : ∀ j, |S.M c j| ≤ S.mBlock i j := by
    intro j
    unfold mBlock
    rw [← hc]
    exact Finset.single_le_sum (f := fun d => |S.M d j|)
      (fun d _ => abs_nonneg _) (by simp)
  have hMv : |S.Mv (S.predict r v) c| ≤ 2 * SumA := by
    unfold Mv
    calc
      |∑ j, S.M c j * S.predict r v j|
          ≤ ∑ j, |S.M c j * S.predict r v j| :=
        Finset.abs_sum_le_sum_abs (fun j => S.M c j * S.predict r v j) univ
      _ = ∑ j, |S.M c j| * |S.predict r v j| := by
        apply Finset.sum_congr rfl
        intro j _
        exact abs_mul _ _
      _ ≤ ∑ j, S.mBlock i j * (2 * S.aCoef v j) := by
        apply Finset.sum_le_sum
        intro j _
        have hp := (S.predict_close r v j).2
        have hpred : |S.predict r v j| ≤ 2 * S.aCoef v j := by
          linarith [abs_nonneg (S.predict r v j)]
        exact mul_le_mul (hMc j) hpred (abs_nonneg _) (S.mBlock_nonneg i j)
      _ = 2 * SumA := by
        dsimp [SumA]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hHr : |S.mu * H (r c)| ≤ |r c| := by
    rw [abs_mul, abs_of_pos S.mu_pos]
    have h1 := abs_H_le_abs (r c)
    have h2 : S.mu * |H (r c)| ≤ 1 * |H (r c)| :=
      mul_le_mul_of_nonneg_right S.mu_le_one (abs_nonneg _)
    linarith
  have hF0 : |S.F 0 c| ≤ Sfree := by
    dsimp [Sfree]
    apply Finset.single_le_sum (f := fun d => |S.F 0 d|) (fun d _ => abs_nonneg _)
    simp [hc]
  have hrc : |r c| ≤ ∑ d with S.blk d = i, |r d| := by
    apply Finset.single_le_sum (f := fun d => |r d|) (fun d _ => abs_nonneg _)
    simp [hc]
  have hnum : |S.Mv (S.predict r v) c - S.mu * H (r c) - S.F 0 c| ≤
      2 * SumA + ∑ d with S.blk d = i, |r d| + Sfree := by
    have h1 : |S.Mv (S.predict r v) c - S.mu * H (r c) - S.F 0 c| ≤
        |S.Mv (S.predict r v) c - S.mu * H (r c)| + |S.F 0 c| := by
      have h := abs_add_le (S.Mv (S.predict r v) c - S.mu * H (r c)) (-(S.F 0 c))
      simpa [sub_eq_add_neg] using h
    have h2 : |S.Mv (S.predict r v) c - S.mu * H (r c)| ≤
        |S.Mv (S.predict r v) c| + |S.mu * H (r c)| := by
      have h := abs_add_le (S.Mv (S.predict r v) c) (-(S.mu * H (r c)))
      simpa [sub_eq_add_neg] using h
    linarith
  have hR100 : R / 100 = 2 * (S.bCoef r i + Sfree + SumA) := by
    rw [hRdef]
    unfold blockRate
    rw [show S.bCoef r i + Sfree + SumA = S.bCoef r i + Sfree + SumA from rfl]
    field_simp
    ring
  have hbound : |S.Mv (S.predict r v) c - S.mu * H (r c) - S.F 0 c| ≤ R / 100 := by
    rw [hR100]
    unfold bCoef at *
    dsimp [Sfree, SumA] at *
    linarith
  rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
  have : |S.Mv (S.predict r v) c - S.mu * H (r c) - S.F 0 c| ≤ R * (1 / 100) := by
    linarith
  linarith

/-- Local movement of a block response (proof of paper Lemma 5.2). -/
theorem response_small {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r) {i : Fin S.q}
    {r' : Fin S.N → ℝ} (h : S.IsBlockResponse r v i r') :
    (∑ c with S.blk c = i, |r' c|) ≤ 5 * S.bCoef r i ∧
      Real.sqrt (∑ c, (r' c - r c) ^ 2) ≤ 6 * S.bCoef r i := by
  rcases h with ⟨hr', hoff, heq⟩
  set R := S.blockRate r v i with hRdef
  set card : ℝ := ((univ.filter fun c => S.blk c = i).card : ℝ)
  set Sr : ℝ := ∑ c with S.blk c = i, |r c|
  set B1 : ℝ := ∑ c with S.blk c = i, |r' c|
  set lfun : Fin S.N → ℝ := fun c =>
    (S.Mv (S.predict r v) c - S.mu * H (r c) - S.F 0 c) / R
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  have hSr0 : 0 ≤ Sr := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hB10 : 0 ≤ B1 := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hRnonneg : 0 ≤ R := by
    rw [hRdef]
    exact S.blockRate_nonneg r v i
  have hpair : ∑ c with S.blk c = i, (H (r' c) - H (r c)) * r' c ≤ B1 / 100 := by
    have hterm : ∀ c ∈ univ.filter (fun c => S.blk c = i),
        (H (r' c) - H (r c)) * r' c =
          lfun c * r' c - ((S.F r' c - S.F 0 c) / R) * r' c := by
      intro c hc
      have hblk : S.blk c = i := (Finset.mem_filter.mp hc).2
      have hRpos : 0 < R := by rw [hRdef]; exact S.blockRate_pos_of_mem hblk
      have hRne : R ≠ 0 := hRpos.ne'
      have he := heq c hblk
      have hHdiff : H (r' c) - H (r c) =
          (S.Mv (S.predict r v) c - S.mu * H (r c) - S.F r' c) / R := by
        field_simp [hRne] at he ⊢
        linarith
      have hsplit : (S.Mv (S.predict r v) c - S.mu * H (r c) - S.F r' c) / R =
          (S.Mv (S.predict r v) c - S.mu * H (r c) - S.F 0 c) / R -
            (S.F r' c - S.F 0 c) / R := by
        field_simp [hRne]
        ring
      rw [hHdiff, hsplit]
      dsimp [lfun]
      ring
    have hsum_eq : ∑ c with S.blk c = i, (H (r' c) - H (r c)) * r' c =
        ∑ c with S.blk c = i, lfun c * r' c -
          (1 / R) * ∑ c with S.blk c = i, (S.F r' c - S.F 0 c) * r' c := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      have ht := hterm c hc
      have : ((S.F r' c - S.F 0 c) / R) * r' c =
          (1 / R) * ((S.F r' c - S.F 0 c) * r' c) := by ring
      rw [this] at ht
      exact ht
    have hFpair : 0 ≤ ∑ c with S.blk c = i, (S.F r' c - S.F 0 c) * r' c := by
      have h0 : S.Dom (0 : Fin S.N → ℝ) := fun c => by
        simpa using S.lo_neg c
      have hmono := S.F_block_mono hr' h0 i
      simpa using hmono
    have hsub_nonpos : (1 / R) * ∑ c with S.blk c = i, (S.F r' c - S.F 0 c) * r' c ≥ 0 :=
      mul_nonneg (one_div_nonneg.mpr hRnonneg) hFpair
    have hsum_le : ∑ c with S.blk c = i, lfun c * r' c ≤ B1 / 100 := by
      calc
        ∑ c with S.blk c = i, lfun c * r' c
            ≤ ∑ c with S.blk c = i, |lfun c * r' c| := by
              exact Finset.sum_le_sum fun c _ => le_abs_self _
        _ = ∑ c with S.blk c = i, |lfun c| * |r' c| := by
              apply Finset.sum_congr rfl
              intro c _
              exact abs_mul _ _
        _ ≤ ∑ c with S.blk c = i, (1 / 100) * |r' c| := by
              apply Finset.sum_le_sum
              intro c hc
              have hblk : S.blk c = i := (Finset.mem_filter.mp hc).2
              have hl := S.block_l_bound hr ⟨hr', hoff, heq⟩ hblk
              exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
        _ = B1 / 100 := by
              rw [← Finset.mul_sum]
              dsimp [B1]
              ring
    rw [hsum_eq]
    linarith
  have hD1eq : ∑ c with S.blk c = i, (H (r' c) - H (r c)) * r' c =
      (∑ c with S.blk c = i, D1 0 (r' c)) - (∑ c with S.blk c = i, D1 0 (r c)) +
        (∑ c with S.blk c = i, D1 (r' c) (r c)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    have h3 := D1_three_point 0 (r' c) (r c)
    rw [show (H (r' c) - H (r c)) * (0 - r' c) =
        -((H (r' c) - H (r c)) * r' c) by ring] at h3
    linarith
  have hDdiff_nonneg : 0 ≤ ∑ c with S.blk c = i, D1 (r' c) (r c) :=
    Finset.sum_nonneg fun c _ => D1_nonneg _ _
  have hDlower : B1 / 2 - card ≤ ∑ c with S.blk c = i, D1 0 (r' c) := by
    have h := Finset.sum_le_sum (s := univ.filter (fun c => S.blk c = i))
      (f := fun c => |r' c| / 2 - 1) (g := fun c => D1 0 (r' c))
      (fun c _ => D1_zero_lower (r' c))
    have hcalc : ∑ c with S.blk c = i, (|r' c| / 2 - 1) = B1 / 2 - card := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ c with S.blk c = i, |r' c| / 2 = B1 / 2 := by
        rw [← Finset.sum_div]
      have h2 : ∑ c with S.blk c = i, (1 : ℝ) = card := by
        simp [card]
      rw [h1, h2]
    linarith
  have hDupper : ∑ c with S.blk c = i, D1 0 (r c) ≤ 2 * Sr := by
    have h := Finset.sum_le_sum (s := univ.filter (fun c => S.blk c = i))
      (f := fun c => D1 0 (r c)) (g := fun c => 2 * |r c|)
      (fun c _ => D1_zero_upper (r c))
    have hcalc : ∑ c with S.blk c = i, 2 * |r c| = 2 * Sr := by
      rw [← Finset.mul_sum]
    linarith
  have hineq : B1 / 2 - card ≤ 2 * Sr + B1 / 100 := by
    have h1 : ∑ c with S.blk c = i, D1 0 (r' c) ≤
        ∑ c with S.blk c = i, D1 0 (r c) + B1 / 100 := by
      linarith
    linarith
  have hbval : S.bCoef r i = card + Sr := by
    dsimp [card, Sr]
    rfl
  have hfirst : B1 ≤ 5 * S.bCoef r i := by
    rw [hbval]
    nlinarith
  refine ⟨hfirst, ?_⟩
  have hsqrt := sqrt_sum_sq_le_sum_abs (fun c => r' c - r c)
  have hsum_eq : ∑ c, |r' c - r c| = ∑ c with S.blk c = i, |r' c - r c| := by
    rw [show ∑ c with S.blk c = i, |r' c - r c| =
        ∑ c, if S.blk c = i then |r' c - r c| else 0 by rw [Finset.sum_filter]]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : S.blk c = i
    · rw [if_pos hc]
    · rw [if_neg hc]
      have hz : r' c - r c = 0 := by rw [hoff c hc]; ring
      simp [hz]
  have hΔle : ∑ c with S.blk c = i, |r' c - r c| ≤ B1 + Sr := by
    calc
      ∑ c with S.blk c = i, |r' c - r c|
          ≤ ∑ c with S.blk c = i, (|r' c| + |r c|) := by
            apply Finset.sum_le_sum
            intro c _
            exact abs_sub _ _
      _ = B1 + Sr := by
            rw [Finset.sum_add_distrib]
  have hSr_le_b : Sr ≤ S.bCoef r i := by
    rw [hbval]
    linarith
  have hB1_le5 : B1 ≤ 5 * S.bCoef r i := hfirst
  calc
    Real.sqrt (∑ c, (r' c - r c) ^ 2)
        ≤ ∑ c, |r' c - r c| := hsqrt
    _ = ∑ c with S.blk c = i, |r' c - r c| := hsum_eq
    _ ≤ B1 + Sr := hΔle
    _ ≤ 6 * S.bCoef r i := by linarith

private lemma D_eq_sum_D1 {d : ℕ} (x y : Fin d → ℝ) :
    D x y = ∑ i, D1 (x i) (y i) := by
  unfold D Phi dot HVec D1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply]

private lemma lyap_priceStep (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    S.lyap rs vs (S.priceStep r v j).1 (S.priceStep r v j).2 =
      S.lyap rs vs r v + D1 (vs j) (S.predict r v j) - D1 (vs j) (v j) := by
  unfold lyap
  simp only [D_eq_sum_D1, priceStep]
  have hupd : ∑ k, D1 (vs k) (Function.update v j (S.predict r v j) k) =
      ∑ k, D1 (vs k) (v k) - D1 (vs j) (v j) + D1 (vs j) (S.predict r v j) := by
    have h1 := Finset.add_sum_erase (s := univ)
      (f := fun k => D1 (vs k) (Function.update v j (S.predict r v j) k)) (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase (s := univ)
      (f := fun k => D1 (vs k) (v k)) (Finset.mem_univ j)
    have hrest : ∑ k ∈ univ.erase j,
        D1 (vs k) (Function.update v j (S.predict r v j) k) =
        ∑ k ∈ univ.erase j, D1 (vs k) (v k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [← h1, Function.update_self, hrest]
    linarith
  rw [hupd]
  ring

private lemma price_step_bound (hsol : S.IsSolution rs vs)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    S.priceRate r v j * S.lyap rs vs (S.priceStep r v j).1 (S.priceStep r v j).2 ≤
      S.priceRate r v j * S.lyap rs vs r v
        - S.mu * D1 (vs j) (v j)
        - (S.priceRate r v j - S.mu) * D1 (S.predict r v j) (v j)
        - (∑ c, S.M c j * (r c - rs c)) * (S.predict r v j - vs j) := by
  set P := S.priceRate r v j with hPdef
  have hPpos : 0 < P := S.priceRate_pos r v j
  have hsolprice := hsol.2.1 j
  unfold priceResidual MT at hsolprice
  have hMTdiff : (∑ c, S.M c j * r c) - (∑ c, S.M c j * rs c) =
      ∑ c, S.M c j * (r c - rs c) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hres_eq : S.priceResidual r v j =
      (∑ c, S.M c j * (r c - rs c)) + S.mu * (H (v j) - H (vs j)) := by
    unfold priceResidual MT
    linarith [hsolprice, hMTdiff]
  have hHpred : H (S.predict r v j) = H (v j) - S.priceResidual r v j / P := by
    unfold predict
    rw [H_Hinv]
  have hHupdate : H (S.predict r v j) =
      (1 - S.mu / P) * H (v j) + (S.mu / P) * H (vs j) +
        (-(∑ c, S.M c j * (r c - rs c)) / P) := by
    rw [hHpred, hres_eq]
    field_simp [hPpos.ne']
    ring
  have hθ : 0 ≤ S.mu / P := div_nonneg S.mu_pos.le hPpos.le
  have hupd := D1_update_le (v j) (vs j) (S.predict r v j) (S.mu / P)
    (-(∑ c, S.M c j * (r c - rs c)) / P) hHupdate hθ
  have hscaled : P * D1 (vs j) (S.predict r v j) ≤
      (P - S.mu) * D1 (vs j) (v j) - (P - S.mu) * D1 (S.predict r v j) (v j)
        - (∑ c, S.M c j * (r c - rs c)) * (S.predict r v j - vs j) := by
    have hmul := mul_le_mul_of_nonneg_left hupd hPpos.le
    have hEq : P * ((1 - S.mu / P) * D1 (vs j) (v j) -
        D1 (S.predict r v j) (v j) +
        (-(∑ c, S.M c j * (r c - rs c)) / P) * (S.predict r v j - vs j) +
        S.mu / P * D1 (S.predict r v j) (v j)) =
        (P - S.mu) * D1 (vs j) (v j) - (P - S.mu) * D1 (S.predict r v j) (v j)
          - (∑ c, S.M c j * (r c - rs c)) * (S.predict r v j - vs j) := by
      field_simp [hPpos.ne']
      ring
    rw [hEq] at hmul
    exact hmul
  rw [S.lyap_priceStep rs vs r v j]
  linarith

private lemma D_block_update (rs : Fin S.N → ℝ) (r r' : Fin S.N → ℝ) (i : Fin S.q)
    (hoff : ∀ c, S.blk c ≠ i → r' c = r c) :
    D rs r' - D rs r =
      ∑ c with S.blk c = i, (D1 (rs c) (r' c) - D1 (rs c) (r c)) := by
  rw [D_eq_sum_D1, D_eq_sum_D1, ← Finset.sum_sub_distrib]
  have hfilter : ∑ c, (D1 (rs c) (r' c) - D1 (rs c) (r c)) =
      ∑ c with S.blk c = i, (D1 (rs c) (r' c) - D1 (rs c) (r c)) := by
    rw [show (∑ c with S.blk c = i, (D1 (rs c) (r' c) - D1 (rs c) (r c))) =
        ∑ c, if S.blk c = i then (D1 (rs c) (r' c) - D1 (rs c) (r c)) else 0 by
          rw [Finset.sum_filter]]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : S.blk c = i
    · rw [if_pos hc]
    · rw [if_neg hc]
      rw [hoff c hc]
      ring
  rw [hfilter]

private lemma D_price_correction (vs v vplus corr : Fin S.p → ℝ)
    (hcorr : ∀ j, H (vplus j) = H (v j) + corr j) :
    D vs vplus - D vs v =
      ∑ j, (D1 (v j) (vplus j) + corr j * (v j - vs j)) := by
  rw [D_eq_sum_D1, D_eq_sum_D1, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h3 := D1_three_point (vs j) (v j) (vplus j)
  rw [hcorr j] at h3
  ring_nf at h3 ⊢
  linarith

private lemma block_step_bound (hr : S.Dom r) (hsol : S.IsSolution rs vs)
    (i : Fin S.q) (r' : Fin S.N → ℝ) (h : S.IsBlockResponse r v i r') :
    S.blockRate r v i * S.lyap rs vs (S.blockStep r v i r').1 (S.blockStep r v i r').2 ≤
      S.blockRate r v i * S.lyap rs vs r v
        - S.mu * (∑ c with S.blk c = i, D1 (rs c) (r c))
        - (S.blockRate r v i - S.mu) * (∑ c with S.blk c = i, D1 (r' c) (r c))
        + (∑ c with S.blk c = i,
            S.Mv (fun j => S.predict r v j - vs j) c * (r' c - rs c))
        + S.blockRate r v i * ∑ j, D1 (v j) ((S.blockStep r v i r').2 j)
        - (∑ j, (∑ c, S.M c j * (r' c - r c)) * (v j - vs j)) := by
  rcases h with ⟨hr', hoff, heq⟩
  set R := S.blockRate r v i with hRdef
  let A : Fin S.p → ℝ := fun j => S.predict r v j - vs j
  by_cases hne : (univ.filter fun c => S.blk c = i).Nonempty
  · obtain ⟨c0, hc0mem⟩ := hne
    have hc0 : S.blk c0 = i := (Finset.mem_filter.mp hc0mem).2
    have hRpos : 0 < R := by rw [hRdef]; exact S.blockRate_pos_of_mem hc0
    have hRne : R ≠ 0 := hRpos.ne'
    have hscale : ∀ c, S.blk c = i →
        R * (D1 (rs c) (r' c) - D1 (rs c) (r c)) ≤
          -S.mu * D1 (rs c) (r c) - (R - S.mu) * D1 (r' c) (r c)
            + (S.Mv A c - (S.F r' c - S.F rs c)) * (r' c - rs c) := by
      intro c hblk
      have hMvdiff : S.Mv (S.predict r v) c - S.Mv vs c = S.Mv A c := by
        unfold Mv
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [A]
        ring
      have hHrs : S.mu * H (rs c) = S.Mv vs c - S.F rs c := by
        have hpr := hsol.2.2 c
        unfold primalResidual at hpr
        linarith
      have hlfun : H (r' c) =
          (1 - S.mu / R) * H (r c) + (S.mu / R) * H (rs c) +
            (S.Mv A c - (S.F r' c - S.F rs c)) / R := by
        have he := heq c hblk
        have hRdef' : S.blockRate r v i = R := hRdef.symm
        field_simp [hRne] at he ⊢
        linarith [hHrs, hMvdiff]
      have hθ : 0 ≤ S.mu / R := div_nonneg S.mu_pos.le hRpos.le
      have hupd := D1_update_le (r c) (rs c) (r' c) (S.mu / R)
        ((S.Mv A c - (S.F r' c - S.F rs c)) / R) hlfun hθ
      have hEq : R * ((1 - S.mu / R) * D1 (rs c) (r c) -
          D1 (r' c) (r c) +
          ((S.Mv A c - (S.F r' c - S.F rs c)) / R) * (r' c - rs c) +
          S.mu / R * D1 (r' c) (r c)) =
          (R - S.mu) * D1 (rs c) (r c) - (R - S.mu) * D1 (r' c) (r c)
            + (S.Mv A c - (S.F r' c - S.F rs c)) * (r' c - rs c) := by
        field_simp [hRne]
        ring
      have hmul := mul_le_mul_of_nonneg_left hupd hRpos.le
      rw [hEq] at hmul
      linarith
    have hsum := Finset.sum_le_sum (s := univ.filter fun c => S.blk c = i)
      (fun c hc => hscale c (Finset.mem_filter.mp hc).2)
    have hRsum : R * ∑ c with S.blk c = i, (D1 (rs c) (r' c) - D1 (rs c) (r c)) =
        ∑ c with S.blk c = i, R * (D1 (rs c) (r' c) - D1 (rs c) (r c)) := by
      rw [Finset.mul_sum]
    have hDblock := S.D_block_update rs r r' i hoff
    have hFmono := S.F_block_mono hr' hsol.1 i
    have hsum' : R * (D rs r' - D rs r) ≤
        -S.mu * (∑ c with S.blk c = i, D1 (rs c) (r c))
          - (R - S.mu) * (∑ c with S.blk c = i, D1 (r' c) (r c))
          + (∑ c with S.blk c = i, S.Mv A c * (r' c - rs c)) := by
      have hleft : R * (D rs r' - D rs r) =
          ∑ c with S.blk c = i, R * (D1 (rs c) (r' c) - D1 (rs c) (r c)) := by
        rw [hDblock, Finset.mul_sum]
      rw [hleft]
      have hle := hsum
      have h_expand : ∑ c with S.blk c = i,
          (-S.mu * D1 (rs c) (r c) - (R - S.mu) * D1 (r' c) (r c)
            + (S.Mv A c - (S.F r' c - S.F rs c)) * (r' c - rs c)) =
          -S.mu * (∑ c with S.blk c = i, D1 (rs c) (r c))
            - (R - S.mu) * (∑ c with S.blk c = i, D1 (r' c) (r c))
            + (∑ c with S.blk c = i, S.Mv A c * (r' c - rs c))
            - (∑ c with S.blk c = i, (S.F r' c - S.F rs c) * (r' c - rs c)) := by
        have hs1 : ∑ c with S.blk c = i,
            (-S.mu * D1 (rs c) (r c) - (R - S.mu) * D1 (r' c) (r c)
              + (S.Mv A c - (S.F r' c - S.F rs c)) * (r' c - rs c)) =
            ∑ c with S.blk c = i,
              (((-S.mu * D1 (rs c) (r c)) + (-(R - S.mu) * D1 (r' c) (r c))) +
              (S.Mv A c * (r' c - rs c)
                - (S.F r' c - S.F rs c) * (r' c - rs c))) := by
          apply Finset.sum_congr rfl
          intro c _
          ring
        rw [hs1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have ha : ∑ c with S.blk c = i, -S.mu * D1 (rs c) (r c) =
            -S.mu * (∑ c with S.blk c = i, D1 (rs c) (r c)) := by
          rw [Finset.mul_sum]
        have hb : ∑ c with S.blk c = i, -(R - S.mu) * D1 (r' c) (r c) =
            -(R - S.mu) * (∑ c with S.blk c = i, D1 (r' c) (r c)) := by
          rw [Finset.mul_sum]
        rw [ha, hb]
        ring
      rw [h_expand] at hle
      linarith
    have hcorr_def : ∀ j, H ((S.blockStep r v i r').2 j) =
        H (v j) + (-((∑ c, S.M c j * (r' c - r c)) / R)) := by
      intro j
      unfold blockStep
      simp only [H_Hinv]
      ring
    have hDprice := S.D_price_correction vs v (S.blockStep r v i r').2
      (fun j => -((∑ c, S.M c j * (r' c - r c)) / R)) hcorr_def
    have hRcorr : ∀ j, R * (-((∑ c, S.M c j * (r' c - r c)) / R)) =
        -(∑ c, S.M c j * (r' c - r c)) := by
      intro j
      field_simp [hRne]
    have hRcorrSum : R * ∑ j, (-((∑ c, S.M c j * (r' c - r c)) / R)) *
        (v j - vs j) =
        -∑ j, (∑ c, S.M c j * (r' c - r c)) * (v j - vs j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have h := hRcorr j
      calc
        R * (-((∑ c, S.M c j * (r' c - r c)) / R) * (v j - vs j)) =
            (R * (-((∑ c, S.M c j * (r' c - r c)) / R))) * (v j - vs j) := by ring
        _ = -((∑ c, S.M c j * (r' c - r c)) * (v j - vs j)) := by rw [h]; ring
    have hlyap : S.lyap rs vs (S.blockStep r v i r').1 (S.blockStep r v i r').2 =
        S.lyap rs vs r v +
          (D vs (S.blockStep r v i r').2 - D vs v) +
          (D rs (S.blockStep r v i r').1 - D rs r) := by
      unfold lyap
      have hfst : (S.blockStep r v i r').1 = r' := rfl
      rw [hfst]
      ring
    have hDprice' : D vs (S.blockStep r v i r').2 - D vs v =
        ∑ j, (D1 (v j) ((S.blockStep r v i r').2 j) +
          (-((∑ c, S.M c j * (r' c - r c)) / R)) * (v j - vs j)) := hDprice
    rw [hlyap]
    -- multiply target algebra
    have hmain : R * (S.lyap rs vs r v +
          (D vs (S.blockStep r v i r').2 - D vs v) +
          (D rs (S.blockStep r v i r').1 - D rs r)) =
        R * S.lyap rs vs r v +
          (R * (D vs (S.blockStep r v i r').2 - D vs v)) +
          (R * (D rs r' - D rs r)) := by
      have hfst : (S.blockStep r v i r').1 = r' := rfl
      rw [hfst]
      ring
    rw [hmain]
    have hDpriceR : R * (D vs (S.blockStep r v i r').2 - D vs v) =
        R * (∑ j, D1 (v j) ((S.blockStep r v i r').2 j)) +
          R * (∑ j, (-((∑ c, S.M c j * (r' c - r c)) / R)) * (v j - vs j)) := by
      rw [hDprice']
      rw [Finset.sum_add_distrib]
      ring
    rw [hDpriceR, hRcorrSum]
    linarith
  · have hempty : ∀ c, S.blk c ≠ i := by
      intro c hc
      exact hne ⟨c, by simp [hc]⟩
    have hrr : ∀ c, r' c = r c := fun c => hoff c (hempty c)
    have hsumzero : ∀ j, (∑ c, S.M c j * (r' c - r c)) = 0 := by
      intro j
      apply Finset.sum_eq_zero
      intro c _
      rw [hrr c]
      ring
    have hvplus : (S.blockStep r v i r').2 = v := by
      funext j
      unfold blockStep
      simp only
      rw [hsumzero j]
      norm_num
      exact Hinv_H (v j)
    have hr'eq : (S.blockStep r v i r').1 = r := by
      funext c
      exact hrr c
    have hlyap_eq : S.lyap rs vs (S.blockStep r v i r').1 (S.blockStep r v i r').2 =
        S.lyap rs vs r v := by
      rw [hr'eq, hvplus]
    have hsumr' : ∀ j, (∑ c, S.M c j * (r' c - r c)) = 0 := hsumzero
    have hblockempty : ∑ c with S.blk c = i, D1 (rs c) (r c) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      exact absurd (Finset.mem_filter.mp hc).2 (hempty c)
    have hblockupd : ∑ c with S.blk c = i, D1 (r' c) (r c) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      exact absurd (Finset.mem_filter.mp hc).2 (hempty c)
    have hblockM : ∑ c with S.blk c = i,
        S.Mv (fun j => S.predict r v j - vs j) c * (r' c - rs c) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      exact absurd (Finset.mem_filter.mp hc).2 (hempty c)
    have hcorrSum : (∑ j, (∑ c, S.M c j * (r' c - r c)) * (v j - vs j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hsumzero j]
      ring
    have hD1vzero : ∀ j, D1 (v j) ((S.blockStep r v i r').2 j) = 0 := by
      intro j
      rw [hvplus]
      unfold D1
      ring
    have hsumv : ∑ j, D1 (v j) ((S.blockStep r v i r').2 j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact hD1vzero j
    rw [hlyap_eq, hblockempty, hblockupd, hblockM, hsumv, hcorrSum]
    ring_nf
    norm_num

private lemma D1_le_Hdiff_mul (x y : ℝ) :
    D1 x y ≤ (H y - H x) * (y - x) := by
  rw [D1_eq_integral]
  by_cases hxy : y ≤ x
  · have hbound : ∀ t ∈ Set.Icc y x, H t - H y ≤ H x - H y := by
      intro t ht
      have := H_strictMono.monotone ht.2
      linarith
    have hintH : IntervalIntegrable (fun t => H t - H y) volume y x :=
      (H_continuous.sub continuous_const).intervalIntegrable y x
    have hintc : IntervalIntegrable (fun _ : ℝ => H x - H y) volume y x :=
      intervalIntegrable_const
    have hle := intervalIntegral.integral_mono_on hxy hintH hintc hbound
    have hcalc : ∫ t in y..x, (H x - H y) = (H x - H y) * (x - y) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hprod : (H y - H x) * (y - x) = (H x - H y) * (x - y) := by ring
    rw [hprod]
    linarith
  · have hxy' : x ≤ y := le_of_not_ge hxy
    rw [intervalIntegral.integral_symm]
    have hneg : (∫ t in x..y, (H t - H y)) = -∫ t in x..y, (H y - H t) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    rw [hneg, neg_neg]
    have hbound : ∀ t ∈ Set.Icc x y, H y - H t ≤ H y - H x := by
      intro t ht
      have := H_strictMono.monotone ht.1
      linarith
    have hint : IntervalIntegrable (fun t => H y - H t) volume x y :=
      (continuous_const.sub H_continuous).intervalIntegrable x y
    have hintc : IntervalIntegrable (fun _ : ℝ => H y - H x) volume x y :=
      intervalIntegrable_const
    have hle := intervalIntegral.integral_mono_on hxy' hint hintc hbound
    have hcalc : ∫ t in x..y, (H y - H x) = (H y - H x) * (y - x) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith

private lemma price_budget (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    S.priceRate r v j * (S.predict r v j - v j) ^ 2 / (8 * S.aCoef v j) ≤
      (S.priceRate r v j - S.mu) * D1 (S.predict r v j) (v j) := by
  set P := S.priceRate r v j
  set a := S.aCoef v j
  set x := S.predict r v j
  set y := v j
  have hPpos : 0 < P := S.priceRate_pos r v j
  have hapos : 0 < a := S.aCoef_pos v j
  have ha1 : 1 ≤ a := S.aCoef_ge_one v j
  have hPge : 200 ≤ P := by
    have hg : 0 ≤ |S.g j| := abs_nonneg _
    have hs : 0 ≤ ∑ i, S.mBlock i j * S.bCoef r i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (S.mBlock_nonneg i j) (S.bCoef_nonneg r i)
    have hbr : 1 ≤ a + |S.g j| + ∑ i, S.mBlock i j * S.bCoef r i := by linarith
    have hPdef : P = 200 * (a + |S.g j| + ∑ i, S.mBlock i j * S.bCoef r i) := rfl
    nlinarith
  have hhalf : P / 2 ≤ P - S.mu := by
    linarith [S.mu_pos, S.mu_le_one]
  have hpred := (S.predict_close r v j).2
  have hmax : 1 + max |x| |y| ≤ 2 * a := by
    have hy : |y| ≤ a - 1 := by
      dsimp [a, y]
      unfold aCoef
      linarith
    have hx : |x| ≤ 2 * a - 1 := by
      dsimp [x, a] at hpred ⊢
      linarith [abs_nonneg x]
    have hmaxle : max |x| |y| ≤ 2 * a - 1 := max_le hx (le_trans hy (by linarith))
    linarith
  have hlow := D1_lower x y
  have hdenpos : 0 < 2 * (1 + max |x| |y|) := by
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have hmx : 0 ≤ max |x| |y| := le_trans hx0 (le_max_left _ _)
    linarith
  have hdenle : 2 * (1 + max |x| |y|) ≤ 4 * a := by linarith
  have hlow' : (x - y) ^ 2 / (4 * a) ≤ (x - y) ^ 2 / (2 * (1 + max |x| |y|)) := by
    rw [div_le_div_iff₀ (by positivity) hdenpos]
    have hx2 : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    nlinarith
  have hD1ge : (x - y) ^ 2 / (4 * a) ≤ D1 x y := le_trans hlow' hlow
  calc
    P * (x - y) ^ 2 / (8 * a) = (P / 2) * ((x - y) ^ 2 / (4 * a)) := by
      field_simp [hapos.ne']
      ring
    _ ≤ (P / 2) * D1 x y := mul_le_mul_of_nonneg_left hD1ge (by positivity)
    _ ≤ (P - S.mu) * D1 x y := mul_le_mul_of_nonneg_right hhalf (D1_nonneg x y)

private lemma block_budget (hr : S.Dom r) (i : Fin S.q) (r' : Fin S.N → ℝ)
    (h : S.IsBlockResponse r v i r') :
    S.blockRate r v i * (∑ c, (r' c - r c) ^ 2) / (24 * S.bCoef r i) ≤
      (S.blockRate r v i - S.mu) *
        (∑ c with S.blk c = i, D1 (r' c) (r c)) := by
  rcases h with ⟨hr', hoff, heq⟩
  set R := S.blockRate r v i with hRdef
  by_cases hne : (univ.filter fun c => S.blk c = i).Nonempty
  · obtain ⟨c0, hc0mem⟩ := hne
    have hc0 : S.blk c0 = i := (Finset.mem_filter.mp hc0mem).2
    have hRpos : 0 < R := by rw [hRdef]; exact S.blockRate_pos_of_mem hc0
    have hcard : 1 ≤ (univ.filter fun c => S.blk c = i).card := by
      apply Finset.card_pos.mpr
      exact ⟨c0, by simp [hc0]⟩
    have hcardR : (1 : ℝ) ≤ ((univ.filter fun c => S.blk c = i).card : ℝ) := by
      exact_mod_cast hcard
    have hb1 : 1 ≤ S.bCoef r i := by
      unfold bCoef
      have hsum : 0 ≤ ∑ c with S.blk c = i, |r c| :=
        Finset.sum_nonneg fun c _ => abs_nonneg _
      linarith
    have hbpos : 0 < S.bCoef r i := by linarith
    have hRge : 200 * S.bCoef r i ≤ R := by
      rw [hRdef]
      unfold blockRate
      have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
        Finset.sum_nonneg fun c _ => abs_nonneg _
      have hs : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (S.mBlock_nonneg i j) (S.aCoef_pos v j).le
      nlinarith
    have hhalf : R / 2 ≤ R - S.mu := by
      nlinarith [S.mu_pos, S.mu_le_one]
    have hres := S.response_small hr ⟨hr', hoff, heq⟩
    have hper : ∀ c, S.blk c = i →
        (r' c - r c) ^ 2 / (12 * S.bCoef r i) ≤ D1 (r' c) (r c) := by
      intro c hc
      have hlow := D1_lower (r' c) (r c)
      have hr'c : |r' c| ≤ 5 * S.bCoef r i := by
        calc
          |r' c| ≤ ∑ d with S.blk d = i, |r' d| :=
            Finset.single_le_sum (f := fun d => |r' d|) (fun d _ => abs_nonneg _) (by simp [hc])
          _ ≤ 5 * S.bCoef r i := hres.1
      have hrc : |r c| ≤ S.bCoef r i := by
        have h1 : |r c| ≤ ∑ d with S.blk d = i, |r d| :=
          Finset.single_le_sum (f := fun d => |r d|) (fun d _ => abs_nonneg _) (by simp [hc])
        have h2 : 0 ≤ ((univ.filter fun d => S.blk d = i).card : ℝ) := Nat.cast_nonneg _
        unfold bCoef at h1 ⊢
        linarith
      have hmax : 1 + max |r' c| |r c| ≤ 6 * S.bCoef r i := by
        have hm : max |r' c| |r c| ≤ 5 * S.bCoef r i :=
          max_le hr'c (by nlinarith)
        linarith
      have hdenpos : 0 < 2 * (1 + max |r' c| |r c|) := by
        have hx0 : 0 ≤ |r' c| := abs_nonneg _
        have hm : 0 ≤ max |r' c| |r c| := le_trans hx0 (le_max_left _ _)
        linarith
      have hdenle : 2 * (1 + max |r' c| |r c|) ≤ 12 * S.bCoef r i := by linarith
      have hlow' : (r' c - r c) ^ 2 / (12 * S.bCoef r i) ≤
          (r' c - r c) ^ 2 / (2 * (1 + max |r' c| |r c|)) := by
        rw [div_le_div_iff₀ (by positivity) hdenpos]
        have hsq : 0 ≤ (r' c - r c) ^ 2 := sq_nonneg _
        nlinarith
      exact le_trans hlow' hlow
    have hsum_sq_eq : ∑ c, (r' c - r c) ^ 2 =
        ∑ c with S.blk c = i, (r' c - r c) ^ 2 := by
      rw [show (∑ c with S.blk c = i, (r' c - r c) ^ 2) =
          ∑ c, if S.blk c = i then (r' c - r c) ^ 2 else 0 by
            rw [Finset.sum_filter]]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : S.blk c = i
      · rw [if_pos hc]
      · rw [if_neg hc]
        have hz : r' c - r c = 0 := by rw [hoff c hc]; ring
        simp [hz]
    have hsumD1 := Finset.sum_le_sum (s := univ.filter fun c => S.blk c = i)
      (fun c hc => hper c (Finset.mem_filter.mp hc).2)
    have hcalc : ∑ c with S.blk c = i, (r' c - r c) ^ 2 / (12 * S.bCoef r i) =
        (∑ c, (r' c - r c) ^ 2) / (12 * S.bCoef r i) := by
      rw [hsum_sq_eq, Finset.sum_div]
    have hD1lower : (∑ c, (r' c - r c) ^ 2) / (12 * S.bCoef r i) ≤
        ∑ c with S.blk c = i, D1 (r' c) (r c) := by
      rw [← hcalc]
      exact hsumD1
    have hDsum_nonneg : 0 ≤ ∑ c with S.blk c = i, D1 (r' c) (r c) :=
      Finset.sum_nonneg fun c _ => D1_nonneg _ _
    calc
      R * (∑ c, (r' c - r c) ^ 2) / (24 * S.bCoef r i) =
          (R / 2) * ((∑ c, (r' c - r c) ^ 2) / (12 * S.bCoef r i)) := by
        field_simp [hbpos.ne']
        ring
      _ ≤ (R / 2) * (∑ c with S.blk c = i, D1 (r' c) (r c)) :=
        mul_le_mul_of_nonneg_left hD1lower (by positivity)
      _ ≤ (R - S.mu) * (∑ c with S.blk c = i, D1 (r' c) (r c)) :=
        mul_le_mul_of_nonneg_right hhalf hDsum_nonneg
  · have hempty : ∀ c, S.blk c ≠ i := by
      intro c hc
      exact hne ⟨c, by simp [hc]⟩
    have hY0 : ∑ c, (r' c - r c) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      rw [hoff c (hempty c)]
      ring
    have hDsum0 : ∑ c with S.blk c = i, D1 (r' c) (r c) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      exact absurd (Finset.mem_filter.mp hc).2 (hempty c)
    rw [hY0, hDsum0]
    norm_num

private lemma mBlock_le_one (i : Fin S.q) (j : Fin S.p) : S.mBlock i j ≤ 1 := by
  unfold mBlock
  calc
    ∑ c with S.blk c = i, |S.M c j| ≤ ∑ c, |S.M c j| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun c _ _ => abs_nonneg _)
    _ ≤ 1 := S.col_sum j

private lemma block_correction_bound (hr : S.Dom r) (i : Fin S.q) (r' : Fin S.N → ℝ)
    (h : S.IsBlockResponse r v i r') :
    S.blockRate r v i * ∑ j, D1 (v j) ((S.blockStep r v i r').2 j) ≤
      (∑ c, (r' c - r c) ^ 2) / 100 := by
  rcases h with ⟨hr', hoff, heq⟩
  set R := S.blockRate r v i with hRdef
  set Ysq : ℝ := ∑ c, (r' c - r c) ^ 2 with hYsqdef
  set Y : ℝ := Real.sqrt Ysq with hYdef
  have hYsq_nonneg : 0 ≤ Ysq := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hY_nonneg : 0 ≤ Y := Real.sqrt_nonneg _
  have hYsq : Y ^ 2 = Ysq := Real.sq_sqrt hYsq_nonneg
  by_cases hne : (univ.filter fun c => S.blk c = i).Nonempty
  · obtain ⟨c0, hc0mem⟩ := hne
    have hc0 : S.blk c0 = i := (Finset.mem_filter.mp hc0mem).2
    have hRpos : 0 < R := by rw [hRdef]; exact S.blockRate_pos_of_mem hc0
    have hRne : R ≠ 0 := hRpos.ne'
    have hcard : 1 ≤ (univ.filter fun c => S.blk c = i).card := by
      apply Finset.card_pos.mpr
      exact ⟨c0, by simp [hc0]⟩
    have hcardR : (1 : ℝ) ≤ ((univ.filter fun c => S.blk c = i).card : ℝ) := by
      exact_mod_cast hcard
    have hb1 : 1 ≤ S.bCoef r i := by
      unfold bCoef
      have hsum : 0 ≤ ∑ c with S.blk c = i, |r c| :=
        Finset.sum_nonneg fun c _ => abs_nonneg _
      linarith
    have hbpos : 0 < S.bCoef r i := by linarith
    have hRge : 200 * S.bCoef r i ≤ R := by
      rw [hRdef]
      unfold blockRate
      have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
        Finset.sum_nonneg fun c _ => abs_nonneg _
      have hs : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (S.mBlock_nonneg i j) (S.aCoef_pos v j).le
      nlinarith
    have hRsumA : 200 * (∑ j, S.mBlock i j * S.aCoef v j) ≤ R := by
      rw [hRdef]
      unfold blockRate
      have hb := S.bCoef_nonneg r i
      have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
        Finset.sum_nonneg fun c _ => abs_nonneg _
      nlinarith
    have hres := S.response_small hr ⟨hr', hoff, heq⟩
    have hYle : Y ≤ 6 * S.bCoef r i := by
      dsimp [Y, Ysq]
      exact hres.2
    have hΔle : ∀ c, |r' c - r c| ≤ Y := by
      intro c
      have hsq_le : (r' c - r c) ^ 2 ≤ Ysq := by
        dsimp [Ysq]
        exact Finset.single_le_sum (f := fun d => (r' d - r d) ^ 2)
          (fun d _ => sq_nonneg _) (by simp)
      dsimp [Y]
      apply Real.le_sqrt_of_sq_le
      simpa [sq_abs] using hsq_le
    have hsum_block : ∀ j, (∑ c, S.M c j * (r' c - r c)) =
        ∑ c with S.blk c = i, S.M c j * (r' c - r c) := by
      intro j
      rw [show ∑ c with S.blk c = i, S.M c j * (r' c - r c) =
          ∑ c, if S.blk c = i then S.M c j * (r' c - r c) else 0 by
            rw [Finset.sum_filter]]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : S.blk c = i
      · rw [if_pos hc]
      · rw [if_neg hc]
        rw [hoff c hc]
        ring
    have hSabs : ∀ j, |∑ c, S.M c j * (r' c - r c)| ≤ S.mBlock i j * Y := by
      intro j
      rw [hsum_block j]
      calc
        |∑ c with S.blk c = i, S.M c j * (r' c - r c)|
            ≤ ∑ c with S.blk c = i, |S.M c j * (r' c - r c)| :=
          Finset.abs_sum_le_sum_abs (fun c => S.M c j * (r' c - r c)) _
        _ = ∑ c with S.blk c = i, |S.M c j| * |r' c - r c| := by
          apply Finset.sum_congr rfl
          intro c _
          exact abs_mul _ _
        _ ≤ ∑ c with S.blk c = i, |S.M c j| * Y := by
          apply Finset.sum_le_sum
          intro c _
          exact mul_le_mul_of_nonneg_left (hΔle c) (abs_nonneg _)
        _ = S.mBlock i j * Y := by
          unfold mBlock
          rw [Finset.sum_mul]
    let lfun : Fin S.p → ℝ := fun j => -((∑ c, S.M c j * (r' c - r c)) / R)
    have harg : ∀ j, (S.blockStep r v i r').2 j = Hinv (H (v j) + lfun j) := by
      intro j
      unfold blockStep
      rfl
    have hl_bound : ∀ j, |lfun j| ≤ (1 / 4 : ℝ) := by
      intro j
      have hS := hSabs j
      have hm := S.mBlock_le_one i j
      have hmY : S.mBlock i j * Y ≤ 6 * S.bCoef r i := by
        have hmul := mul_le_mul hm hYle hY_nonneg (by norm_num : (0 : ℝ) ≤ 1)
        linarith
      have hsum_le6 : |∑ c, S.M c j * (r' c - r c)| ≤ 6 * S.bCoef r i :=
        le_trans hS hmY
      have h6leR : 6 * S.bCoef r i ≤ R / 4 := by
        nlinarith [hRge, hb1]
      dsimp [lfun]
      rw [abs_neg, abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
      linarith
    have hD1_bound : ∀ j, R * D1 (v j) ((S.blockStep r v i r').2 j) ≤
        2 * S.aCoef v j * (S.mBlock i j * Y) ^ 2 / R := by
      intro j
      have hpert := Hinv_perturb (v j) (lfun j) (hl_bound j)
      have hvplus : (S.blockStep r v i r').2 j = Hinv (H (v j) + lfun j) := harg j
      have hΔv : |(S.blockStep r v i r').2 j - v j| ≤ 2 * S.aCoef v j * |lfun j| := by
        rw [hvplus]
        exact hpert
      have hHvplus : H ((S.blockStep r v i r').2 j) = H (v j) + lfun j := by
        rw [harg j, H_Hinv]
      have hD1le := D1_le_Hdiff_mul (v j) ((S.blockStep r v i r').2 j)
      rw [hHvplus] at hD1le
      have hstep2 : D1 (v j) ((S.blockStep r v i r').2 j) ≤
          2 * S.aCoef v j * |lfun j| ^ 2 := by
        have habs_prod : lfun j * ((S.blockStep r v i r').2 j - v j) ≤
            |lfun j| * |(S.blockStep r v i r').2 j - v j| := by
          have h := le_abs_self (lfun j * ((S.blockStep r v i r').2 j - v j))
          rwa [abs_mul] at h
        have hmul := mul_le_mul_of_nonneg_left hΔv (abs_nonneg (lfun j))
        have hcalc : |lfun j| * (2 * S.aCoef v j * |lfun j|) =
            2 * S.aCoef v j * |lfun j| ^ 2 := by ring
        linarith
      have hRsq := mul_le_mul_of_nonneg_left hstep2 hRpos.le
      have hl_sq : R * |lfun j| ^ 2 =
          (∑ c, S.M c j * (r' c - r c)) ^ 2 / R := by
        dsimp [lfun]
        rw [abs_neg, abs_div, abs_of_pos hRpos, div_pow, sq_abs]
        field_simp [hRne]
      have hSsq : (∑ c, S.M c j * (r' c - r c)) ^ 2 ≤
          (S.mBlock i j * Y) ^ 2 := by
        have hSY : 0 ≤ S.mBlock i j * Y :=
          mul_nonneg (S.mBlock_nonneg i j) hY_nonneg
        have hmul := mul_le_mul (hSabs j) (hSabs j) (abs_nonneg _) hSY
        rw [← sq_abs (∑ c, S.M c j * (r' c - r c)),
          ← sq_abs (S.mBlock i j * Y), abs_of_nonneg hSY]
        simpa [sq] using hmul
      have hdivle : (∑ c, S.M c j * (r' c - r c)) ^ 2 / R ≤
          (S.mBlock i j * Y) ^ 2 / R :=
        div_le_div_of_nonneg_right hSsq hRpos.le
      calc
        R * D1 (v j) ((S.blockStep r v i r').2 j)
            ≤ R * (2 * S.aCoef v j * |lfun j| ^ 2) := hRsq
        _ = 2 * S.aCoef v j * (R * |lfun j| ^ 2) := by ring
        _ = 2 * S.aCoef v j *
            ((∑ c, S.M c j * (r' c - r c)) ^ 2 / R) := by rw [hl_sq]
        _ ≤ 2 * S.aCoef v j * ((S.mBlock i j * Y) ^ 2 / R) := by
          apply mul_le_mul_of_nonneg_left hdivle
          have := S.aCoef_pos v j
          positivity
        _ = 2 * S.aCoef v j * (S.mBlock i j * Y) ^ 2 / R := by ring
    have hsum_le : ∑ j, R * D1 (v j) ((S.blockStep r v i r').2 j) ≤
        ∑ j, 2 * S.aCoef v j * (S.mBlock i j * Y) ^ 2 / R :=
      Finset.sum_le_sum fun j _ => hD1_bound j
    have hsum_rhs_eq : ∑ j, 2 * S.aCoef v j * (S.mBlock i j * Y) ^ 2 / R =
        (2 * Y ^ 2 / R) * ∑ j, S.aCoef v j * S.mBlock i j ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hRne]
    have hm_sq_le : ∀ j, S.aCoef v j * S.mBlock i j ^ 2 ≤
        S.aCoef v j * S.mBlock i j := by
      intro j
      apply mul_le_mul_of_nonneg_left _ (S.aCoef_pos v j).le
      have h0 := S.mBlock_nonneg i j
      have h1 := S.mBlock_le_one i j
      have hmul : 0 ≤ S.mBlock i j * (1 - S.mBlock i j) := mul_nonneg h0 (by linarith)
      nlinarith
    have hsumA2_le : ∑ j, S.aCoef v j * S.mBlock i j ^ 2 ≤ R / 200 := by
      have h1 := Finset.sum_le_sum (fun j (_ : j ∈ univ) => hm_sq_le j)
      have h2 : ∑ j, S.aCoef v j * S.mBlock i j ≤ R / 200 := by
        have hcomm : ∑ j, S.aCoef v j * S.mBlock i j =
            ∑ j, S.mBlock i j * S.aCoef v j := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hcomm]
        nlinarith [hRsumA]
      linarith
    have hRHS_le : ((2 * Y ^ 2 / R) * ∑ j, S.aCoef v j * S.mBlock i j ^ 2) ≤
        (2 * Y ^ 2 / R) * (R / 200) := by
      apply mul_le_mul_of_nonneg_left hsumA2_le
      positivity
    have hfinal : (2 * Y ^ 2 / R) * (R / 200) = Ysq / 100 := by
      rw [hYsq]
      field_simp [hRne]
      ring
    calc
      R * ∑ j, D1 (v j) ((S.blockStep r v i r').2 j)
          = ∑ j, R * D1 (v j) ((S.blockStep r v i r').2 j) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ j, 2 * S.aCoef v j * (S.mBlock i j * Y) ^ 2 / R := hsum_le
      _ = (2 * Y ^ 2 / R) * ∑ j, S.aCoef v j * S.mBlock i j ^ 2 := hsum_rhs_eq
      _ ≤ (2 * Y ^ 2 / R) * (R / 200) := hRHS_le
      _ = Ysq / 100 := hfinal
  · have hempty : ∀ c, S.blk c ≠ i := by
      intro c hc
      exact hne ⟨c, by simp [hc]⟩
    have hrr : ∀ c, r' c = r c := fun c => hoff c (hempty c)
    have hsumzero : ∀ j, (∑ c, S.M c j * (r' c - r c)) = 0 := by
      intro j
      apply Finset.sum_eq_zero
      intro c _
      rw [hrr c]
      ring
    have hvplus : (S.blockStep r v i r').2 = v := by
      funext j
      unfold blockStep
      simp only
      rw [hsumzero j]
      simp [Hinv_H]
    have hDsum0 : ∑ j, D1 (v j) ((S.blockStep r v i r').2 j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hvplus]
      unfold D1
      ring
    have hY0 : (∑ c, (r' c - r c) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      rw [hrr c]
      ring
    rw [hDsum0, hYsqdef, hY0]
    norm_num

private lemma block_cross_bound (i : Fin S.q) (r' : Fin S.N → ℝ) :
    (∑ c with S.blk c = i,
        S.Mv (fun j => S.predict r v j - v j) c * (r' c - r c)) ≤
      Real.sqrt (∑ c, (r' c - r c) ^ 2) *
        ∑ j, S.mBlock i j * |S.predict r v j - v j| := by
  set Y : ℝ := Real.sqrt (∑ c, (r' c - r c) ^ 2) with hYdef
  have hYnonneg : 0 ≤ Y := Real.sqrt_nonneg _
  have hΔ : ∀ c, |r' c - r c| ≤ Y := by
    intro c
    dsimp [Y]
    apply Real.le_sqrt_of_sq_le
    have hsq : (r' c - r c) ^ 2 ≤ ∑ d, (r' d - r d) ^ 2 :=
      Finset.single_le_sum (f := fun d => (r' d - r d) ^ 2)
        (fun d _ => sq_nonneg _) (by simp)
    simpa [sq_abs] using hsq
  have hterm : ∀ c ∈ univ.filter (fun c => S.blk c = i),
      S.Mv (fun j => S.predict r v j - v j) c * (r' c - r c) ≤
        Y * (∑ j, |S.M c j| * |S.predict r v j - v j|) := by
    intro c _
    have hMv : |S.Mv (fun j => S.predict r v j - v j) c| ≤
        ∑ j, |S.M c j| * |S.predict r v j - v j| := by
      unfold Mv
      calc
        |∑ j, S.M c j * (S.predict r v j - v j)|
            ≤ ∑ j, |S.M c j * (S.predict r v j - v j)| :=
          Finset.abs_sum_le_sum_abs (fun j => S.M c j * (S.predict r v j - v j)) univ
        _ = ∑ j, |S.M c j| * |S.predict r v j - v j| := by
          apply Finset.sum_congr rfl
          intro j _
          exact abs_mul _ _
    have hprod : S.Mv (fun j => S.predict r v j - v j) c * (r' c - r c) ≤
        |S.Mv (fun j => S.predict r v j - v j) c| * |r' c - r c| := by
      have h := le_abs_self (S.Mv (fun j => S.predict r v j - v j) c * (r' c - r c))
      rwa [abs_mul] at h
    have hsum_nonneg : 0 ≤ ∑ j, |S.M c j| * |S.predict r v j - v j| :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hmul := mul_le_mul hMv (hΔ c) (abs_nonneg _) hsum_nonneg
    calc
      S.Mv (fun j => S.predict r v j - v j) c * (r' c - r c)
          ≤ |S.Mv (fun j => S.predict r v j - v j) c| * |r' c - r c| := hprod
      _ ≤ (∑ j, |S.M c j| * |S.predict r v j - v j|) * Y := hmul
      _ = Y * (∑ j, |S.M c j| * |S.predict r v j - v j|) := by ring
  have hsum1 := Finset.sum_le_sum (s := univ.filter fun c => S.blk c = i)
    (fun c hc => hterm c hc)
  have hswap : ∑ c with S.blk c = i,
      (∑ j, |S.M c j| * |S.predict r v j - v j|) =
      ∑ j, S.mBlock i j * |S.predict r v j - v j| := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    rfl
  have hfactor : ∑ c with S.blk c = i,
      Y * (∑ j, |S.M c j| * |S.predict r v j - v j|) =
      Y * ∑ j, S.mBlock i j * |S.predict r v j - v j| := by
    rw [← Finset.mul_sum, hswap]
  calc
    (∑ c with S.blk c = i,
        S.Mv (fun j => S.predict r v j - v j) c * (r' c - r c))
        ≤ ∑ c with S.blk c = i,
            Y * (∑ j, |S.M c j| * |S.predict r v j - v j|) := hsum1
    _ = Y * ∑ j, S.mBlock i j * |S.predict r v j - v j| := hfactor

private lemma young_term (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) (j : Fin S.p)
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    S.mBlock i j * X * Y ≤
      S.priceRate r v j * X ^ 2 / (400 * S.aCoef v j) +
        S.blockRate r v i * Y ^ 2 / (400 * S.bCoef r i) := by
  set a := S.aCoef v j
  set b := S.bCoef r i
  set m := S.mBlock i j
  have hapos : 0 < a := S.aCoef_pos v j
  have hbnonneg : 0 ≤ b := S.bCoef_nonneg r i
  have hmnonneg : 0 ≤ m := S.mBlock_nonneg i j
  have hPpos : 0 < S.priceRate r v j := S.priceRate_pos r v j
  have hRnonneg : 0 ≤ S.blockRate r v i := S.blockRate_nonneg r v i
  by_cases hb0 : b = 0
  · have hm0 : m = 0 := by
      dsimp [m]
      unfold mBlock
      have hsumr : 0 ≤ ∑ c with S.blk c = i, |r c| :=
        Finset.sum_nonneg fun c _ => abs_nonneg _
      have hbunfold := hb0
      dsimp [b] at hbunfold
      unfold bCoef at hbunfold
      have hcard0 : ((univ.filter fun c => S.blk c = i).card : ℝ) = 0 := by linarith
      have hcardNat : (univ.filter fun c => S.blk c = i).card = 0 := by
        exact_mod_cast hcard0
      have hfilt : (univ.filter fun c => S.blk c = i) = ∅ :=
        Finset.card_eq_zero.mp hcardNat
      rw [hfilt]
      simp
    rw [hm0]
    have h1 : 0 ≤ S.priceRate r v j * X ^ 2 / (400 * S.aCoef v j) :=
      div_nonneg (mul_nonneg hPpos.le (sq_nonneg X)) (by positivity)
    have h2 : S.blockRate r v i * Y ^ 2 / (400 * S.bCoef r i) = 0 := by
      rw [show S.bCoef r i = 0 from hb0]
      simp
    rw [h2]
    linarith
  · have hbpos : 0 < b := lt_of_le_of_ne hbnonneg (Ne.symm hb0)
    have hcore : m * X * Y ≤
        m * (b / a) * X ^ 2 / 2 + m * (a / b) * Y ^ 2 / 2 := by
      have hsquare : 0 ≤ m * (b * X - a * Y) ^ 2 :=
        mul_nonneg hmnonneg (sq_nonneg _)
      field_simp [hapos.ne', hbpos.ne']
      nlinarith [hsquare]
    have hP_low : 200 * (a + m * b) ≤ S.priceRate r v j := by
      dsimp [a, b, m]
      unfold priceRate
      have hg : 0 ≤ |S.g j| := abs_nonneg _
      have hs : S.mBlock i j * S.bCoef r i ≤ ∑ i, S.mBlock i j * S.bCoef r i :=
        Finset.single_le_sum (f := fun i => S.mBlock i j * S.bCoef r i)
          (fun i _ => mul_nonneg (S.mBlock_nonneg i j) (S.bCoef_nonneg r i)) (by simp)
      nlinarith
    have hR_low : 200 * (b + m * a) ≤ S.blockRate r v i := by
      dsimp [a, b, m]
      unfold blockRate
      have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
        Finset.sum_nonneg fun c _ => abs_nonneg _
      have hs : S.mBlock i j * S.aCoef v j ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
        Finset.single_le_sum (f := fun j => S.mBlock i j * S.aCoef v j)
          (fun j _ => mul_nonneg (S.mBlock_nonneg i j) (S.aCoef_pos v j).le) (by simp)
      have hb := S.bCoef_nonneg r i
      nlinarith
    have hPterm : (1 / 2 : ℝ) * X ^ 2 + (1 / 2 : ℝ) * (m * (b / a)) * X ^ 2 ≤
        S.priceRate r v j * X ^ 2 / (400 * a) := by
      have hden : 0 < 400 * a := by positivity
      rw [le_div_iff₀ hden]
      field_simp [hapos.ne']
      nlinarith [hP_low, sq_nonneg X]
    have hRterm : (1 / 2 : ℝ) * Y ^ 2 + (1 / 2 : ℝ) * (m * (a / b)) * Y ^ 2 ≤
        S.blockRate r v i * Y ^ 2 / (400 * b) := by
      have hden : 0 < 400 * b := by positivity
      rw [le_div_iff₀ hden]
      field_simp [hbpos.ne']
      nlinarith [hR_low, sq_nonneg Y]
    have hXX : 0 ≤ (1 / 2 : ℝ) * X ^ 2 := by positivity
    have hYY : 0 ≤ (1 / 2 : ℝ) * Y ^ 2 := by positivity
    linarith [hcore, hPterm, hRterm]

private lemma sum_eq_filter_of_zero (f : Fin S.N → ℝ) (i : Fin S.q)
    (hz : ∀ c, S.blk c ≠ i → f c = 0) :
    ∑ c, f c = ∑ c with S.blk c = i, f c := by
  rw [show (∑ c with S.blk c = i, f c) = ∑ c, if S.blk c = i then f c else 0 by
    rw [Finset.sum_filter]]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : S.blk c = i
  · rw [if_pos hc]
  · rw [if_neg hc]
    exact hz c hc

private lemma block_positive_budget (hr : S.Dom r) (i : Fin S.q) (r' : Fin S.N → ℝ)
    (h : S.IsBlockResponse r v i r') :
    (∑ c, (r' c - r c) ^ 2) / 100 +
      S.blockRate r v i * (∑ c, (r' c - r c) ^ 2) / (400 * S.bCoef r i) ≤
      S.blockRate r v i * (∑ c, (r' c - r c) ^ 2) / (24 * S.bCoef r i) := by
  set R := S.blockRate r v i
  set b := S.bCoef r i
  set Ysq := ∑ c, (r' c - r c) ^ 2
  have hYsq_nonneg : 0 ≤ Ysq := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hbnonneg : 0 ≤ b := S.bCoef_nonneg r i
  have hRge : 200 * b ≤ R := by
    dsimp [R, blockRate, b]
    have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
      Finset.sum_nonneg fun c _ => abs_nonneg _
    have hs : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (S.mBlock_nonneg i j) (S.aCoef_pos v j).le
    have hb := S.bCoef_nonneg r i
    nlinarith
  by_cases hb0 : b = 0
  · have hres := S.response_small hr h
    have hYzero : Real.sqrt Ysq = 0 := by
      have hle : Real.sqrt Ysq ≤ 0 := by
        have := hres.2
        dsimp [Ysq, b] at this ⊢
        linarith
      linarith [Real.sqrt_nonneg Ysq]
    have hYsq0 : Ysq = 0 := by
      have hsq : (Real.sqrt Ysq) ^ 2 = Ysq := Real.sq_sqrt hYsq_nonneg
      rw [hYzero] at hsq
      linarith
    rw [hYsq0, hb0]
    norm_num
  · have hbpos : 0 < b := lt_of_le_of_ne hbnonneg (Ne.symm hb0)
    field_simp [hbpos.ne']
    nlinarith [hRge, hYsq_nonneg]

private lemma bCoef_eq_zero_mBlock (r : Fin S.N → ℝ) {i : Fin S.q}
    (hb : S.bCoef r i = 0) (j : Fin S.p) : S.mBlock i j = 0 := by
  unfold mBlock
  have hcard : ((univ.filter fun c => S.blk c = i).card : ℝ) = 0 := by
    unfold bCoef at hb
    have hsum : 0 ≤ ∑ c with S.blk c = i, |r c| :=
      Finset.sum_nonneg fun c _ => abs_nonneg _
    linarith
  have hcardNat : (univ.filter fun c => S.blk c = i).card = 0 := by
    exact_mod_cast hcard
  have hfilt : (univ.filter fun c => S.blk c = i) = ∅ :=
    Finset.card_eq_zero.mp hcardNat
  rw [hfilt]
  simp

private lemma weighted_young (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (X : Fin S.p → ℝ) (Y : Fin S.q → ℝ) :
    (∑ i, ∑ j, S.mBlock i j * X j * Y i) ≤
      (∑ j, S.priceRate r v j * X j ^ 2 / (400 * S.aCoef v j)) +
      (∑ i, S.blockRate r v i * Y i ^ 2 / (400 * S.bCoef r i)) := by
  classical
  set b : Fin S.q → ℝ := fun i => S.bCoef r i with hb
  set a : Fin S.p → ℝ := fun j => S.aCoef v j with ha
  set P : Fin S.p → ℝ := fun j => S.priceRate r v j with hP
  set R : Fin S.q → ℝ := fun i => S.blockRate r v i with hR
  set nz : Finset (Fin S.q) := univ.filter fun i => b i ≠ 0 with hnz
  have hLHS_nz : (∑ i ∈ nz, ∑ j, S.mBlock i j * X j * Y i) =
      ∑ i, ∑ j, S.mBlock i j * X j * Y i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hb0 : b i = 0 := by simpa [hnz] using hi
    apply Finset.sum_eq_zero
    intro j _
    have hm0 : S.mBlock i j = 0 := S.bCoef_eq_zero_mBlock r hb0 j
    rw [hm0]
    ring
  have hRHS_block_nz : (∑ i ∈ nz, R i * Y i ^ 2 / (400 * b i)) =
      ∑ i, S.blockRate r v i * Y i ^ 2 / (400 * S.bCoef r i) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hb0 : b i = 0 := by simpa [hnz] using hi
    simp [hb0, hR]
  have hamgm : ∀ i ∈ nz, ∀ j,
      S.mBlock i j * X j * Y i ≤
        S.mBlock i j * b i * X j ^ 2 / (2 * a j) +
          S.mBlock i j * a j * Y i ^ 2 / (2 * b i) := by
    intro i hi j
    have hbi : b i ≠ 0 := by simpa [hnz] using hi
    have hbpos : 0 < b i :=
      lt_of_le_of_ne (by simpa [hb] using S.bCoef_nonneg r i) (Ne.symm hbi)
    have hapos : 0 < a j := by simpa [ha] using S.aCoef_pos v j
    have hsq : 0 ≤ S.mBlock i j * (b i * X j - a j * Y i) ^ 2 :=
      mul_nonneg (S.mBlock_nonneg i j) (sq_nonneg _)
    field_simp [hapos.ne', hbpos.ne']
    nlinarith [hsq]
  have hsum_le : (∑ i ∈ nz, ∑ j, S.mBlock i j * X j * Y i) ≤
      (∑ i ∈ nz, ∑ j, (S.mBlock i j * b i * X j ^ 2 / (2 * a j) +
          S.mBlock i j * a j * Y i ^ 2 / (2 * b i))) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.sum_le_sum fun j _ => hamgm i hi j
  have hsplit : (∑ i ∈ nz, ∑ j, (S.mBlock i j * b i * X j ^ 2 / (2 * a j) +
          S.mBlock i j * a j * Y i ^ 2 / (2 * b i))) =
      (∑ i ∈ nz, ∑ j, S.mBlock i j * b i * X j ^ 2 / (2 * a j)) +
        (∑ i ∈ nz, ∑ j, S.mBlock i j * a j * Y i ^ 2 / (2 * b i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_add_distrib]
  have hterm1 : (∑ i ∈ nz, ∑ j, S.mBlock i j * b i * X j ^ 2 / (2 * a j)) ≤
      ∑ j, P j * X j ^ 2 / (400 * a j) := by
    have hswap : (∑ i ∈ nz, ∑ j, S.mBlock i j * b i * X j ^ 2 / (2 * a j)) =
        ∑ j, (X j ^ 2 / (2 * a j)) * ∑ i ∈ nz, S.mBlock i j * b i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hsum_b_eq : ∀ j, (∑ i ∈ nz, S.mBlock i j * b i) =
        ∑ i, S.mBlock i j * S.bCoef r i := by
      intro j
      dsimp [b]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hb0 : S.bCoef r i = 0 := by simpa [hnz] using hi
      rw [hb0]
      ring
    have hP_ge : ∀ j, 200 * (∑ i, S.mBlock i j * S.bCoef r i) ≤ P j := by
      intro j
      dsimp [P]
      unfold priceRate
      have hg : 0 ≤ |S.g j| := abs_nonneg _
      have haj : 0 ≤ S.aCoef v j := (S.aCoef_pos v j).le
      have hsum : 0 ≤ ∑ i, S.mBlock i j * S.bCoef r i :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (S.mBlock_nonneg i j) (S.bCoef_nonneg r i)
      nlinarith
    calc
      (∑ i ∈ nz, ∑ j, S.mBlock i j * b i * X j ^ 2 / (2 * a j))
          = ∑ j, (X j ^ 2 / (2 * a j)) * ∑ i ∈ nz, S.mBlock i j * b i := hswap
      _ ≤ ∑ j, (X j ^ 2 / (2 * a j)) * (P j / 200) := by
            apply Finset.sum_le_sum
            intro j _
            rw [hsum_b_eq j]
            apply mul_le_mul_of_nonneg_left _
            · have hapos : 0 < a j := by simpa [ha] using S.aCoef_pos v j
              exact div_nonneg (sq_nonneg _) (by linarith)
            · have hp := hP_ge j
              linarith
      _ = ∑ j, P j * X j ^ 2 / (400 * a j) := by
            apply Finset.sum_congr rfl
            intro j _
            have hapos : 0 < a j := by simpa [ha] using S.aCoef_pos v j
            field_simp [hapos.ne']
            ring
  have hterm2 : (∑ i ∈ nz, ∑ j, S.mBlock i j * a j * Y i ^ 2 / (2 * b i)) ≤
      ∑ i, R i * Y i ^ 2 / (400 * b i) := by
    calc
      (∑ i ∈ nz, ∑ j, S.mBlock i j * a j * Y i ^ 2 / (2 * b i))
          = ∑ i ∈ nz, (Y i ^ 2 / (2 * b i)) * ∑ j, S.mBlock i j * a j := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ ≤ ∑ i ∈ nz, (Y i ^ 2 / (2 * b i)) * (R i / 200) := by
            apply Finset.sum_le_sum
            intro i hi
            have hbi : b i ≠ 0 := by simpa [hnz] using hi
            have hbpos : 0 < b i :=
              lt_of_le_of_ne (by simpa [hb] using S.bCoef_nonneg r i) (Ne.symm hbi)
            have hR_ge : 200 * (∑ j, S.mBlock i j * a j) ≤ R i := by
              dsimp [R, a]
              unfold blockRate
              have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
                Finset.sum_nonneg fun c _ => abs_nonneg _
              have hb : 0 ≤ S.bCoef r i := S.bCoef_nonneg r i
              have hs : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
                Finset.sum_nonneg fun j _ =>
                  mul_nonneg (S.mBlock_nonneg i j) (S.aCoef_pos v j).le
              nlinarith
            apply mul_le_mul_of_nonneg_left _
            · exact div_nonneg (sq_nonneg _) (by linarith)
            · have hr := hR_ge
              linarith
      _ = ∑ i ∈ nz, R i * Y i ^ 2 / (400 * b i) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hbi : b i ≠ 0 := by simpa [hnz] using hi
            have hbpos : 0 < b i :=
              lt_of_le_of_ne (by simpa [hb] using S.bCoef_nonneg r i) (Ne.symm hbi)
            field_simp [hbpos.ne']
            ring
      _ = ∑ i, S.blockRate r v i * Y i ^ 2 / (400 * S.bCoef r i) := hRHS_block_nz
  calc
    (∑ i, ∑ j, S.mBlock i j * X j * Y i)
        = ∑ i ∈ nz, ∑ j, S.mBlock i j * X j * Y i := hLHS_nz.symm
    _ ≤ ∑ i ∈ nz, ∑ j, (S.mBlock i j * b i * X j ^ 2 / (2 * a j) +
          S.mBlock i j * a j * Y i ^ 2 / (2 * b i)) := hsum_le
    _ = (∑ i ∈ nz, ∑ j, S.mBlock i j * b i * X j ^ 2 / (2 * a j)) +
        (∑ i ∈ nz, ∑ j, S.mBlock i j * a j * Y i ^ 2 / (2 * b i)) := hsplit
    _ ≤ (∑ j, P j * X j ^ 2 / (400 * a j)) + (∑ i, R i * Y i ^ 2 / (400 * b i)) :=
        add_le_add hterm1 hterm2
    _ = (∑ j, S.priceRate r v j * X j ^ 2 / (400 * S.aCoef v j)) +
        (∑ i, S.blockRate r v i * Y i ^ 2 / (400 * S.bCoef r i)) := rfl

private lemma collapse_resp_sum (r : Fin S.N → ℝ) (g : Fin S.N → ℝ)
    (resp : Fin S.q → Fin S.N → ℝ)
    (hoff : ∀ i c, S.blk c ≠ i → resp i c = r c) :
    (∑ i, ∑ c, g c * (resp i c - r c)) =
      ∑ c, g c * (resp (S.blk c) c - r c) := by
  have h_i : ∀ i, ∑ c, g c * (resp i c - r c) =
      ∑ c with S.blk c = i, g c * (resp i c - r c) := by
    intro i
    apply S.sum_eq_filter_of_zero (fun c => g c * (resp i c - r c)) i
    intro c hc
    rw [hoff i c hc]
    ring
  calc
    (∑ i, ∑ c, g c * (resp i c - r c))
        = ∑ i, ∑ c with S.blk c = i, g c * (resp i c - r c) := by
          apply Finset.sum_congr rfl
          intro i _
          exact h_i i
    _ = ∑ i, ∑ c with S.blk c = i, g c * (resp (S.blk c) c - r c) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro c hc
          have hblk : S.blk c = i := (Finset.mem_filter.mp hc).2
          rw [hblk]
    _ = ∑ c, g c * (resp (S.blk c) c - r c) := by
          rw [Finset.sum_fiberwise univ S.blk
            (fun c => g c * (resp (S.blk c) c - r c))]

private lemma cross_identity (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ)
    (resp : Fin S.q → Fin S.N → ℝ)
    (hoff : ∀ i c, S.blk c ≠ i → resp i c = r c) :
    - (∑ j, (∑ c, S.M c j * (r c - rs c)) * (S.predict r v j - vs j))
    + (∑ i, ∑ c with S.blk c = i,
        S.Mv (fun j => S.predict r v j - vs j) c * (resp i c - rs c))
    - (∑ i, ∑ j, (∑ c, S.M c j * (resp i c - r c)) * (v j - vs j))
    = ∑ i, ∑ c with S.blk c = i,
        S.Mv (fun j => S.predict r v j - v j) c * (resp i c - r c) := by
  set vhat : Fin S.p → ℝ := fun j => S.predict r v j with hvhat
  have hI1 : (∑ j, (∑ c, S.M c j * (r c - rs c)) * (vhat j - vs j)) =
      ∑ j, ∑ c, S.M c j * (r c - rs c) * (vhat j - vs j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
  have hI2 : (∑ i, ∑ c with S.blk c = i,
        S.Mv (fun j => vhat j - vs j) c * (resp i c - rs c)) =
      ∑ j, ∑ c, S.M c j * (vhat j - vs j) * (resp (S.blk c) c - rs c) := by
    calc
      (∑ i, ∑ c with S.blk c = i,
          S.Mv (fun j => vhat j - vs j) c * (resp i c - rs c))
          = ∑ i, ∑ c with S.blk c = i,
              (∑ j, S.M c j * (vhat j - vs j)) * (resp (S.blk c) c - rs c) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro c hc
            unfold Mv
            have hblk : S.blk c = i := (Finset.mem_filter.mp hc).2
            rw [hblk]
      _ = ∑ c, (∑ j, S.M c j * (vhat j - vs j)) * (resp (S.blk c) c - rs c) := by
            rw [Finset.sum_fiberwise univ S.blk
              (fun c => (∑ j, S.M c j * (vhat j - vs j)) * (resp (S.blk c) c - rs c))]
      _ = ∑ c, ∑ j, S.M c j * (vhat j - vs j) * (resp (S.blk c) c - rs c) := by
            apply Finset.sum_congr rfl
            intro c _
            rw [Finset.sum_mul]
      _ = ∑ j, ∑ c, S.M c j * (vhat j - vs j) * (resp (S.blk c) c - rs c) := by
            rw [Finset.sum_comm]
  have hI4 : (∑ i, ∑ j, (∑ c, S.M c j * (resp i c - r c)) * (v j - vs j)) =
      ∑ j, ∑ c, S.M c j * (resp (S.blk c) c - r c) * (v j - vs j) := by
    calc
      (∑ i, ∑ j, (∑ c, S.M c j * (resp i c - r c)) * (v j - vs j))
          = ∑ j, ∑ i, (∑ c, S.M c j * (resp i c - r c)) * (v j - vs j) := by
            rw [Finset.sum_comm]
      _ = ∑ j, (∑ i, ∑ c, S.M c j * (resp i c - r c)) * (v j - vs j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
      _ = ∑ j, (∑ c, S.M c j * (resp (S.blk c) c - r c)) * (v j - vs j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [S.collapse_resp_sum r (fun c => S.M c j) resp hoff]
      _ = ∑ j, ∑ c, S.M c j * (resp (S.blk c) c - r c) * (v j - vs j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
  have hC : (∑ i, ∑ c with S.blk c = i,
        S.Mv (fun j => vhat j - v j) c * (resp i c - r c)) =
      ∑ j, ∑ c, S.M c j * (vhat j - v j) * (resp (S.blk c) c - r c) := by
    calc
      (∑ i, ∑ c with S.blk c = i,
          S.Mv (fun j => vhat j - v j) c * (resp i c - r c))
          = ∑ i, ∑ c with S.blk c = i,
              (∑ j, S.M c j * (vhat j - v j)) * (resp (S.blk c) c - r c) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro c hc
            unfold Mv
            have hblk : S.blk c = i := (Finset.mem_filter.mp hc).2
            rw [hblk]
      _ = ∑ c, (∑ j, S.M c j * (vhat j - v j)) * (resp (S.blk c) c - r c) := by
            rw [Finset.sum_fiberwise univ S.blk
              (fun c => (∑ j, S.M c j * (vhat j - v j)) * (resp (S.blk c) c - r c))]
      _ = ∑ c, ∑ j, S.M c j * (vhat j - v j) * (resp (S.blk c) c - r c) := by
            apply Finset.sum_congr rfl
            intro c _
            rw [Finset.sum_mul]
      _ = ∑ j, ∑ c, S.M c j * (vhat j - v j) * (resp (S.blk c) c - r c) := by
            rw [Finset.sum_comm]
  rw [hI1, hI2, hI4, hC]
  have hneg : - (∑ j, ∑ c, S.M c j * (r c - rs c) * (S.predict r v j - vs j)) =
      ∑ j, ∑ c, -(S.M c j * (r c - rs c) * (S.predict r v j - vs j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib]
  rw [hneg]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

-- Sketch: follow paper §5.1 "Cancellation in expectation" and "Bounding the last two
-- terms". (1) Subtracting Eq. (5) from the update rules: `P_j (H v̂_j − H v_j) =
-- µ(H v*_j − H v_j) − (Mᵀ(r − r*))_j`, and on block i `R_i(H r'_c − H r_c) = µ(H r*_c − H r_c)
-- + (M(v̂ − v*))_c − (F(r')_c − F(r*)_c)`. (2) Apply `D1_update_le` coordinatewise with
-- θ = µ/P_j (resp. µ/R_i ≤ 1/200) and multiply by the rate: the denominators cancel.
-- (3) Sum price terms over j and block terms over i (each block term only changes block i).
-- Drop `−⟨F(r') − F(r*), r' − r*⟩ ≤ 0` (F_mono). The inner products with the unknown `v*`
-- cancel against the price correction: the correction `l_i = −M_iᵀΔ_i/R_i` changes the price
-- error by `⟨l_i, v − v*⟩ + D(v, v⁺ⁱ)`. What remains is
-- `Σ P E_j + Σ R E_i − W₀ E ≤ −µE − ½ΣP_j D(v̂_j,v_j) − ½ΣR_i D(r'_i,r_i) + ⟨M(v̂−v),Δ⟩
--   + Σ_i R_i D(v, v⁺ⁱ)`. (4) Lower-bound the subtracted sums with `D1_lower` and
-- predict_close/response_small: `≥ Σ P X²/(24a) + Σ R Y²/(24b)` with `X_j = |v̂_j − v_j|`,
-- `Y_i = ‖Δ_i‖₂`. Young: `Σ m_ij X_j Y_i ≤ Σ P X²/(200a) + Σ R Y²/(200b)`. And
-- `R_i D(v, v⁺ⁱ) ≤ 2Y_i²Σ_j m_ij² a_j / R_i ≤ Y_i²/50` (`D1_upper`, `Hinv_perturb`,
-- `m_ij ≤ 1`, `R_i ≥ 200 b_i`). Both positive terms fit inside the subtracted sums.
-- Isolate (1)–(4) as helper lemmas. If any step needs a hypothesis not present, file an
-- issue rather than weakening the statement.
-- ASSEMBLY PLAN (manager, after pass 1; all named helpers below already exist in this file):
-- Write X_j := |predict r v j − v j|, Δ := (resp (blk c)) c − r c, Y_i := √(Σ_c ((resp i) c − r c)²).
-- (A) Sum `price_step_bound` over j and `block_step_bound` (with r' = resp i) over i. Using
--     E = Σ_j D1 (vs j) (v j) + Σ_c D1 (rs c) (r c) (`D_eq_sum_D1`, regroup the c-sum by blocks
--     with `Finset.sum_fiberwise`), the µ-terms give exactly −µ·E, and Σ_j P_j E + Σ_i R_i E =
--     totalRate·E.
-- (B) Cross terms. T1 = −Σ_j (Σ_c M c j (r c − rs c))(v̂_j − vs_j),
--     T2 = Σ_i Σ_{c∈i} (M(v̂ − vs))_c ((resp i) c − rs c),
--     T4 = −Σ_i Σ_j (Σ_c M c j ((resp i) c − r c))(v_j − vs_j).
--     Swap sums (`Finset.sum_comm`) and regroup by blocks: T1+T2+T4 =
--     Σ_i Σ_{c∈i} (M(v̂ − v))_c ((resp i) c − r c), which is ≤ Σ_i Y_i Σ_j m_ij X_j by
--     `block_cross_bound` (note `S.Mv (predict − v)`; off-block terms vanish, use
--     `sum_eq_filter_of_zero`).
-- (C) NEW helper (weighted Young; do NOT use `young_term`, which is per pair and would be
--     summed q times):  Σ_i Σ_j m_ij X_j Y_i ≤ Σ_j P_j X_j²/(400 a_j) + Σ_i R_i Y_i²/(400 b_i).
--     Proof: for b_i > 0, m X Y ≤ ½ m (b/a X² + a/b Y²) (AM–GM, `two_mul_le_add_sq`); sum and use
--     Σ_i m_ij b_i ≤ P_j/200 and Σ_j m_ij a_j ≤ R_i/200 (immediate from the rate formulas, all
--     terms ≥ 0). If b_i = 0 the block is empty, so Y_i = 0 and those terms vanish.
-- (D) Budgets: Σ_j P X²/(400a) ≤ Σ_j (P − µ) D1(v̂_j, v_j) by `price_budget` (which has /8a);
--     T3 = Σ_i R_i Σ_j D1(v_j, v⁺ⁱ_j) ≤ Σ_i Y_i²/100 by `block_correction_bound`; and
--     Y_i²/100 + R_i Y_i²/(400 b_i) ≤ (R_i − µ) Σ_{c∈i} D1(r'_c, r_c) by `block_positive_budget` +
--     `block_budget`. Everything left is ≤ 0, giving (totalRate − µ)·E.
/-- **Paper Lemma 5.2** (deterministic form). With exact block responses `resp i` from the
current state, weighting each step by its rate:
`Σ_j P_j E(price j) + Σ_i R_i E(block i) ≤ (W₀ − µ) E`. -/
theorem one_step {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    (resp : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i)) :
    (∑ j, S.priceRate r v j * S.lyap rs vs (S.priceStep r v j).1 (S.priceStep r v j).2) +
      (∑ i, S.blockRate r v i *
        S.lyap rs vs (S.blockStep r v i (resp i)).1 (S.blockStep r v i (resp i)).2) ≤
      (S.totalRate r v - S.mu) * S.lyap rs vs r v := by
  have hprice_sum :
      ∑ j, S.priceRate r v j * S.lyap rs vs (S.priceStep r v j).1 (S.priceStep r v j).2 ≤
      (∑ j, S.priceRate r v j) * S.lyap rs vs r v
        - S.mu * (∑ j, D1 (vs j) (v j))
        - (∑ j, (S.priceRate r v j - S.mu) * D1 (S.predict r v j) (v j))
        - (∑ j, (∑ c, S.M c j * (r c - rs c)) * (S.predict r v j - vs j)) := by
    have hsum := Finset.sum_le_sum (s := univ) fun j _ => S.price_step_bound hsol r v j
    simpa only [Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.mul_sum] using hsum
  have hblock_sum :
      ∑ i, S.blockRate r v i *
        S.lyap rs vs (S.blockStep r v i (resp i)).1 (S.blockStep r v i (resp i)).2 ≤
      (∑ i, S.blockRate r v i) * S.lyap rs vs r v
        - S.mu * (∑ i, ∑ c with S.blk c = i, D1 (rs c) (r c))
        - (∑ i, (S.blockRate r v i - S.mu) *
            ∑ c with S.blk c = i, D1 (resp i c) (r c))
        + (∑ i, ∑ c with S.blk c = i,
            S.Mv (fun j => S.predict r v j - vs j) c * (resp i c - rs c))
        + (∑ i, S.blockRate r v i *
            ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j))
        - (∑ i, ∑ j, (∑ c, S.M c j * (resp i c - r c)) * (v j - vs j)) := by
    have hsum := Finset.sum_le_sum (s := univ) fun i _ => S.block_step_bound hr hsol i (resp i) (hresp i)
    simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul,
      ← Finset.mul_sum] using hsum
  have hE : S.lyap rs vs r v =
      (∑ j, D1 (vs j) (v j)) +
        (∑ i, ∑ c with S.blk c = i, D1 (rs c) (r c)) := by
    unfold lyap
    rw [D_eq_sum_D1 vs v, D_eq_sum_D1 rs r]
    have hEr : (∑ c, D1 (rs c) (r c)) =
        ∑ i, ∑ c with S.blk c = i, D1 (rs c) (r c) := by
      rw [← Finset.sum_fiberwise univ S.blk (fun c => D1 (rs c) (r c))]
    rw [hEr]
  have hbudget :
      - (∑ j, (∑ c, S.M c j * (r c - rs c)) * (S.predict r v j - vs j))
      + (∑ i, ∑ c with S.blk c = i,
          S.Mv (fun j => S.predict r v j - vs j) c * (resp i c - rs c))
      - (∑ i, ∑ j, (∑ c, S.M c j * (resp i c - r c)) * (v j - vs j))
      + (∑ i, S.blockRate r v i *
          ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j))
      ≤
      (∑ j, (S.priceRate r v j - S.mu) * D1 (S.predict r v j) (v j))
      + (∑ i, (S.blockRate r v i - S.mu) *
          ∑ c with S.blk c = i, D1 (resp i c) (r c)) := by
    have hcross := S.cross_identity r v rs vs resp
      (fun i c hc => (hresp i).2.1 c hc)
    have hCbound : (∑ i, ∑ c with S.blk c = i,
          S.Mv (fun j => S.predict r v j - v j) c * (resp i c - r c)) ≤
        ∑ i, ∑ j, S.mBlock i j * |S.predict r v j - v j| *
          Real.sqrt (∑ c, (resp i c - r c) ^ 2) := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
        S.block_cross_bound (r := r) (v := v) i (resp i)
      refine le_trans hsum ?_
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      apply le_of_eq
      ring
    have hboy := S.weighted_young r v
      (fun j => |S.predict r v j - v j|)
      (fun i => Real.sqrt (∑ c, (resp i c - r c) ^ 2))
    have hpriceB : (∑ j, S.priceRate r v j *
          |S.predict r v j - v j| ^ 2 / (400 * S.aCoef v j)) ≤
        ∑ j, (S.priceRate r v j - S.mu) * D1 (S.predict r v j) (v j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [sq_abs]
      have hpb := S.price_budget r v j
      have hapos := S.aCoef_pos v j
      have hPpos := S.priceRate_pos r v j
      have hsq : 0 ≤ (S.predict r v j - v j) ^ 2 := sq_nonneg _
      have hnum : 0 ≤ S.priceRate r v j * (S.predict r v j - v j) ^ 2 :=
        mul_nonneg hPpos.le hsq
      have h8 : 0 < 8 * S.aCoef v j := by linarith
      have hle : 8 * S.aCoef v j ≤ 400 * S.aCoef v j := by linarith
      have hsmall : S.priceRate r v j * (S.predict r v j - v j) ^ 2 /
            (400 * S.aCoef v j) ≤
          S.priceRate r v j * (S.predict r v j - v j) ^ 2 / (8 * S.aCoef v j) :=
        div_le_div_of_nonneg_left hnum h8 hle
      exact le_trans hsmall hpb
    have hblockB : (∑ i, S.blockRate r v i *
          Real.sqrt (∑ c, (resp i c - r c) ^ 2) ^ 2 / (400 * S.bCoef r i)) +
        (∑ i, S.blockRate r v i *
          ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j)) ≤
        ∑ i, (S.blockRate r v i - S.mu) *
          ∑ c with S.blk c = i, D1 (resp i c) (r c) := by
      have hper : ∀ i : Fin S.q,
          S.blockRate r v i *
              Real.sqrt (∑ c, (resp i c - r c) ^ 2) ^ 2 / (400 * S.bCoef r i) +
            S.blockRate r v i *
              ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j) ≤
          (S.blockRate r v i - S.mu) *
            ∑ c with S.blk c = i, D1 (resp i c) (r c) := by
        intro i
        have hcorr := S.block_correction_bound hr i (resp i) (hresp i)
        have hpos := S.block_positive_budget hr i (resp i) (hresp i)
        have hbud := S.block_budget hr i (resp i) (hresp i)
        have hYsq : (Real.sqrt (∑ c, (resp i c - r c) ^ 2)) ^ 2 =
            ∑ c, (resp i c - r c) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun c _ => sq_nonneg _)
        rw [hYsq]
        linarith
      have hsum := Finset.sum_le_sum (s := univ) fun i _ => hper i
      have hsplit : (∑ i, (S.blockRate r v i *
            Real.sqrt (∑ c, (resp i c - r c) ^ 2) ^ 2 / (400 * S.bCoef r i) +
          S.blockRate r v i *
            ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j))) =
          (∑ i, S.blockRate r v i *
            Real.sqrt (∑ c, (resp i c - r c) ^ 2) ^ 2 / (400 * S.bCoef r i)) +
          (∑ i, S.blockRate r v i *
            ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j)) := by
        rw [Finset.sum_add_distrib]
      rw [← hsplit]
      exact hsum
    calc
      - (∑ j, (∑ c, S.M c j * (r c - rs c)) * (S.predict r v j - vs j))
        + (∑ i, ∑ c with S.blk c = i,
            S.Mv (fun j => S.predict r v j - vs j) c * (resp i c - rs c))
        - (∑ i, ∑ j, (∑ c, S.M c j * (resp i c - r c)) * (v j - vs j))
        + (∑ i, S.blockRate r v i *
            ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j))
          = (∑ i, ∑ c with S.blk c = i,
              S.Mv (fun j => S.predict r v j - v j) c * (resp i c - r c)) +
            (∑ i, S.blockRate r v i *
              ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j)) := by
            rw [hcross]
      _ ≤ (∑ i, ∑ j, S.mBlock i j * |S.predict r v j - v j| *
              Real.sqrt (∑ c, (resp i c - r c) ^ 2)) +
            (∑ i, S.blockRate r v i *
              ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j)) := by
            linarith [hCbound]
      _ ≤ ((∑ j, S.priceRate r v j * |S.predict r v j - v j| ^ 2 /
              (400 * S.aCoef v j)) +
            (∑ i, S.blockRate r v i *
              Real.sqrt (∑ c, (resp i c - r c) ^ 2) ^ 2 / (400 * S.bCoef r i))) +
            (∑ i, S.blockRate r v i *
              ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j)) := by
            linarith [hboy]
      _ = (∑ j, S.priceRate r v j * |S.predict r v j - v j| ^ 2 /
              (400 * S.aCoef v j)) +
            ((∑ i, S.blockRate r v i *
              Real.sqrt (∑ c, (resp i c - r c) ^ 2) ^ 2 / (400 * S.bCoef r i)) +
            (∑ i, S.blockRate r v i *
              ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j))) := by
            ring
      _ ≤ (∑ j, (S.priceRate r v j - S.mu) * D1 (S.predict r v j) (v j)) +
            (∑ i, (S.blockRate r v i - S.mu) *
              ∑ c with S.blk c = i, D1 (resp i c) (r c)) := by
            linarith [hpriceB, hblockB]
  have hcombine :
      (∑ j, S.priceRate r v j * S.lyap rs vs (S.priceStep r v j).1 (S.priceStep r v j).2) +
        (∑ i, S.blockRate r v i *
          S.lyap rs vs (S.blockStep r v i (resp i)).1 (S.blockStep r v i (resp i)).2) ≤
      (∑ j, S.priceRate r v j) * S.lyap rs vs r v +
        (∑ i, S.blockRate r v i) * S.lyap rs vs r v
        - S.mu * (∑ j, D1 (vs j) (v j))
        - S.mu * (∑ i, ∑ c with S.blk c = i, D1 (rs c) (r c))
        - ((∑ j, (S.priceRate r v j - S.mu) * D1 (S.predict r v j) (v j)) +
          (∑ i, (S.blockRate r v i - S.mu) *
            ∑ c with S.blk c = i, D1 (resp i c) (r c)))
        + (- (∑ j, (∑ c, S.M c j * (r c - rs c)) * (S.predict r v j - vs j))
          + (∑ i, ∑ c with S.blk c = i,
              S.Mv (fun j => S.predict r v j - vs j) c * (resp i c - rs c))
          - (∑ i, ∑ j, (∑ c, S.M c j * (resp i c - r c)) * (v j - vs j))
          + (∑ i, S.blockRate r v i *
              ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j))) := by
    linarith [hprice_sum, hblock_sum]
  calc
    (∑ j, S.priceRate r v j * S.lyap rs vs (S.priceStep r v j).1 (S.priceStep r v j).2) +
      (∑ i, S.blockRate r v i *
        S.lyap rs vs (S.blockStep r v i (resp i)).1 (S.blockStep r v i (resp i)).2)
        ≤ (∑ j, S.priceRate r v j) * S.lyap rs vs r v +
          (∑ i, S.blockRate r v i) * S.lyap rs vs r v
          - S.mu * (∑ j, D1 (vs j) (v j))
          - S.mu * (∑ i, ∑ c with S.blk c = i, D1 (rs c) (r c))
          - ((∑ j, (S.priceRate r v j - S.mu) * D1 (S.predict r v j) (v j)) +
            (∑ i, (S.blockRate r v i - S.mu) *
              ∑ c with S.blk c = i, D1 (resp i c) (r c)))
          + (- (∑ j, (∑ c, S.M c j * (r c - rs c)) * (S.predict r v j - vs j))
            + (∑ i, ∑ c with S.blk c = i,
                S.Mv (fun j => S.predict r v j - vs j) c * (resp i c - rs c))
            - (∑ i, ∑ j, (∑ c, S.M c j * (resp i c - r c)) * (v j - vs j))
            + (∑ i, S.blockRate r v i *
                ∑ j, D1 (v j) ((S.blockStep r v i (resp i)).2 j))) := hcombine
    _ ≤ (∑ j, S.priceRate r v j) * S.lyap rs vs r v +
          (∑ i, S.blockRate r v i) * S.lyap rs vs r v
          - S.mu * (∑ j, D1 (vs j) (v j))
          - S.mu * (∑ i, ∑ c with S.blk c = i, D1 (rs c) (r c)) := by
        linarith [hbudget]
    _ = (S.totalRate r v - S.mu) * S.lyap rs vs r v := by
        rw [hE]
        unfold totalRate
        ring

end BlockFlow.Rbcd.SaddleSystem

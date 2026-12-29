import BlockFlow.Rbcd.Bounds
import BlockFlow.Gen.StoppedContraction

/-!
# One trial of the randomized block method (paper Lemma 5.3, "Stopping"), task R5c

The block process on states `(r, v)` stops once `‖r‖₁ + ‖v‖₁ ≥ Bcut` and otherwise takes a
sampled step (R5) driven by a uniform draw from `Fin D`. Instantiating the stopped-contraction
lemma (G12) with the drift (R5) and the size bounds (R5b):
`P[stopped or E ≥ ζ after K draws] ≤ (E₀ + Kρ)/T + ((1 − µ/B')^K E₀ + Kρ)/ζ`,
with `ρ = ((p + q)/D)·2(S₀ + 7(N + p + Bcut))²` and `T = (Bcut − 2S₀ − 2(N + p))/16`, where
`S₀ = ‖r*‖₁ + ‖v*‖₁`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset Engine.Independent Engine.Stochastic

variable (S : SaddleSystem)

/-- The stopped block process. `resp r v i` must be an exact block response when `r` is in the
domain. -/
noncomputable def blockProcess (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (B' Bcut : ℝ) (D : ℕ) : Process (Fin D) ((Fin S.N → ℝ) × (Fin S.p → ℝ)) where
  stop := fun s => decide (Bcut ≤ (∑ c, |s.1 c|) + ∑ j, |s.2 j|)
  step := fun s x => S.sampledStep (resp s.1 s.2) B' D s.1 s.2 x

variable {S}

/-! ## Helper facts (the imported `Bounds` module is intentionally left with its own
statements; we re-derive the three estimates locally so the proof here does not depend on
unfinished declarations). -/

private lemma sum_block_filter_eq (S : SaddleSystem) (f : Fin S.N → ℝ) :
    (∑ i : Fin S.q, ∑ c with S.blk c = i, f c) = ∑ c, f c := by
  rw [← Finset.sum_fiberwise Finset.univ S.blk f]

private lemma sum_block_card_eq (S : SaddleSystem) :
    (∑ i : Fin S.q, ((Finset.univ.filter fun c : Fin S.N => S.blk c = i).card : ℝ)) =
      (S.N : ℝ) := by
  have h : (∑ i : Fin S.q, ((Finset.univ.filter fun c : Fin S.N => S.blk c = i).card : ℝ)) =
      ∑ i : Fin S.q, ∑ c with S.blk c = i, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
  rw [h, sum_block_filter_eq S (fun _ => (1 : ℝ))]
  simp

private lemma mBlock_nonneg' (S : SaddleSystem) (i : Fin S.q) (j : Fin S.p) :
    0 ≤ S.mBlock i j := by
  unfold SaddleSystem.mBlock
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma aCoef_nonneg' (S : SaddleSystem) (v : Fin S.p → ℝ) (j : Fin S.p) :
    0 ≤ S.aCoef v j := by
  unfold SaddleSystem.aCoef
  linarith [abs_nonneg (v j)]

private lemma bCoef_nonneg' (S : SaddleSystem) (r : Fin S.N → ℝ) (i : Fin S.q) :
    0 ≤ S.bCoef r i := by
  unfold SaddleSystem.bCoef
  have h1 : (0 : ℝ) ≤ ((Finset.univ.filter fun c : Fin S.N => S.blk c = i).card : ℝ) :=
    Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ∑ c with S.blk c = i, |r c| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

private lemma mBlock_le_one' (S : SaddleSystem) (i : Fin S.q) (j : Fin S.p) :
    S.mBlock i j ≤ 1 := by
  unfold SaddleSystem.mBlock
  calc
    ∑ c with S.blk c = i, |S.M c j| ≤ ∑ c, |S.M c j| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => abs_nonneg _)
    _ ≤ 1 := S.col_sum j

private lemma totalRate_le' (S : SaddleSystem) {s k : ℝ}
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hk : ∀ i, (S.blockDim i : ℝ) ≤ k) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    S.totalRate r v ≤ 200 * (2 * (S.p + ∑ j, |v j|) + ∑ j, |S.g j| +
      (1 + s * k) * (S.N + ∑ c, |r c|) + ∑ c, |S.F 0 c|) := by
  classical
  have h_pa : (∑ j : Fin S.p, S.aCoef v j) = (S.p : ℝ) + ∑ j, |v j| := by
    unfold SaddleSystem.aCoef
    rw [Finset.sum_add_distrib]
    simp
  have h_pb : (∑ i : Fin S.q, S.bCoef r i) = (S.N : ℝ) + ∑ c, |r c| := by
    unfold SaddleSystem.bCoef
    rw [Finset.sum_add_distrib, sum_block_card_eq S,
      sum_block_filter_eq S (fun c => |r c|)]
  have h_row : ∀ i : Fin S.q,
      (∑ j : Fin S.p, S.mBlock i j) ≤ s * (S.blockDim i : ℝ) := by
    intro i
    unfold SaddleSystem.mBlock SaddleSystem.blockDim
    calc
      ∑ j : Fin S.p, ∑ c with S.blk c = i, |S.M c j|
          = ∑ c with S.blk c = i, ∑ j : Fin S.p, |S.M c j| := by
            rw [Finset.sum_comm]
      _ ≤ ∑ c with S.blk c = i, s :=
            Finset.sum_le_sum fun c _ => hs c
      _ = s * ((Finset.univ.filter fun c : Fin S.N => S.blk c = i).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
  have h_row_sk : ∀ i : Fin S.q, (∑ j : Fin S.p, S.mBlock i j) ≤ s * k := by
    intro i
    calc
      ∑ j : Fin S.p, S.mBlock i j ≤ s * (S.blockDim i : ℝ) := h_row i
      _ ≤ s * k := mul_le_mul_of_nonneg_left (hk i) hs0
  have h_cross1 : (∑ j : Fin S.p, ∑ i : Fin S.q, S.mBlock i j * S.bCoef r i) ≤
      s * k * (S.N + ∑ c, |r c|) := by
    calc
      ∑ j : Fin S.p, ∑ i : Fin S.q, S.mBlock i j * S.bCoef r i
          = ∑ i : Fin S.q, ∑ j : Fin S.p, S.mBlock i j * S.bCoef r i := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin S.q, (∑ j : Fin S.p, S.mBlock i j) * S.bCoef r i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
      _ ≤ ∑ i : Fin S.q, (s * k) * S.bCoef r i := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_right (h_row_sk i) (bCoef_nonneg' S r i)
      _ = (s * k) * ∑ i : Fin S.q, S.bCoef r i := by
            rw [Finset.mul_sum]
      _ = s * k * (S.N + ∑ c, |r c|) := by rw [h_pb]
  have h_col : ∀ j : Fin S.p, (∑ i : Fin S.q, S.mBlock i j) ≤ 1 := by
    intro j
    unfold SaddleSystem.mBlock
    rw [sum_block_filter_eq S (fun c => |S.M c j|)]
    exact S.col_sum j
  have h_cross2 : (∑ i : Fin S.q, ∑ j : Fin S.p, S.mBlock i j * S.aCoef v j) ≤
      ∑ j : Fin S.p, S.aCoef v j := by
    calc
      ∑ i : Fin S.q, ∑ j : Fin S.p, S.mBlock i j * S.aCoef v j
          = ∑ j : Fin S.p, ∑ i : Fin S.q, S.mBlock i j * S.aCoef v j := by
            rw [Finset.sum_comm]
      _ = ∑ j : Fin S.p, (∑ i : Fin S.q, S.mBlock i j) * S.aCoef v j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
      _ ≤ ∑ j : Fin S.p, 1 * S.aCoef v j := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_right (h_col j) (aCoef_nonneg' S v j)
      _ = ∑ j : Fin S.p, S.aCoef v j := by simp
  have hA : (∑ j : Fin S.p, (S.aCoef v j + |S.g j| +
        ∑ i : Fin S.q, S.mBlock i j * S.bCoef r i)) ≤
      (S.p + ∑ j, |v j|) + ∑ j, |S.g j| + s * k * (S.N + ∑ c, |r c|) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [h_pa]
    linarith [h_cross1]
  have hB : (∑ i : Fin S.q, (S.bCoef r i +
        (∑ c with S.blk c = i, |S.F 0 c|) +
        ∑ j : Fin S.p, S.mBlock i j * S.aCoef v j)) ≤
      (S.N + ∑ c, |r c|) + (∑ c, |S.F 0 c|) + (S.p + ∑ j, |v j|) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hF : (∑ i : Fin S.q, ∑ c with S.blk c = i, |S.F 0 c|) =
        ∑ c, |S.F 0 c| := sum_block_filter_eq S (fun c => |S.F 0 c|)
    rw [h_pb, hF]
    rw [h_pa] at h_cross2
    linarith [h_cross2]
  unfold SaddleSystem.totalRate SaddleSystem.priceRate SaddleSystem.blockRate
  have hfactor :
      (∑ j : Fin S.p, 200 * (S.aCoef v j + |S.g j| +
          ∑ i : Fin S.q, S.mBlock i j * S.bCoef r i)) +
        (∑ i : Fin S.q, 200 * (S.bCoef r i +
          (∑ c with S.blk c = i, |S.F 0 c|) +
          ∑ j : Fin S.p, S.mBlock i j * S.aCoef v j)) =
      200 * ((∑ j : Fin S.p, (S.aCoef v j + |S.g j| +
          ∑ i : Fin S.q, S.mBlock i j * S.bCoef r i)) +
        (∑ i : Fin S.q, (S.bCoef r i +
          (∑ c with S.blk c = i, |S.F 0 c|) +
          ∑ j : Fin S.p, S.mBlock i j * S.aCoef v j))) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  rw [hfactor]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 200)
  linarith [hA, hB]

private lemma D_eq_sum_D1' {d : ℕ} (x y : Fin d → ℝ) :
    BlockFlow.D x y = ∑ i, BlockFlow.D1 (x i) (y i) := by
  unfold BlockFlow.D BlockFlow.Phi BlockFlow.dot BlockFlow.HVec BlockFlow.D1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply]

private lemma coord_norm_le_D1 (a b : ℝ) :
    |b| ≤ 2 * |a| + 2 + 16 * BlockFlow.D1 a b := by
  by_cases h : |b| ≤ 2 * |a| + 2
  · have hD := BlockFlow.D1_nonneg a b
    have ha0 := abs_nonneg a
    nlinarith
  · push Not at h
    have hbpos : 0 < |b| := by
      have ha0 := abs_nonneg a
      linarith
    have ha_lt : |a| < |b| / 2 := by
      have ha0 := abs_nonneg a
      linarith
    have hmax : max |a| |b| = |b| := by
      apply max_eq_right
      have := abs_nonneg a
      linarith
    have hlow := BlockFlow.D1_lower a b
    rw [hmax] at hlow
    have htri : |b| ≤ |a| + |a - b| := by
      have h1 := abs_add_le a (b - a)
      have heq : a + (b - a) = b := by ring
      rw [heq, abs_sub_comm b a] at h1
      exact h1
    have hAB : |b| / 2 ≤ |a - b| := by linarith
    have hsq : (|b| / 2) ^ 2 ≤ (a - b) ^ 2 := by
      have habs0 : 0 ≤ |a - b| := abs_nonneg _
      have hsum0 : 0 ≤ |a - b| + |b| / 2 := by positivity
      have hdiff0 : 0 ≤ |a - b| - |b| / 2 := by linarith
      have hsq' : (|b| / 2) ^ 2 ≤ |a - b| ^ 2 := by nlinarith
      rw [sq_abs] at hsq'
      exact hsq'
    have hdenpos : 0 < 2 * (1 + |b|) := by linarith [abs_nonneg b]
    have hterm : (|b| / 2) ^ 2 / (2 * (1 + |b|)) ≤ BlockFlow.D1 a b :=
      le_trans (div_le_div_of_nonneg_right hsq hdenpos.le) hlow
    have hmain : |b| ≤ 16 * ((|b| / 2) ^ 2 / (2 * (1 + |b|))) := by
      have hbne : |b| ≠ 0 := ne_of_gt hbpos
      have hb1 : 1 ≤ |b| := by
        have ha0 := abs_nonneg a
        linarith
      field_simp [hbne]
      nlinarith [hbpos, hb1]
    have hterm16 := mul_le_mul_of_nonneg_left hterm (by norm_num : (0 : ℝ) ≤ 16)
    have ha0 := abs_nonneg a
    linarith

private lemma norm_le_lyap' (S : SaddleSystem) (rs r : Fin S.N → ℝ)
    (vs v : Fin S.p → ℝ) :
    (∑ c, |r c|) + (∑ j, |v j|) ≤
      2 * ((∑ c, |rs c|) + ∑ j, |vs j|) + 2 * (S.N + S.p) + 16 * S.lyap rs vs r v := by
  have hcoordr : ∀ c, |r c| ≤ 2 * |rs c| + 2 + 16 * BlockFlow.D1 (rs c) (r c) :=
    fun c => coord_norm_le_D1 (rs c) (r c)
  have hcoordv : ∀ j, |v j| ≤ 2 * |vs j| + 2 + 16 * BlockFlow.D1 (vs j) (v j) :=
    fun j => coord_norm_le_D1 (vs j) (v j)
  have hsumr : (∑ c, |r c|) ≤
      2 * (∑ c, |rs c|) + 2 * (S.N : ℝ) + 16 * ∑ c, BlockFlow.D1 (rs c) (r c) := by
    calc
      ∑ c, |r c| ≤ ∑ c, (2 * |rs c| + 2 + 16 * BlockFlow.D1 (rs c) (r c)) :=
            Finset.sum_le_sum fun c _ => hcoordr c
      _ = 2 * (∑ c, |rs c|) + 2 * (S.N : ℝ) +
            16 * ∑ c, BlockFlow.D1 (rs c) (r c) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
            simp
            ring
  have hsumv : (∑ j, |v j|) ≤
      2 * (∑ j, |vs j|) + 2 * (S.p : ℝ) + 16 * ∑ j, BlockFlow.D1 (vs j) (v j) := by
    calc
      ∑ j, |v j| ≤ ∑ j, (2 * |vs j| + 2 + 16 * BlockFlow.D1 (vs j) (v j)) :=
            Finset.sum_le_sum fun j _ => hcoordv j
      _ = 2 * (∑ j, |vs j|) + 2 * (S.p : ℝ) +
            16 * ∑ j, BlockFlow.D1 (vs j) (v j) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
            simp
            ring
  unfold SaddleSystem.lyap
  rw [D_eq_sum_D1' vs v, D_eq_sum_D1' rs r]
  push_cast
  linarith

private lemma blockRate_nonneg' (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (i : Fin S.q) : 0 ≤ S.blockRate r v i := by
  unfold SaddleSystem.blockRate
  have hb := bCoef_nonneg' S r i
  have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ ∑ j : Fin S.p, S.mBlock i j * S.aCoef v j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mBlock_nonneg' S i j) (aCoef_nonneg' S v j)
  nlinarith

private lemma sum_abs_update_le {d : ℕ} (v : Fin d → ℝ) (j : Fin d) (x : ℝ) :
    (∑ k, |Function.update v j x k|) ≤ (∑ k, |v k|) - |v j| + |x| := by
  have h1 := Finset.add_sum_erase (s := Finset.univ)
    (f := fun k => |Function.update v j x k|) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase (s := Finset.univ)
    (f := fun k => |v k|) (Finset.mem_univ j)
  have hrest : (∑ k ∈ Finset.univ.erase j, |Function.update v j x k|) =
      ∑ k ∈ Finset.univ.erase j, |v k| := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [← h1, ← h2, Function.update_self, hrest]
  linarith

private lemma norm_after_option' (S : SaddleSystem) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (hr : S.Dom r) (resp : Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    (k : Fin (S.p + S.q)) :
    (∑ c, |(S.optStep resp r v k).1 c|) + (∑ j, |(S.optStep resp r v k).2 j|) ≤
      7 * (S.N + S.p + ∑ c, |r c| + ∑ j, |v j|) := by
  classical
  set Rr : ℝ := ∑ c, |r c| with hRr
  set Vv : ℝ := ∑ j, |v j| with hVv
  have hRr0 : 0 ≤ Rr := by
    dsimp [Rr]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hVv0 : 0 ≤ Vv := by
    dsimp [Vv]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hN0 : (0 : ℝ) ≤ S.N := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ S.p := Nat.cast_nonneg _
  refine Fin.addCases (motive := fun k =>
      (∑ c, |(S.optStep resp r v k).1 c|) + (∑ j, |(S.optStep resp r v k).2 j|) ≤
        7 * (S.N + S.p + ∑ c, |r c| + ∑ j, |v j|)) ?_ ?_ k
  · intro j
    simp only [SaddleSystem.optStep, Fin.addCases_left, SaddleSystem.priceStep]
    have hupd := sum_abs_update_le v j (S.predict r v j)
    have hpred := (S.predict_close r v j).2
    unfold SaddleSystem.aCoef at hpred
    have hx : |S.predict r v j| ≤ 1 + 2 * |v j| := by
      linarith [abs_nonneg (S.predict r v j)]
    have hvj_le : |v j| ≤ Vv := by
      dsimp [Vv]
      exact Finset.single_le_sum (f := fun j => |v j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hp1 : (1 : ℝ) ≤ S.p := by
      have hpos : 1 ≤ S.p := by
        have := j.isLt
        omega
      exact_mod_cast hpos
    have hsumupd : (∑ k, |Function.update v j (S.predict r v j) k|) ≤
        2 * Vv + (S.p : ℝ) := by
      have h1 : (∑ k, |Function.update v j (S.predict r v j) k|) ≤
          Vv - |v j| + (1 + 2 * |v j|) := by
        calc
          ∑ k, |Function.update v j (S.predict r v j) k|
              ≤ (∑ k, |v k|) - |v j| + |S.predict r v j| := hupd
          _ ≤ Vv - |v j| + (1 + 2 * |v j|) := by
                dsimp [Vv]
                linarith
      linarith
    have hfinish : Rr + (2 * Vv + (S.p : ℝ)) ≤
        7 * (S.N + S.p + Rr + Vv) := by
      dsimp [Rr, Vv]
      nlinarith [hRr0, hVv0, hN0, hP0]
    linarith
  · intro i
    simp only [SaddleSystem.optStep, Fin.addCases_right, SaddleSystem.blockStep]
    set r' : Fin S.N → ℝ := resp i with hr'def
    have hri : S.IsBlockResponse r v i r' := hresp i
    have hsmall := S.response_small hr hri
    have hoff : ∀ c, S.blk c ≠ i → r' c = r c := hri.2.1
    have hb_le : S.bCoef r i ≤ (S.N : ℝ) + Rr := by
      unfold SaddleSystem.bCoef
      have hcardnat : (Finset.univ.filter fun c : Fin S.N => S.blk c = i).card ≤ S.N := by
        simpa using Finset.card_le_univ (Finset.univ.filter fun c : Fin S.N => S.blk c = i)
      have hcard : ((Finset.univ.filter fun c : Fin S.N => S.blk c = i).card : ℝ) ≤
          (S.N : ℝ) := by exact_mod_cast hcardnat
      have hsum : (∑ c with S.blk c = i, |r c|) ≤ Rr := by
        dsimp [Rr]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      linarith
    have h_rbound : (∑ c, |r' c|) ≤ 6 * ((S.N : ℝ) + Rr) := by
      have hite : (∑ c, |r' c|) =
          (∑ c with S.blk c = i, |r' c|) +
            (∑ c with ¬ S.blk c = i, |r c|) := by
        rw [← Finset.sum_ite (s := Finset.univ) (p := fun c : Fin S.N => S.blk c = i)
          (f := fun c => |r' c|) (g := fun c => |r c|)]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : S.blk c = i
        · simp [hc]
        · simp [hc, hoff c hc]
      have hnonle : (∑ c with ¬ S.blk c = i, |r c|) ≤ Rr := by
        dsimp [Rr]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      rw [hite]
      have hblockle : (∑ c with S.blk c = i, |r' c|) ≤ 5 * S.bCoef r i := hsmall.1
      have h5b : 5 * S.bCoef r i ≤ 5 * ((S.N : ℝ) + Rr) :=
        mul_le_mul_of_nonneg_left hb_le (by norm_num)
      linarith
    set R : ℝ := S.blockRate r v i with hRdef
    have hR_nonneg : 0 ≤ R := blockRate_nonneg' S r v i
    have hb_le_R : 6 * S.bCoef r i ≤ R / 4 := by
      by_cases hne : (Finset.univ.filter fun c : Fin S.N => S.blk c = i).Nonempty
      · have hcard : (1 : ℝ) ≤
            ((Finset.univ.filter fun c : Fin S.N => S.blk c = i).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hne
        have hb1 : 1 ≤ S.bCoef r i := by
          unfold SaddleSystem.bCoef
          have hsumr : 0 ≤ ∑ c with S.blk c = i, |r c| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
        have hRge : 200 * S.bCoef r i ≤ R := by
          dsimp [R]
          unfold SaddleSystem.blockRate
          have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hs : 0 ≤ ∑ j : Fin S.p, S.mBlock i j * S.aCoef v j :=
            Finset.sum_nonneg fun j _ => mul_nonneg (mBlock_nonneg' S i j) (aCoef_nonneg' S v j)
          nlinarith
        nlinarith [hb1]
      · have hempty : (Finset.univ.filter fun c : Fin S.N => S.blk c = i) = ∅ := by
          exact Finset.not_nonempty_iff_eq_empty.mp hne
        have hb0 : S.bCoef r i = 0 := by
          unfold SaddleSystem.bCoef
          simp [hempty]
        rw [hb0]
        nlinarith [hR_nonneg]
    have hD_bound : ∀ j : Fin S.p,
        |∑ c, S.M c j * (r' c - r c)| ≤ 6 * S.bCoef r i := by
      intro j
      set S2 : ℝ := ∑ c, (r' c - r c) ^ 2 with hS2def
      have hS2_nonneg : 0 ≤ S2 :=
        Finset.sum_nonneg fun c _ => sq_nonneg (r' c - r c)
      have hΔle : ∀ c, |r' c - r c| ≤ Real.sqrt S2 := by
        intro c
        have hsq_le : (r' c - r c) ^ 2 ≤ S2 := by
          dsimp [S2]
          exact Finset.single_le_sum (f := fun d => (r' d - r d) ^ 2)
            (fun d _ => sq_nonneg (r' d - r d)) (Finset.mem_univ c)
        apply Real.le_sqrt_of_sq_le
        simpa [sq_abs] using hsq_le
      have hsum_block : (∑ c, S.M c j * (r' c - r c)) =
          ∑ c with S.blk c = i, S.M c j * (r' c - r c) := by
        have hzero : ∀ c, S.blk c ≠ i → S.M c j * (r' c - r c) = 0 := by
          intro c hc
          rw [hoff c hc]
          ring
        rw [show (∑ c with S.blk c = i, S.M c j * (r' c - r c)) =
            ∑ c, if S.blk c = i then S.M c j * (r' c - r c) else 0 from
              Finset.sum_filter _ _]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : S.blk c = i
        · simp [hc]
        · simp [hc, hzero c hc]
      calc
        |∑ c, S.M c j * (r' c - r c)|
            = |∑ c with S.blk c = i, S.M c j * (r' c - r c)| := by rw [hsum_block]
        _ ≤ ∑ c with S.blk c = i, |S.M c j * (r' c - r c)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c with S.blk c = i, |S.M c j| * |r' c - r c| := by
              apply Finset.sum_congr rfl
              intro c _
              exact abs_mul _ _
        _ ≤ ∑ c with S.blk c = i, |S.M c j| * Real.sqrt S2 := by
              apply Finset.sum_le_sum
              intro c _
              exact mul_le_mul_of_nonneg_left (hΔle c) (abs_nonneg _)
        _ = S.mBlock i j * Real.sqrt S2 := by
              unfold SaddleSystem.mBlock
              rw [Finset.sum_mul]
        _ ≤ 1 * (6 * S.bCoef r i) := by
              apply mul_le_mul (mBlock_le_one' S i j) _
              · exact Real.sqrt_nonneg _
              · norm_num
              · dsimp [S2]
                exact hsmall.2
        _ = 6 * S.bCoef r i := by ring
    let lfun : Fin S.p → ℝ := fun j =>
      -((∑ c, S.M c j * (r' c - r c)) / R)
    have hl_bound : ∀ j : Fin S.p, |lfun j| ≤ (1 / 4 : ℝ) := by
      intro j
      dsimp [lfun]
      by_cases hRpos : 0 < R
      · rw [abs_neg, abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
        have hnum := hD_bound j
        have hge := hb_le_R
        nlinarith
      · have hRle : R ≤ 0 := le_of_not_gt hRpos
        have hRzero : R = 0 := le_antisymm hRle hR_nonneg
        rw [hRzero]
        simp
    have hcomp : ∀ j : Fin S.p,
        (S.blockStep r v i r').2 j = Hinv (H (v j) + lfun j) := by
      intro j
      simp only [SaddleSystem.blockStep, lfun]
      dsimp [R]
      rw [sub_eq_add_neg]
    have hpert : ∀ j : Fin S.p,
        |(S.blockStep r v i r').2 j - v j| ≤ S.aCoef v j / 2 := by
      intro j
      have hp := Hinv_perturb (v j) (lfun j) (hl_bound j)
      calc
        |(S.blockStep r v i r').2 j - v j|
            = |Hinv (H (v j) + lfun j) - v j| := by rw [hcomp j]
        _ ≤ 2 * (1 + |v j|) * |lfun j| := hp
        _ ≤ 2 * (1 + |v j|) * (1 / 4) := by
              apply mul_le_mul_of_nonneg_left (hl_bound j)
              have hv0 := abs_nonneg (v j)
              linarith
        _ = S.aCoef v j / 2 := by
              unfold SaddleSystem.aCoef
              ring
    have h_vbound : (∑ j, |(S.blockStep r v i r').2 j|) ≤ 2 * Vv + (S.p : ℝ) := by
      have hcoord : ∀ j : Fin S.p,
          |(S.blockStep r v i r').2 j| ≤ (3 / 2) * |v j| + (1 / 2) := by
        intro j
        have hdj := hpert j
        unfold SaddleSystem.aCoef at hdj
        have htri := abs_add_le (v j) ((S.blockStep r v i r').2 j - v j)
        have heq : v j + ((S.blockStep r v i r').2 j - v j) =
            (S.blockStep r v i r').2 j := by ring
        rw [heq] at htri
        linarith [abs_nonneg (v j)]
      calc
        ∑ j, |(S.blockStep r v i r').2 j|
            ≤ ∑ j, ((3 / 2) * |v j| + (1 / 2)) :=
              Finset.sum_le_sum fun j _ => hcoord j
        _ = (3 / 2) * Vv + (1 / 2) * (S.p : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              simp
              ring
        _ ≤ 2 * Vv + (S.p : ℝ) := by
              nlinarith [hVv0, hP0]
    have hfinish : (∑ c, |(S.blockStep r v i r').1 c|) +
        (∑ j, |(S.blockStep r v i r').2 j|) ≤
        7 * (S.N + S.p + Rr + Vv) := by
      have hr1 : (S.blockStep r v i r').1 = r' := rfl
      rw [hr1]
      have hsumle := add_le_add h_rbound h_vbound
      nlinarith [hN0, hP0, hRr0, hVv0]
    simpa [SaddleSystem.blockStep, R, Rr, Vv] using hfinish

private lemma lyap_nonneg' (S : SaddleSystem) (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) : 0 ≤ S.lyap rs vs r v := by
  unfold SaddleSystem.lyap
  exact add_nonneg (BlockFlow.D_nonneg vs v) (BlockFlow.D_nonneg rs r)

private lemma l2Norm_le_l1Norm' {d : ℕ} (x : Fin d → ℝ) :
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

private lemma D_le_sq_l1_half {d : ℕ} (x y : Fin d → ℝ) :
    BlockFlow.D x y ≤ ((∑ i, |x i|) + (∑ i, |y i|)) ^ 2 / 2 := by
  have hlin : (∑ i, |x i - y i|) ≤ (∑ i, |x i|) + (∑ i, |y i|) := by
    calc
      ∑ i, |x i - y i| ≤ ∑ i, (|x i| + |y i|) :=
            Finset.sum_le_sum fun i _ => abs_sub _ _
      _ = (∑ i, |x i|) + (∑ i, |y i|) := Finset.sum_add_distrib
  have hlin0 : 0 ≤ ∑ i, |(x - y) i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsqrt : BlockFlow.l2Norm (x - y) ≤ ∑ i, |(x - y) i| := l2Norm_le_l1Norm' (x - y)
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

private lemma lyap_le_of_norms (S : SaddleSystem) (rs r : Fin S.N → ℝ)
    (vs v : Fin S.p → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hr : (∑ c, |r c|) ≤ M) (hv : (∑ j, |v j|) ≤ M) :
    S.lyap rs vs r v ≤ ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 := by
  have hSr0 : 0 ≤ ∑ c, |rs c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSv0 : 0 ≤ ∑ j, |vs j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDv := D_le_sq_l1_half vs v
  have hDr := D_le_sq_l1_half rs r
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

-- Sketch: apply `Gen.Contraction.stopped_tail` with inv s := S.Dom s.1, φ s := lyap rs vs s,
-- κ := µ/B' (∈ [0,1]: µ ≤ 1 ≤ B', since B' ≥ 200·(…) ≥ 200), ρ as stated, T as stated.
-- stable: price steps keep r; block responses lie in Dom (`IsBlockResponse`). pos: D ≥ 0.
-- hstopT: on a stopped state, norms ≥ Bcut, so `norm_le_lyap` gives 16 lyap ≥ Bcut − 2S₀ −
-- 2(N+p) = 16T. drift: on a non-stopped state norms < Bcut, so `totalRate_le` + hB' give
-- totalRate ≤ B'; `drift` (R5) gives the contraction with error (1/D)Σ_k(E_k + E); bound each
-- E_k and E by (S₀ + 7(N + p + Bcut))² using `norm_after_option` and
-- D(x*, x) ≤ ‖x − x*‖₂²/2 ≤ (‖x‖₁ + ‖x*‖₁)²/2 (`D_upper`, ℓ2 ≤ ℓ1), and there are p + q options.
set_option maxHeartbeats 1000000 in
/-- **One trial** (paper Lemma 5.3, "Stopping"). -/
theorem trial_tail {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    {s k : ℝ} (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s) (hk : ∀ i, (S.blockDim i : ℝ) ≤ k)
    (hk0 : 0 ≤ k) {B' Bcut ζ : ℝ} {D K : ℕ} [NeZero D]
    (hB' : 200 * (2 * (S.p + Bcut) + ∑ j, |S.g j| + (1 + s * k) * (S.N + Bcut) +
      ∑ c, |S.F 0 c|) ≤ B')
    (hT : 0 < (Bcut - 2 * ((∑ c, |rs c|) + ∑ j, |vs j|) - 2 * (S.N + S.p)) / 16)
    (hζ : 0 < ζ) {r₀ : Fin S.N → ℝ} {v₀ : Fin S.p → ℝ} (hr₀ : S.Dom r₀)
    (hstart : (∑ c, |r₀ c|) + ∑ j, |v₀ j| < Bcut) :
    let P := S.blockProcess resp B' Bcut D
    let S₀ := (∑ c, |rs c|) + ∑ j, |vs j|
    let T := (Bcut - 2 * S₀ - 2 * (S.N + S.p)) / 16
    let ρ := ((S.p + S.q : ℝ) / D) * (2 * (S₀ + 7 * (S.N + S.p + Bcut)) ^ 2)
    let E₀ := S.lyap rs vs r₀ v₀
    ((Law.uniform (Fin D)).probability K
        (fun xs => P.stop (P.run xs (r₀, v₀)) = true ∨
          ζ ≤ S.lyap rs vs (P.run xs (r₀, v₀)).1 (P.run xs (r₀, v₀)).2) : ℝ) ≤
      (E₀ + K * ρ) / T + ((1 - S.mu / B') ^ K * E₀ + K * ρ) / ζ := by
  classical
  let P : Process (Fin D) ((Fin S.N → ℝ) × (Fin S.p → ℝ)) :=
    S.blockProcess resp B' Bcut D
  let S₀ : ℝ := (∑ c, |rs c|) + ∑ j, |vs j|
  let T : ℝ := (Bcut - 2 * S₀ - 2 * (S.N + S.p)) / 16
  let ρ : ℝ := ((S.p + S.q : ℝ) / D) *
    (2 * (S₀ + 7 * (S.N + S.p + Bcut)) ^ 2)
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
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp [ρ]
    apply mul_nonneg
    · apply div_nonneg
      · exact add_nonneg (Nat.cast_nonneg S.p) (Nat.cast_nonneg S.q)
      · exact hDpos.le
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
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
    intro st hdom _ x
    obtain ⟨r, v⟩ := st
    dsimp [P, SaddleSystem.blockProcess]
    dsimp [SaddleSystem.sampledStep]
    cases hsel : Gen.Selection.select D B' (S.optWeight r v) x with
    | none => exact hdom
    | some kk =>
      refine Fin.addCases (motive := fun kk =>
          S.Dom (S.optStep (resp r v) r v kk).1) ?_ ?_ kk
      · intro j
        simp only [SaddleSystem.optStep, Fin.addCases_left, SaddleSystem.priceStep]
        exact hdom
      · intro i
        simp only [SaddleSystem.optStep, Fin.addCases_right, SaddleSystem.blockStep]
        exact (hresp r v hdom i).1
  have pos : ∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ),
      S.Dom st.1 → 0 ≤ S.lyap rs vs st.1 st.2 := by
    intro st _
    exact lyap_nonneg' S rs vs st.1 st.2
  have hstopT : ∀ st : (Fin S.N → ℝ) × (Fin S.p → ℝ),
      S.Dom st.1 → P.stop st = true → T ≤ S.lyap rs vs st.1 st.2 := by
    intro st hdom hstop
    obtain ⟨r, v⟩ := st
    have hge : Bcut ≤ (∑ c, |r c|) + ∑ j, |v j| := by
      dsimp [P, SaddleSystem.blockProcess] at hstop
      exact of_decide_eq_true hstop
    have hnorm := norm_le_lyap' S rs r vs v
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
    have htot := totalRate_le' S hs hs0 hk r v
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
    have hdrift0 := S.drift (D := D) hdom hsol (resp r v) (hresp r v hdom) hBpos hBstate
    dsimp [P, SaddleSystem.blockProcess]
    have hS₀_eq : S₀ = (∑ c, |rs c|) + ∑ j, |vs j| := rfl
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
      have hly := lyap_le_of_norms S rs r vs v hM_nonneg hrM hvM
      have hQeq : ((∑ c, |rs c|) + (∑ j, |vs j|) + M) ^ 2 = Q := by
        dsimp [Q, S₀]
      rwa [hQeq] at hly
    have hEk_le : ∀ kk : Fin (S.p + S.q),
        S.lyap rs vs (S.optStep (resp r v) r v kk).1
          (S.optStep (resp r v) r v kk).2 ≤ Q := by
      intro kk
      have hnorm := norm_after_option' S hdom (resp r v)
        (hresp r v hdom) kk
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
      have hly := lyap_le_of_norms S rs (S.optStep (resp r v) r v kk).1 vs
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
            (S.optStep (resp r v) r v kk).2 + S.lyap rs vs r v)) ≤ ρ := by
      calc
        (1 / (D : ℝ)) *
            (∑ kk : Fin (S.p + S.q),
              (S.lyap rs vs (S.optStep (resp r v) r v kk).1
                (S.optStep (resp r v) r v kk).2 + S.lyap rs vs r v))
            ≤ (1 / (D : ℝ)) * ((S.p + S.q : ℝ) * (2 * Q)) :=
              mul_le_mul_of_nonneg_left hsumQ (by positivity)
        _ = ρ := by
              dsimp [ρ, Q, M]
              rw [one_div, div_eq_mul_inv]
              ring
    refine le_trans hdrift0 ?_
    gcongr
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
        rw [D_eq_sum_D1']
        apply Finset.sum_eq_zero
        intro j _
        have hj := j.isLt
        omega
      have hDr : BlockFlow.D rs r₀ = 0 := by
        rw [D_eq_sum_D1']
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
      have hEpos := lyap_nonneg' S rs vs st.1 st.2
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

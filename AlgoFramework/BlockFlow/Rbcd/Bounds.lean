import BlockFlow.Rbcd.Drift
import BlockFlow.Rbcd.LocalSolve

/-!
# Size bounds for the stopped block method (paper §5.2 "Stopping"), task R5b

Three explicit facts used to instantiate the stopped-contraction lemma (G12):
1. `totalRate_le`: with row sums `Σ_j |M c j| ≤ s` and block dimensions `≤ k`, the total rate is
   bounded by the norms of the state;
2. `norm_le_lyap`: `‖r‖₁ + ‖v‖₁ ≤ 2(‖r*‖₁ + ‖v*‖₁) + 2(N + p) + 16 E` (crossing a large cutoff
   forces a large Lyapunov value);
3. `norm_after_option`: any price or block step keeps
   `‖r'‖₁ + ‖v'‖₁ ≤ 7 (N + p + ‖r‖₁ + ‖v‖₁)`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset

variable {S : SaddleSystem}

private lemma bCoef_nonneg_b (r : Fin S.N → ℝ) (i : Fin S.q) : 0 ≤ S.bCoef r i := by
  unfold bCoef
  have h1 : (0 : ℝ) ≤ ((univ.filter fun c => S.blk c = i).card : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ c with S.blk c = i, |r c| := Finset.sum_nonneg fun c _ => abs_nonneg _
  linarith

private lemma aCoef_eq_one_add_abs_b (v : Fin S.p → ℝ) (j : Fin S.p) :
    S.aCoef v j = 1 + |v j| := rfl

private lemma sum_aCoef_b (v : Fin S.p → ℝ) :
    ∑ j, S.aCoef v j = (S.p : ℝ) + ∑ j, |v j| := by
  unfold aCoef
  rw [Finset.sum_add_distrib]
  simp

private lemma sum_mBlock_row_b {s : ℝ} (hs : ∀ c, ∑ j, |S.M c j| ≤ s)
    (i : Fin S.q) :
    ∑ j, S.mBlock i j ≤ s * (S.blockDim i : ℝ) := by
  unfold mBlock blockDim
  rw [Finset.sum_comm]
  calc
    ∑ c with S.blk c = i, ∑ j, |S.M c j|
        ≤ ∑ c with S.blk c = i, s :=
          Finset.sum_le_sum fun c _ => hs c
    _ = s * ((univ.filter fun c => S.blk c = i).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

private lemma sum_bCoef_b (r : Fin S.N → ℝ) :
    ∑ i, S.bCoef r i = (S.N : ℝ) + ∑ c, |r c| := by
  unfold bCoef
  rw [Finset.sum_add_distrib]
  congr 1
  · have hcard : ∀ i : Fin S.q,
        ((univ.filter fun c => S.blk c = i).card : ℝ) =
          ∑ c : Fin S.N, if S.blk c = i then (1 : ℝ) else 0 := by
      intro i
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard]
    rw [Finset.sum_comm]
    simp
  · rw [← Finset.sum_fiberwise univ S.blk (fun c => |r c|)]

private lemma sum_mBlock_col_b (j : Fin S.p) :
    ∑ i, S.mBlock i j = ∑ c, |S.M c j| := by
  unfold mBlock
  rw [← Finset.sum_fiberwise univ S.blk (fun c => |S.M c j|)]

-- Sketch: expand totalRate. Σ_j P_j = 200(p + ‖v‖₁ + ‖g‖₁ + Σ_i b_i Σ_j m_ij) and
-- Σ_j m_ij = Σ_{c∈i} Σ_j |M c j| ≤ s·dim_i ≤ s k; Σ_i b_i = N + ‖r‖₁ (blocks partition Fin N:
-- `Finset.sum_fiberwise`). Σ_i R_i = 200(Σ b_i + Σ_i ‖F_i(0)‖₁ + Σ_j a_j Σ_i m_ij) and
-- Σ_i m_ij = Σ_c |M c j| ≤ 1 (col_sum), Σ_j a_j = p + ‖v‖₁; Σ_i ‖F_i(0)‖₁ = ‖F(0)‖₁.
/-- Total rate in terms of the state's norms. -/
theorem totalRate_le {s k : ℝ} (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hk : ∀ i, (S.blockDim i : ℝ) ≤ k) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    S.totalRate r v ≤ 200 * (2 * (S.p + ∑ j, |v j|) + ∑ j, |S.g j| +
      (1 + s * k) * (S.N + ∑ c, |r c|) + ∑ c, |S.F 0 c|) := by
  have hprice :
      ∑ j, S.priceRate r v j ≤
        200 * ((S.p : ℝ) + ∑ j, |v j| + ∑ j, |S.g j| +
          s * k * ((S.N : ℝ) + ∑ c, |r c|)) := by
    unfold priceRate
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 200)
    have hsplit :
        ∑ j, (S.aCoef v j + |S.g j| + ∑ i, S.mBlock i j * S.bCoef r i) =
          (∑ j, S.aCoef v j) + (∑ j, |S.g j|) +
            ∑ j, ∑ i, S.mBlock i j * S.bCoef r i := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsplit]
    have hm_swap :
        ∑ j, ∑ i, S.mBlock i j * S.bCoef r i =
          ∑ i, S.bCoef r i * ∑ j, S.mBlock i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hmb : ∑ i, S.bCoef r i * ∑ j, S.mBlock i j ≤
        s * k * ∑ i, S.bCoef r i := by
      calc
        ∑ i, S.bCoef r i * ∑ j, S.mBlock i j
            ≤ ∑ i, S.bCoef r i * (s * k) := by
              apply Finset.sum_le_sum
              intro i _
              apply mul_le_mul_of_nonneg_left _ (S.bCoef_nonneg_b r i)
              calc
                ∑ j, S.mBlock i j ≤ s * (S.blockDim i : ℝ) := S.sum_mBlock_row_b hs i
                _ ≤ s * k := mul_le_mul_of_nonneg_left (hk i) hs0
        _ = s * k * ∑ i, S.bCoef r i := by
              rw [← Finset.sum_mul]
              ring
    rw [hm_swap, S.sum_aCoef_b v]
    have hmb' : ∑ i, S.bCoef r i * ∑ j, S.mBlock i j ≤
        s * k * ((S.N : ℝ) + ∑ c, |r c|) := by
      rw [← S.sum_bCoef_b r]
      exact hmb
    linarith
  have hblock :
      ∑ i, S.blockRate r v i ≤
        200 * (((S.N : ℝ) + ∑ c, |r c|) + ∑ c, |S.F 0 c| +
          ((S.p : ℝ) + ∑ j, |v j|)) := by
    unfold blockRate
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 200)
    have hsplit :
        ∑ i, (S.bCoef r i + (∑ c with S.blk c = i, |S.F 0 c|) +
            ∑ j, S.mBlock i j * S.aCoef v j) =
          (∑ i, S.bCoef r i) + (∑ i, ∑ c with S.blk c = i, |S.F 0 c|) +
            ∑ i, ∑ j, S.mBlock i j * S.aCoef v j := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsplit, S.sum_bCoef_b r]
    have hF0 : (∑ i, ∑ c with S.blk c = i, |S.F 0 c|) = ∑ c, |S.F 0 c| := by
      rw [← Finset.sum_fiberwise univ S.blk (fun c => |S.F 0 c|)]
    rw [hF0]
    have hma :
        ∑ i, ∑ j, S.mBlock i j * S.aCoef v j ≤ (S.p : ℝ) + ∑ j, |v j| := by
      rw [Finset.sum_comm]
      calc
        ∑ j, ∑ i, S.mBlock i j * S.aCoef v j
            = ∑ j, S.aCoef v j * ∑ i, S.mBlock i j := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ ≤ ∑ j, S.aCoef v j * 1 := by
              apply Finset.sum_le_sum
              intro j _
              have hcol : ∑ i, S.mBlock i j ≤ 1 := by
                have := S.col_sum j
                simpa [S.sum_mBlock_col_b j] using this
              exact mul_le_mul_of_nonneg_left hcol (by
                unfold aCoef; linarith [abs_nonneg (v j)])
        _ = ∑ j, S.aCoef v j := by
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = (S.p : ℝ) + ∑ j, |v j| := S.sum_aCoef_b v
    have hr0 : 0 ≤ (S.N : ℝ) + ∑ c, |r c| := by
      have : (0 : ℝ) ≤ (S.N : ℝ) := Nat.cast_nonneg _
      have : 0 ≤ ∑ c, |r c| := Finset.sum_nonneg fun c _ => abs_nonneg _
      linarith
    have hf0 : 0 ≤ ∑ c, |S.F 0 c| := Finset.sum_nonneg fun c _ => abs_nonneg _
    linarith
  unfold totalRate
  have hsum := add_le_add hprice hblock
  linarith

-- Sketch: per coordinate, |x| ≤ 2|x*| + 2 + 16 D1(x*, x): if |x| ≤ 2|x*| + 2 trivially (D1 ≥ 0);
-- else |x − x*| ≥ |x|/2, |x| ≥ 2 and max(|x|,|x*|) = |x|, so by `D1_lower`
-- D1(x*, x) ≥ (x − x*)²/(2(1+|x|)) ≥ |x|²/(8(1+|x|)) ≥ |x|/16. Sum over coordinates
-- (D = Σ D1, `D_eq_sum_D1`-style unfolding of `BlockFlow.D`) for r and v.
private lemma scalar_norm_le_lyap (y x : ℝ) :
    |x| ≤ 2 * |y| + 2 + 16 * D1 y x := by
  by_cases h : |x| ≤ 2 * |y| + 2
  · have hnn : 0 ≤ D1 y x := D1_nonneg y x
    linarith
  · have hx_gt : 2 * |y| + 2 < |x| := not_le.mp h
    have hx2 : 2 < |x| := by linarith [abs_nonneg y]
    have hxpos : 0 < |x| := by linarith
    have hylt : |y| < |x| := by linarith
    have htri : |x - y| ≥ |x| - |y| := by
      have := abs_sub_abs_le_abs_sub x y
      linarith
    have hhalf : |x| / 2 ≤ |x - y| := by
      have hylo : |y| ≤ (|x| - 2) / 2 := by linarith
      linarith
    have hmax : max |y| |x| = |x| := max_eq_right hylt.le
    have hlow := D1_lower y x
    rw [hmax] at hlow
    have hsq : |x| ^ 2 / 4 ≤ (y - x) ^ 2 := by
      have hsqeq : |x - y| ^ 2 = (y - x) ^ 2 := by
        rw [sq_abs]
        ring
      have h2 : |x| ^ 2 / 4 ≤ |x - y| ^ 2 := by
        have h0 : 0 ≤ |x - y| := abs_nonneg _
        nlinarith
      linarith
    have hden : 0 < 2 * (1 + |x|) := by linarith
    have hstep : |x| ^ 2 / 4 / (2 * (1 + |x|)) ≤ D1 y x := by
      calc
        |x| ^ 2 / 4 / (2 * (1 + |x|))
            ≤ (y - x) ^ 2 / (2 * (1 + |x|)) := by
              apply div_le_div_of_nonneg_right hsq hden.le
        _ ≤ D1 y x := hlow
    have hx16 : |x| / 16 ≤ |x| ^ 2 / 4 / (2 * (1 + |x|)) := by
      have heq : |x| ^ 2 / 4 / (2 * (1 + |x|)) = |x| ^ 2 / (8 * (1 + |x|)) := by
        field_simp
        ring
      rw [heq]
      have hden2 : 0 < 8 * (1 + |x|) := by positivity
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) hden2]
      have hsq0 : 0 ≤ |x| := hxpos.le
      nlinarith
    have hxle : |x| ≤ 16 * D1 y x := by
      have : |x| / 16 ≤ D1 y x := le_trans hx16 hstep
      nlinarith
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have hy0 : 0 ≤ |y| := abs_nonneg y
    nlinarith

private lemma D_eq_sum_D1_b {d : ℕ} (x y : Fin d → ℝ) :
    BlockFlow.D x y = ∑ i, D1 (x i) (y i) := by
  unfold BlockFlow.D BlockFlow.Phi BlockFlow.dot BlockFlow.HVec D1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply]

/-- Large norms force a large Lyapunov value. -/
theorem norm_le_lyap (rs r : Fin S.N → ℝ) (vs v : Fin S.p → ℝ) :
    (∑ c, |r c|) + (∑ j, |v j|) ≤
      2 * ((∑ c, |rs c|) + ∑ j, |vs j|) + 2 * (S.N + S.p) + 16 * S.lyap rs vs r v := by
  have hr_sum : ∑ c, |r c| ≤
      ∑ c, (2 * |rs c| + 2 + 16 * D1 (rs c) (r c)) :=
    Finset.sum_le_sum fun c _ => scalar_norm_le_lyap (rs c) (r c)
  have hv_sum : ∑ j, |v j| ≤
      ∑ j, (2 * |vs j| + 2 + 16 * D1 (vs j) (v j)) :=
    Finset.sum_le_sum fun j _ => scalar_norm_le_lyap (vs j) (v j)
  have hr_expand : ∑ c, (2 * |rs c| + 2 + 16 * D1 (rs c) (r c)) =
      2 * (∑ c, |rs c|) + 2 * (S.N : ℝ) + 16 * ∑ c, D1 (rs c) (r c) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp
    ring
  have hv_expand : ∑ j, (2 * |vs j| + 2 + 16 * D1 (vs j) (v j)) =
      2 * (∑ j, |vs j|) + 2 * (S.p : ℝ) + 16 * ∑ j, D1 (vs j) (v j) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp
    ring
  have hD : S.lyap rs vs r v =
      (∑ j, D1 (vs j) (v j)) + ∑ c, D1 (rs c) (r c) := by
    unfold lyap
    rw [D_eq_sum_D1_b, D_eq_sum_D1_b]
  rw [hD]
  linarith

-- Sketch: price step j: only v_j changes, to v̂_j with 1 + |v̂_j| ≤ 2(1 + |v_j|) (`predict_close`),
-- so ‖v'‖₁ ≤ ‖v‖₁ + 2(1 + |v_j|) ≤ 3‖v‖₁ + 2. Block step i: ‖r'‖₁ ≤ ‖r‖₁ + 5 b_i ≤ 6(N + ‖r‖₁)
-- (`response_small`); price correction l_j = −Σ_c M c j Δ_c / R_i has |l_j| ≤ m_ij ‖Δ_i‖₂/R_i ≤
-- 6 b_i/(200 b_i) = 3/100 ≤ 1/4 (Cauchy–Schwarz, m_ij ≤ 1, R_i ≥ 200 b_i; empty block: trivial),
-- so `Hinv_perturb` gives |v⁺_j − v_j| ≤ 2(1+|v_j|)|l_j| ≤ 0.06(1 + |v_j|) and
-- ‖v⁺‖₁ ≤ 1.06‖v‖₁ + 0.06 p. Both cases are ≤ 7(N + p + ‖r‖₁ + ‖v‖₁).
private lemma blockRate_ge_b (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q)
    (_hne : (univ.filter fun c => S.blk c = i).Nonempty) :
    200 * S.bCoef r i ≤ S.blockRate r v i := by
  unfold blockRate
  have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
    Finset.sum_nonneg fun c _ => abs_nonneg _
  have hma : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg
    · unfold mBlock
      exact Finset.sum_nonneg fun c _ => abs_nonneg _
    · unfold aCoef
      linarith [abs_nonneg (v j)]
  nlinarith

private lemma abs_predict_le (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    |S.predict r v j| ≤ 2 * S.aCoef v j := by
  have h := (S.predict_close r v j).2
  have h0 := abs_nonneg (S.predict r v j)
  linarith

private lemma price_norm_step (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    (∑ c, |r c|) + (∑ l, |(S.priceStep r v j).2 l|) ≤
      (∑ c, |r c|) + 3 * (∑ l, |v l|) + 2 := by
  have hsum : ∑ l, |(S.priceStep r v j).2 l| =
      (∑ l, |v l|) - |v j| + |S.predict r v j| := by
    simp only [priceStep]
    have h1 := Finset.add_sum_erase (s := univ)
      (f := fun l => |Function.update v j (S.predict r v j) l|) (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase (s := univ)
      (f := fun l => |v l|) (Finset.mem_univ j)
    have hrest : ∑ l ∈ univ.erase j, |Function.update v j (S.predict r v j) l| =
        ∑ l ∈ univ.erase j, |v l| := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [← h1, Function.update_self, hrest]
    linarith
  have hpred := S.abs_predict_le r v j
  have hsplit : |v j| ≤ ∑ l, |v l| :=
    Finset.single_le_sum (f := fun l => |v l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j)
  have hpred' : |S.predict r v j| ≤ 2 + 2 * |v j| := by
    have ha : 2 * S.aCoef v j = 2 + 2 * |v j| := by
      unfold aCoef
      ring
    linarith
  have hS0 : 0 ≤ ∑ l, |v l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  rw [hsum]
  linarith

private lemma block_norm_step {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    {resp : Fin S.q → Fin S.N → ℝ} (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    (i : Fin S.q) :
    (∑ c, |(S.blockStep r v i (resp i)).1 c|) +
      (∑ j, |(S.blockStep r v i (resp i)).2 j|) ≤
      6 * ((S.N : ℝ) + ∑ c, |r c|) + 3 * (∑ j, |v j|) / 2 + (S.p : ℝ) / 2 := by
  set r' := resp i with hr'def
  set R := S.blockRate r v i with hRdef
  have hres := S.response_small hr (hresp i)
  rcases hresp i with ⟨hr', hoff, heq⟩
  -- bound on the primal block away from the block
  have hr'_sum : ∑ c, |r' c| ≤ 6 * ((S.N : ℝ) + ∑ c, |r c|) := by
    have hsplit : ∑ c, |r' c| =
        (∑ c with S.blk c ≠ i, |r' c|) + ∑ c with S.blk c = i, |r' c| := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : S.blk c = i <;> simp [hc]
    have hoffsum : ∑ c with S.blk c ≠ i, |r' c| = ∑ c with S.blk c ≠ i, |r c| := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [hr'def]
      exact congrArg abs (hoff c (Finset.mem_filter.mp hc).2)
    have hne_sub : ∑ c with S.blk c ≠ i, |r c| ≤ ∑ c, |r c| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Finset.mem_univ c
      · intro c _ _; exact abs_nonneg _
    have hblockle : ∑ c with S.blk c = i, |r' c| ≤ 5 * S.bCoef r i := hres.1
    have hbN : S.bCoef r i ≤ (S.N : ℝ) + ∑ c, |r c| := by
      unfold bCoef
      have hcard : ((univ.filter fun c => S.blk c = i).card : ℝ) ≤ (S.N : ℝ) := by
        have hnat : (univ.filter fun c => S.blk c = i).card ≤ S.N := by
          simpa using Finset.card_le_univ (univ.filter fun c => S.blk c = i)
        exact_mod_cast hnat
      have hsub : ∑ c with S.blk c = i, |r c| ≤ ∑ c, |r c| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro c _; exact Finset.mem_univ c
        · intro c _ _; exact abs_nonneg _
      linarith
    have h5 : 5 * S.bCoef r i ≤ 5 * ((S.N : ℝ) + ∑ c, |r c|) :=
      mul_le_mul_of_nonneg_left hbN (by norm_num)
    have h0N : 0 ≤ (S.N : ℝ) := Nat.cast_nonneg _
    have h0r : 0 ≤ ∑ c, |r c| := Finset.sum_nonneg fun c _ => abs_nonneg _
    rw [hsplit, hoffsum]
    linarith
  -- bound on price correction vector
  set Y : ℝ := Real.sqrt (∑ c, (r' c - r c) ^ 2) with hYdef
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hYle : Y ≤ 6 * S.bCoef r i := hres.2
  have hΔle : ∀ c, |r' c - r c| ≤ Y := by
    intro c
    have hsq : (r' c - r c) ^ 2 ≤ ∑ d, (r' d - r d) ^ 2 :=
      Finset.single_le_sum (f := fun d => (r' d - r d) ^ 2) (fun d _ => sq_nonneg _)
        (Finset.mem_univ c)
    dsimp [Y]
    apply Real.le_sqrt_of_sq_le
    simpa [sq_abs] using hsq
  have hl_bound : ∀ j, |-(∑ c, S.M c j * (r' c - r c)) / R| ≤ (1 / 4 : ℝ) := by
    intro j
    by_cases hne : (univ.filter fun c => S.blk c = i).Nonempty
    · have hRge : 200 * S.bCoef r i ≤ R := S.blockRate_ge_b r v i hne
      have hcardpos : 1 ≤ (univ.filter fun c => S.blk c = i).card :=
        Finset.card_pos.mpr hne
      have hcardR : (1 : ℝ) ≤ ((univ.filter fun c => S.blk c = i).card : ℝ) := by
        exact_mod_cast hcardpos
      have hb1 : 1 ≤ S.bCoef r i := by
        unfold bCoef
        have hsum : 0 ≤ ∑ c with S.blk c = i, |r c| :=
          Finset.sum_nonneg fun c _ => abs_nonneg _
        linarith
      have hRpos : 0 < R := by linarith
      have hnum : |∑ c, S.M c j * (r' c - r c)| ≤ 6 * S.bCoef r i := by
        calc
          |∑ c, S.M c j * (r' c - r c)|
              ≤ ∑ c, |S.M c j * (r' c - r c)| :=
                Finset.abs_sum_le_sum_abs (fun c => S.M c j * (r' c - r c)) univ
          _ = ∑ c, |S.M c j| * |r' c - r c| := by
                apply Finset.sum_congr rfl
                intro c _
                exact abs_mul _ _
          _ ≤ ∑ c, |S.M c j| * Y := by
                apply Finset.sum_le_sum
                intro c _
                exact mul_le_mul_of_nonneg_left (hΔle c) (abs_nonneg _)
          _ = (∑ c, |S.M c j|) * Y := by rw [Finset.sum_mul]
          _ ≤ 1 * Y := by
                apply mul_le_mul_of_nonneg_right (S.col_sum j) hY0
          _ ≤ 6 * S.bCoef r i := by linarith
      rw [abs_div, abs_neg, abs_of_pos hRpos, div_le_iff₀ hRpos]
      linarith
    · have hempty : ∀ c, S.blk c ≠ i := by
        intro c hc
        exact hne ⟨c, by simp [hc]⟩
      have hnum0 : (∑ c, S.M c j * (r' c - r c)) = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        rw [hr'def, hoff c (hempty c)]
        ring
      rw [hnum0]
      norm_num
  have hv'_sum : ∑ j, |(S.blockStep r v i r').2 j| ≤
      (3 / 2 : ℝ) * (∑ j, |v j|) + (S.p : ℝ) / 2 := by
    have hpoint : ∀ j, |(S.blockStep r v i r').2 j| ≤
        |v j| + 2 * S.aCoef v j * (1 / 4 : ℝ) := by
      intro j
      have harg : (S.blockStep r v i r').2 j =
          Hinv (H (v j) + (-(∑ c, S.M c j * (r' c - r c)) / R)) := by
        unfold blockStep
        simp only
        rw [← hRdef, sub_eq_add_neg, neg_div]
      have hpert := Hinv_perturb (v j) (-(∑ c, S.M c j * (r' c - r c)) / R)
        (hl_bound j)
      have hsub : |(S.blockStep r v i r').2 j - v j| ≤
          2 * S.aCoef v j * (1 / 4 : ℝ) := by
        rw [harg]
        have h1 := hpert
        have h2 : (1 : ℝ) + |v j| = S.aCoef v j := by unfold aCoef; ring
        have hcoef : 0 ≤ 2 * (1 + |v j|) := by
          have := abs_nonneg (v j)
          linarith
        have hmul := mul_le_mul_of_nonneg_left (hl_bound j) hcoef
        calc
          |Hinv (H (v j) + (-(∑ c, S.M c j * (r' c - r c)) / R)) - v j|
              ≤ 2 * (1 + |v j|) * |-(∑ c, S.M c j * (r' c - r c)) / R| := hpert
          _ ≤ 2 * (1 + |v j|) * (1 / 4) := hmul
          _ = 2 * S.aCoef v j * (1 / 4) := by rw [h2]
      have htri : |(S.blockStep r v i r').2 j| ≤
          |v j| + |(S.blockStep r v i r').2 j - v j| := by
        have h := abs_add_le (v j) ((S.blockStep r v i r').2 j - v j)
        have heq : v j + ((S.blockStep r v i r').2 j - v j) = (S.blockStep r v i r').2 j := by ring
        rw [heq] at h
        exact h
      linarith
    calc
      ∑ j, |(S.blockStep r v i r').2 j|
          ≤ ∑ j, (|v j| + 2 * S.aCoef v j * (1 / 4 : ℝ)) :=
            Finset.sum_le_sum fun j _ => hpoint j
      _ = (∑ j, |v j|) + (1 / 2 : ℝ) * ∑ j, S.aCoef v j := by
            rw [Finset.sum_add_distrib]
            have : ∑ j, 2 * S.aCoef v j * (1 / 4 : ℝ) =
                (1 / 2 : ℝ) * ∑ j, S.aCoef v j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
            rw [this]
      _ = (∑ j, |v j|) + (1 / 2 : ℝ) * ((S.p : ℝ) + ∑ j, |v j|) := by
            rw [S.sum_aCoef_b v]
      _ = (3 / 2 : ℝ) * (∑ j, |v j|) + (S.p : ℝ) / 2 := by ring
  have hprimal : (∑ c, |(S.blockStep r v i r').1 c|) = ∑ c, |r' c| := rfl
  rw [hprimal]
  linarith

/-- Any option keeps the norms within a constant factor. -/
theorem norm_after_option {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    (resp : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    (k : Fin (S.p + S.q)) :
    (∑ c, |(S.optStep resp r v k).1 c|) + (∑ j, |(S.optStep resp r v k).2 j|) ≤
      7 * (S.N + S.p + ∑ c, |r c| + ∑ j, |v j|) := by
  refine Fin.addCases (motive := fun k =>
      (∑ c, |(S.optStep resp r v k).1 c|) + (∑ j, |(S.optStep resp r v k).2 j|) ≤
        7 * (S.N + S.p + ∑ c, |r c| + ∑ j, |v j|)) ?_ ?_ k
  · intro j
    simp only [optStep, Fin.addCases_left, priceStep]
    have hp := S.price_norm_step r v j
    simp only [priceStep] at hp
    have h0N : 0 ≤ (S.N : ℝ) := Nat.cast_nonneg _
    have h0p : 0 ≤ (S.p : ℝ) := Nat.cast_nonneg _
    have hp1 : (1 : ℝ) ≤ (S.p : ℝ) := by
      have hlt : j.val < S.p := j.isLt
      have hp0 : 0 < S.p := by omega
      exact_mod_cast hp0
    have h0r : 0 ≤ ∑ c, |r c| := Finset.sum_nonneg fun c _ => abs_nonneg _
    have h0v : 0 ≤ ∑ l, |v l| := Finset.sum_nonneg fun l _ => abs_nonneg _
    linarith
  · intro i
    simp only [optStep, Fin.addCases_right]
    have hb := S.block_norm_step hr hresp i
    have h0N : 0 ≤ (S.N : ℝ) := Nat.cast_nonneg _
    have h0p : 0 ≤ (S.p : ℝ) := Nat.cast_nonneg _
    have h0r : 0 ≤ ∑ c, |r c| := Finset.sum_nonneg fun c _ => abs_nonneg _
    have h0v : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith

end BlockFlow.Rbcd.SaddleSystem

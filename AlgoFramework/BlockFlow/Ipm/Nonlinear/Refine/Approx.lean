import BlockFlow.Ipm.Nonlinear.Refine.Region
import BlockFlow.Rbcd.General.Helpers

/-!
# Converting inexact block equations to the retry region

Paper §5.2. A small residual in each block equation gives one-norm
response error proportional to the block dimension and the common
primal magnitude. The corrected prices are also bounded.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow BlockFlow.Rbcd SaddleSystem Finset

-- Sketch: Cauchy–Schwarz converts the Euclidean error bound of the
-- monotone block equation to one-norm, introducing the second sqrt(dim).
theorem approx_close_one {S : SaddleSystem} {r v} {i : Fin S.q} {ω M : ℝ}
    {ra re : Fin S.N → ℝ} (hω : 0 ≤ ω) (hM : 0 ≤ M)
    (ha : S.IsApproxBlockResponse r v i ω ra) (he : S.IsBlockResponse r v i re)
    (hba : ∀ c, S.blk c = i → |ra c| ≤ M) (hbe : ∀ c, S.blk c = i → |re c| ≤ M) :
    ∑ c with S.blk c = i, |ra c - re c| ≤ (1 + M) * S.blockDim i * ω := by
  have hc := S.approx_close hω hM ha he hba hbe
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt
    (s := univ.filter fun c => S.blk c = i) (f := fun c => |ra c - re c|) (g := fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  change _ ≤ _ * Real.sqrt (S.blockDim i) at hcs
  calc
    _ ≤ _ := hcs
    _ ≤ ((1 + M) * Real.sqrt (S.blockDim i) * ω) * Real.sqrt (S.blockDim i) :=
      mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show (1 + M) * Real.sqrt (S.blockDim i) * ω * Real.sqrt (S.blockDim i) =
        (1 + M) * (Real.sqrt (S.blockDim i))^2 * ω by ring]
      rw [Real.sq_sqrt (by positivity)]

-- Sketch: If the block is nonempty, its cardinality term alone supplies
-- rate ≥ 200. For an empty block the two responses coincide everywhere.
private theorem blockRate_ge {S : SaddleSystem} {r v} {i : Fin S.q}
    (hne : (univ.filter fun c => S.blk c = i).Nonempty) : 200 ≤ S.blockRate r v i := by
  have hcard : (1 : ℝ) ≤ ((univ.filter fun c => S.blk c = i).card : ℝ) := by
    exact_mod_cast card_pos.mpr hne
  have hb : 1 ≤ S.bCoef r i := by
    unfold bCoef
    exact le_trans hcard (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
  have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
    sum_nonneg fun j _ => mul_nonneg (mBlock_nonneg_gen S i j) (aCoef_nonneg_gen S v j)
  unfold blockRate
  linarith

-- Sketch: The column has mass ≤ 1. Each coordinate of the response
-- difference is at most one, so the price exponent changes by ≤ 1/200.
theorem approx_price_bound {S : SaddleSystem} {r v} {i : Fin S.q} {ω M : ℝ}
    {ra re : Fin S.N → ℝ}
    (ha : S.IsApproxBlockResponse r v i ω ra) (he : S.IsBlockResponse r v i re)
    (hclose : ∑ c with S.blk c = i, |ra c - re c| ≤ 1)
    (hbe : ∀ j, |(S.blockStep r v i re).2 j| ≤ M)
    (j : Fin S.p) : |(S.blockStep r v i ra).2 j| ≤ 2 * (1 + M) := by
  classical
  by_cases hne : (univ.filter fun c => S.blk c = i).Nonempty
  · have hR := blockRate_ge (r := r) (v := v) hne
    have hRpos : 0 < S.blockRate r v i := by linarith
    have hd : ∀ c, |ra c - re c| ≤ 1 := by
      intro c
      by_cases hc : S.blk c = i
      · exact (single_le_sum (f := fun c => |ra c - re c|)
          (fun _ _ => abs_nonneg _) (mem_filter.mpr ⟨mem_univ _,hc⟩)).trans hclose
      · rw [ha.2.1 c hc, he.2.1 c hc, sub_self, abs_zero]
        norm_num
    let l := -(∑ c, S.M c j * (ra c - re c)) / S.blockRate r v i
    have hl : |l| ≤ 1 / 4 := by
      dsimp [l]
      rw [abs_div, abs_neg, abs_of_pos hRpos, div_le_iff₀ hRpos]
      have hsum : |∑ c, S.M c j * (ra c - re c)| ≤ 1 := calc
        _ ≤ ∑ c, |S.M c j * (ra c - re c)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ c, |S.M c j| := sum_le_sum fun c _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hd c)
        _ ≤ 1 := S.col_sum j
      linarith
    let ve := (S.blockStep r v i re).2 j
    let va := (S.blockStep r v i ra).2 j
    have hEq : va = Hinv (H ve + l) := by
      dsimp [va, ve, blockStep, l]
      rw [H_Hinv]
      congr 1
      have hsum : (∑ c, S.M c j * (ra c - r c)) =
          (∑ c, S.M c j * (re c - r c)) + ∑ c, S.M c j * (ra c - re c) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro c _
        ring
      rw [hsum]
      ring
    have hdiff : |va - ve| ≤ 2 * (1 + |ve|) * |l| := by
      rw [hEq]
      exact Hinv_perturb ve l hl
    have hsmall : |va - ve| ≤ 1 + |ve| := calc
      _ ≤ _ := hdiff
      _ ≤ 2 * (1 + |ve|) * (1 / 4) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := by linarith [abs_nonneg ve]
    have hva : |va| ≤ |va - ve| + |ve| := by
      simpa using abs_add_le (va - ve) ve
    change |va| ≤ _
    linarith [hbe j]
  · have hEq : ra = re := by
      funext c
      have hc : S.blk c ≠ i := fun hc => hne ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
      rw [ha.2.1 c hc, he.2.1 c hc]
    rw [hEq]
    linarith [hbe j, abs_nonneg ((S.blockStep r v i re).2 j)]

/-- A certified local numerical response supplies the entire retry region.
The certificate controls the block residual and its coordinates.
The exact response and induced price bounds follow mathematically. -/
-- Sketch: Apply the exact one-step magnitude bound, then convert the
-- residual to block one-norm error and bound each corrected price.
theorem Region.of_approx {S : SaddleSystem} {rs : Fin S.N → ℝ}
    {resp approx : Response S} {Bcut M Y ε LF radius ω k : ℝ}
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    (hBY : Bcut ≤ Y) (hM : 0 ≤ M) (hMY : 2 * (1 + M) ≤ Y)
    (hbound : 7 * (S.N + S.p + Bcut) ≤ M)
    (hk : ∀ i, (S.blockDim i : ℝ) ≤ k)
    (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (htol : (1 + M) * k * ω ≤ ε)
    (hLF : 0 ≤ LF) (hradius : 0 < radius)
    (ha : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i,
      S.IsApproxBlockResponse r v i ω (approx r v i) ∧ ∀ c, |approx r v i c| ≤ M)
    (hlip : ∀ r, S.Dom r → (∀ c, |r c - rs c| ≤ radius) →
      ∀ δ', (∀ c, |r c - rs c| ≤ δ') → ∀ c, |S.F r c - S.F rs c| ≤ LF * δ') :
    Region S rs resp approx Bcut Y ε LF radius := by
  have hclose : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut → ∀ i,
      ∑ c with S.blk c = i, |approx r v i c - resp r v i c| ≤ ε := by
    intro r v hr hreg i
    obtain ⟨ha', hb⟩ := ha r v hr hreg i
    obtain ⟨he, _⟩ := exact_response_bound hresp hr hreg hbound i
    calc
      _ ≤ (1 + M) * S.blockDim i * ω :=
        approx_close_one hω hM ha' (hresp r v hr i) (fun c _ => hb c) (fun c _ => he c)
      _ ≤ (1 + M) * k * ω :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk i) (by positivity)) hω
      _ ≤ ε := htol
  refine ⟨hBY, hradius, hLF, ?_, ?_, ?_, hclose, hlip⟩
  · exact fun r v hr hreg i => (ha r v hr hreg i).1.1
  · exact fun r v hr hreg i => (ha r v hr hreg i).1.2.1
  · intro r v hr hreg i c
    obtain ⟨he, hj⟩ := exact_response_bound hresp hr hreg hbound i
    obtain ⟨ha', hab⟩ := ha r v hr hreg i
    have hM' : M ≤ Y := by linarith
    exact ⟨(he c).trans hM', (hab c).trans hM', fun j => ⟨(hj j).trans hM',
      (approx_price_bound ha' (hresp r v hr i) ((hclose r v hr hreg i).trans hε1) hj j).trans hMY⟩⟩

end BlockFlow.Ipm.Nonlinear.Refine

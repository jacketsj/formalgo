import BlockFlow.Rbcd.Scalar.Caps
import BlockFlow.Rbcd.Bounds

/-!
# Response, closeness, and resulting price bounds

Paper §5.2. The exact block step is bounded by the general one-step norm
estimate. The approximate response lies in its searched bracket, so the
one-dimensional inexactness result bounds its coordinate error. Comparing
price exponents with the exact updated prices gives a uniform magnitude
bound independent of the chosen bisection accuracy.
-/

namespace BlockFlow.Rbcd.ScalarData

open BlockFlow BlockFlow.Impl SaddleSystem Finset

variable {S : SaddleSystem} (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}

/-- The common magnitude bound for the attempt region and both types of
updated coordinates and prices. This is independent of `ε`. -/
noncomputable def priceBound (Bcut : ℝ) : ℝ := 2 * (1 + a.responseBound Bcut)

theorem responseBound_le_priceBound (Bcut : ℝ) :
    a.responseBound Bcut ≤ a.priceBound Bcut := by
  unfold priceBound
  linarith [a.responseBound_nonneg Bcut]

/-- The exact option's norm yields bounds on both types of coordinates. -/
theorem exact_norm {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} {Bcut : ℝ}
    (hr : S.Dom r) (hreg : (∑ c, |r c|) + ∑ j, |v j| < Bcut)
    (resp : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    (i : Fin S.q) : (∀ c, |resp i c| ≤ a.responseBound Bcut) ∧
      ∀ j, |(S.blockStep r v i (resp i)).2 j| ≤ a.responseBound Bcut := by
  have hn := S.norm_after_option hr resp hresp (Fin.natAdd S.p i)
  simp only [optStep, Fin.addCases_right] at hn
  change (∑ c, |resp i c|) + ∑ j, |(S.blockStep r v i (resp i)).2 j| ≤ _ at hn
  have hM : 7 * (S.N + S.p + Bcut) ≤ a.responseBound Bcut :=
    (le_max_left _ _).trans (le_max_right _ _)
  have htotal : (∑ c, |resp i c|) + ∑ j, |(S.blockStep r v i (resp i)).2 j| ≤
      a.responseBound Bcut := by linarith
  constructor
  · intro c
    have hc := single_le_sum (f := fun c => |resp i c|) (fun _ _ => abs_nonneg _) (mem_univ c)
    linarith [sum_nonneg (s := univ) (f := fun j => |(S.blockStep r v i (resp i)).2 j|)
      (fun _ _ => abs_nonneg _)]
  · intro j
    have hj := single_le_sum (f := fun j => |(S.blockStep r v i (resp i)).2 j|)
      (fun _ _ => abs_nonneg _) (mem_univ j)
    linarith [sum_nonneg (s := univ) (f := fun c => |resp i c|) (fun _ _ => abs_nonneg _)]

/-- In dimension one `approx_close` is a bound on the absolute coordinate
error. The root tolerance makes this at most both `ε` and one. -/
theorem close_coord (hd : d.Rep S) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {i : Fin S.q} {Bcut ε : ℝ} (hε : 0 < ε) {re ra : Fin S.N → ℝ}
    (he : S.IsBlockResponse r v i re)
    (ha : S.IsApproxBlockResponse r v i (a.rootError Bcut ε) ra)
    (hbe : ∀ c, |re c| ≤ a.responseBound Bcut) (hba : ∀ c, |ra c| ≤ a.responseBound Bcut) :
    |ra (d.coord i) - re (d.coord i)| ≤ min ε 1 := by
  have hclose := S.approx_close (a.rootError_pos Bcut hε).le (a.responseBound_nonneg Bcut)
    ha he (fun c _ => hba c) (fun c _ => hbe c)
  unfold blockDim at hclose
  rw [rep_blk_filter_eq_singleton S d hd i, sum_singleton, card_singleton,
    Nat.cast_one, Real.sqrt_one, mul_one, Real.sqrt_sq_eq_abs] at hclose
  have hM : 0 < 1 + a.responseBound Bcut := by linarith [a.responseBound_nonneg Bcut]
  calc _ ≤ (1 + a.responseBound Bcut) * a.rootError Bcut ε := hclose
    _ = min ε 1 := by unfold rootError; field_simp [hM.ne']

/-- Compare approximate and exact price exponents. Off-block differences
vanish and the column sum bounds the remaining coefficient by one. -/
theorem price_perturb (hd : d.Rep S) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {i : Fin S.q} {re ra : Fin S.N → ℝ} (he : S.IsBlockResponse r v i re)
    {ω : ℝ} (ha : S.IsApproxBlockResponse r v i ω ra)
    (hclose : |ra (d.coord i) - re (d.coord i)| ≤ 1) (j : Fin S.p) :
    let l := -(∑ c, S.M c j * (ra c - re c)) / S.blockRate r v i
    |l| ≤ 1 / 4 ∧ (S.blockStep r v i ra).2 j = Hinv (H ((S.blockStep r v i re).2 j) + l) := by
  intro l
  let c := d.coord i
  let R := S.blockRate r v i
  have hR200 : 200 ≤ R := (rate_lower hd r v i).1
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) hR200
  have hsum : (∑ d', S.M d' j * (ra d' - re d')) = S.M c j * (ra c - re c) := by
    rw [sum_eq_single c]
    · intro d' _ hne
      have hoff : S.blk d' ≠ i := by
        intro hb
        have hsingle := hsingle_coord S d hd i d' (hb.trans (hd.1 i).symm)
        exact hne hsingle
      rw [ha.2.1 d' hoff, he.2.1 d' hoff, sub_self, mul_zero]
    · simp
  have hMc : |S.M c j| ≤ 1 :=
    (single_le_sum (f := fun d' => |S.M d' j|) (fun _ _ => abs_nonneg _) (mem_univ c)).trans
      (S.col_sum j)
  have hl : |l| ≤ 1 / 4 := by
    change |-(∑ d', S.M d' j * (ra d' - re d')) / R| ≤ _
    rw [hsum, abs_div, abs_neg, abs_mul, abs_of_pos hR, div_le_iff₀ hR]
    have hm : |S.M c j| * |ra c - re c| ≤ 1 * 1 :=
      mul_le_mul hMc hclose (abs_nonneg _) (by norm_num)
    linarith
  refine ⟨hl, ?_⟩
  unfold blockStep
  rw [H_Hinv]
  change Hinv (H (v j) - (∑ c, S.M c j * (ra c - r c)) / R) =
    Hinv (H (v j) - (∑ c, S.M c j * (re c - r c)) / R + l)
  congr 1
  change H (v j) - (∑ c, S.M c j * (ra c - r c)) / R =
    H (v j) - (∑ c, S.M c j * (re c - r c)) / R +
      (-(∑ c, S.M c j * (ra c - re c)) / R)
  have hs : (∑ c, S.M c j * (ra c - r c)) =
      (∑ c, S.M c j * (re c - r c)) + ∑ c, S.M c j * (ra c - re c) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    ring
  rw [hs]
  ring

/-- The approximate price update stays within the common magnitude bound. -/
theorem approx_price_bound (hd : d.Rep S) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {i : Fin S.q} {Bcut ω : ℝ} {re ra : Fin S.N → ℝ}
    (he : S.IsBlockResponse r v i re) (ha : S.IsApproxBlockResponse r v i ω ra)
    (hclose : |ra (d.coord i) - re (d.coord i)| ≤ 1)
    (hbe : ∀ j, |(S.blockStep r v i re).2 j| ≤ a.responseBound Bcut) (j : Fin S.p) :
    |(S.blockStep r v i ra).2 j| ≤ a.priceBound Bcut := by
  let l := -(∑ c, S.M c j * (ra c - re c)) / S.blockRate r v i
  let ve := (S.blockStep r v i re).2 j
  let va := (S.blockStep r v i ra).2 j
  have hp := price_perturb hd he ha hclose j
  dsimp only at hp
  have hEq : va = Hinv (H ve + l) := hp.2
  have hdiff : |va - ve| ≤ 2 * (1 + |ve|) * |l| := by
    rw [hEq]
    exact Hinv_perturb ve l hp.1
  have hsmall : |va - ve| ≤ 1 + |ve| := by
    calc _ ≤ 2 * (1 + |ve|) * |l| := hdiff
      _ ≤ 2 * (1 + |ve|) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hp.1 (by positivity)
      _ ≤ _ := by linarith [abs_nonneg ve]
  have hva : |va| ≤ |va - ve| + |ve| := by
    simpa using abs_add_le (va - ve) ve
  change |va| ≤ a.priceBound Bcut
  unfold priceBound
  linarith [hbe j]

end BlockFlow.Rbcd.ScalarData

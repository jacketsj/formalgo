import BlockFlow.Ipm.Balance
import BlockFlow.Ipm.MoveSize
import BlockFlow.Gen.ForestRouting

/-!
# A3e1: from a near-center point to an exactly balanced flow (task A3e1; part of C-A3)

Paper §6 "Precision" and "Exact balance". `J ≤ ξ²` puts every coordinate within `3ξ` of the
center (relative). Blend `f̃_e = cap_e f_e/(f_e + s_e)` (`blend_close`), route the balance
residual on a maximum spanning forest for the weights `min(f_e, s_e)` (`exact_balance`): the
result is exactly balanced, within `6(1+m)ξ·min(f_e,s_e)` of the center flow, strictly inside
`(0, cap)`.

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Exit

open BlockFlow BlockFlow.Gen.ForestRouting

variable {I : BlockInstance}

private lemma a3e1_one_le_mult (I : BlockInstance) (i : I.Coord) : 1 ≤ I.mult i := by
  rcases i with e | e | j
  · simp [BlockInstance.mult]
  · simp [BlockInstance.mult]
  · simp only [BlockInstance.mult]
    unfold BlockInstance.groupSize
    rcases I.group_nonempty j with ⟨e, he⟩
    have hmem : e ∈ Finset.univ.filter (fun e : Fin I.m => I.group e = j) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ e, he⟩
    have hpos : 0 < (Finset.univ.filter (fun e : Fin I.m => I.group e = j)).card :=
      Finset.card_pos.mpr ⟨e, hmem⟩
    have h1 : 1 ≤ (Finset.univ.filter (fun e : Fin I.m => I.group e = j)).card :=
      Nat.succ_le_of_lt hpos
    exact_mod_cast h1

private lemma a3e1_scalar_close {t ξ : ℝ} (ht : 0 < t) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 10)
    (hj : Gen.Barrier.j t ≤ ξ ^ 2) :
    |t - 1| ≤ 3 * ξ ∧ |t - 1| ≤ 3 * ξ * t := by
  have hsq : (t - 1) ^ 2 ≤ ξ ^ 2 * t := by
    have hj' := hj
    rw [Gen.Barrier.j_eq_sq_div (ne_of_gt ht)] at hj'
    exact (div_le_iff₀ ht).mp hj'
  have ht_lo : (1 / 4 : ℝ) ≤ t := by
    by_contra h
    have hlt : t < 1 / 4 := lt_of_not_ge h
    have hsqlo : (9 / 16 : ℝ) ≤ (t - 1) ^ 2 := by
      nlinarith [sq_nonneg (t - 1 / 4)]
    have hR : ξ ^ 2 * t ≤ 1 / 400 := by
      have hξ2 : ξ ^ 2 ≤ 1 / 100 := by nlinarith [hξ0, hξ]
      have htpos : 0 < t := ht
      nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hlt) (sq_nonneg ξ), hξ2, htpos]
    nlinarith [hsq, hsqlo, hR]
  have ht_hi : t ≤ 4 := by
    by_contra h
    have hgt : 4 < t := lt_of_not_ge h
    have hj' := hj
    unfold Gen.Barrier.j at hj'
    have hinv : 0 < t⁻¹ := inv_pos.mpr ht
    have hξ2 : ξ ^ 2 ≤ 1 / 100 := by nlinarith [hξ0, hξ]
    nlinarith [hj', hinv, hgt, hξ2]
  have hsq9 : (t - 1) ^ 2 ≤ (3 * ξ) ^ 2 := by
    have h1 : ξ ^ 2 * t ≤ ξ ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left ht_hi (sq_nonneg ξ)
    nlinarith [hsq, h1]
  have h1 : |t - 1| ≤ 3 * ξ :=
    abs_le_of_sq_le_sq hsq9 (by positivity)
  have h9t : 1 ≤ 9 * t := by linarith
  have hsq2 : (t - 1) ^ 2 ≤ (3 * ξ * t) ^ 2 := by
    have hcoef : 0 ≤ ξ ^ 2 * t := mul_nonneg (sq_nonneg ξ) (le_of_lt ht)
    have hm := mul_le_mul_of_nonneg_left h9t hcoef
    have heq : ξ ^ 2 * t * (9 * t) = (3 * ξ * t) ^ 2 := by ring
    rw [heq] at hm
    nlinarith [hsq, hm]
  have h2 : |t - 1| ≤ 3 * ξ * t :=
    abs_le_of_sq_le_sq hsq2 (by positivity)
  exact ⟨h1, h2⟩

-- Sketch: barrierPart ≤ J (`MoveSize.barrierPart_le_J_curv`); each term mult_i·j(X_i/Xs_i) ≤ ξ²
-- with mult ≥ 1 and j(t) = (t−1)²/t; for ξ ≤ 1/10 this gives |t − 1| ≤ 2ξ·max(1,√t) ≤ 3ξ·min-ish:
-- both |X − Xs| ≤ 3ξ X and |X − Xs| ≤ 3ξ Xs.
theorem close_of_J {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs) (hX : I.Pos X)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 10)
    (hJ : I.Jmeas (Gen.Curvature.costGrad I.totalCost) st Xs X ≤ ξ ^ 2) :
    ∀ i, |X i - Xs i| ≤ 3 * ξ * X i ∧ |X i - Xs i| ≤ 3 * ξ * Xs i := by
  intro i
  have hbar_le : BlockFlow.Ipm.Progress.barrierPart I Xs X ≤ ξ ^ 2 :=
    le_trans (BlockFlow.Ipm.MoveSize.barrierPart_le_J_curv hcurv st hτ hXs hX) hJ
  have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset I.Coord),
      0 ≤ I.mult k * Gen.Barrier.j (X k / Xs k) := by
    intro k _
    exact mul_nonneg (le_of_lt (I.mult_pos k))
      (Gen.Barrier.j_nonneg (div_pos (hX k) (hXs k)))
  have hterm_le : I.mult i * Gen.Barrier.j (X i / Xs i) ≤ ξ ^ 2 := by
    have := Finset.single_le_sum hterm_nonneg (Finset.mem_univ i)
    simpa [BlockFlow.Ipm.Progress.barrierPart] using le_trans this hbar_le
  have hj_le : Gen.Barrier.j (X i / Xs i) ≤ ξ ^ 2 := by
    have h1 := a3e1_one_le_mult I i
    have hjnonneg := Gen.Barrier.j_nonneg (div_pos (hX i) (hXs i))
    have hle : Gen.Barrier.j (X i / Xs i) ≤ I.mult i * Gen.Barrier.j (X i / Xs i) :=
      le_mul_of_one_le_left hjnonneg h1
    exact le_trans hle hterm_le
  have hsc := a3e1_scalar_close (div_pos (hX i) (hXs i)) hξ0 hξ hj_le
  have hXi : 0 < X i := hX i
  have hXsi : 0 < Xs i := hXs i
  have hdiff : X i - Xs i = Xs i * (X i / Xs i - 1) := by
    field_simp [ne_of_gt hXsi]
  constructor
  · have habs : |X i - Xs i| = Xs i * |X i / Xs i - 1| := by
      rw [hdiff, abs_mul, abs_of_pos hXsi]
    rw [habs]
    have hle := mul_le_mul_of_nonneg_left hsc.2 (le_of_lt hXsi)
    have hXeq : Xs i * (3 * ξ * (X i / Xs i)) = 3 * ξ * X i := by
      field_simp [ne_of_gt hXsi]
    linarith
  · have habs : |X i - Xs i| = Xs i * |X i / Xs i - 1| := by
      rw [hdiff, abs_mul, abs_of_pos hXsi]
    rw [habs]
    have hle := mul_le_mul_of_nonneg_left hsc.1 (le_of_lt hXsi)
    linarith

/-- The blended flow `f̃_e = cap_e f_e / (f_e + s_e)`. -/
noncomputable def blend (X : I.Coord → ℝ) (e : Fin I.m) : ℝ :=
  I.cap e * I.flowOf X e / (I.flowOf X e + I.slackOf X e)

-- Sketch: the residual demand is inflow(f* − f̃) (Xs on the slice), so it sums to zero on every
-- component (`zeroSumPerComponent_iff_exists_inflow`); `exists_unique_routes`.
theorem exit_route_exists {Xs X : I.Coord → ℝ} (hslice : I.OnSlice Xs) (F : Finset (Fin I.m))
    (hF : MaxSpanningForest I.G (fun e => min (I.flowOf X e) (I.slackOf X e)) F) :
    ∃ x : Fin I.m → ℝ,
      Routes I.G F (fun v => I.shiftedDemand v - I.G.inflow (blend X) v) x := by
  let d : Fin I.n → ℝ := fun v => I.shiftedDemand v - I.G.inflow (blend X) v
  have hflow : I.G.inflow (fun e => I.flowOf Xs e - blend X e) = d := by
    have hfun : (fun e => I.flowOf Xs e - blend X e) =
        I.flowOf Xs + (-1 : ℝ) • blend X := by
      funext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    funext v
    rw [I.G.inflow_add, I.G.inflow_smul]
    have hbal : I.G.inflow (I.flowOf Xs) v = I.shiftedDemand v := by
      have h := hslice (.inl v)
      simpa [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf] using h
    change I.G.inflow (I.flowOf Xs) v + (-1 : ℝ) * I.G.inflow (blend X) v =
      I.shiftedDemand v - I.G.inflow (blend X) v
    rw [hbal]
    ring
  have hd : ZeroSumPerComponent I.G d :=
    (zeroSumPerComponent_iff_exists_inflow I.G d).mpr
      ⟨fun e => I.flowOf Xs e - blend X e, hflow⟩
  obtain ⟨x, hx, _⟩ := exists_unique_routes I.G hF.1 hF.2.1 hd
  exact ⟨x, hx⟩

-- Sketch: `blend_close` (u = cap, f* + s* = cap on the slice) gives |f̃ − f*| ≤ 6ξ min(f, s);
-- `exact_balance` with ρ = 6ξ, w = min(f, s) ≥ 0 gives exact balance and
-- |f̃ + x − f*| ≤ (1+m)·6ξ·min(f, s); min(f, s) ≤ (1+3ξ) min(f*, s*) and 6(1+m)ξ(1+3ξ) < 1 give
-- 0 < f̂ < cap = f* + s*.
theorem exit_balance {Xs X : I.Coord → ℝ} (hslice : I.OnSlice Xs) (hXs : I.Pos Xs) (hX : I.Pos X)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / (100 * ((I.m : ℝ) + 1)))
    (hclose : ∀ i, |X i - Xs i| ≤ 3 * ξ * X i ∧ |X i - Xs i| ≤ 3 * ξ * Xs i)
    (F : Finset (Fin I.m))
    (hF : MaxSpanningForest I.G (fun e => min (I.flowOf X e) (I.slackOf X e)) F)
    (x : Fin I.m → ℝ)
    (hx : Routes I.G F (fun v => I.shiftedDemand v - I.G.inflow (blend X) v) x) :
    (∀ v, I.G.inflow (fun e => blend X e + x e) v = I.shiftedDemand v) ∧
      (∀ e, |blend X e + x e - I.flowOf Xs e| ≤
        6 * ((I.m : ℝ) + 1) * ξ * min (I.flowOf X e) (I.slackOf X e)) ∧
      (∀ e, 0 < blend X e + x e ∧ blend X e + x e < I.cap e) := by
  let w : Fin I.m → ℝ := fun e => min (I.flowOf X e) (I.slackOf X e)
  have hw : ∀ e, 0 ≤ w e := fun e =>
    le_min (le_of_lt (hX (.inl e))) (le_of_lt (hX (.inr (.inl e))))
  have hfs_inflow : I.G.inflow (fun e => I.flowOf Xs e) = I.shiftedDemand := by
    funext v
    have h := hslice (.inl v)
    change I.G.inflow (I.flowOf Xs) v = I.shiftedDemand v
    simpa [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf] using h
  have hcap_eq : ∀ e, I.flowOf Xs e + I.slackOf Xs e = I.cap e := by
    intro e
    have h := hslice (.inr (.inl e))
    simpa [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf, BlockInstance.slackOf,
      BlockInstance.cap] using h
  have hbclose : ∀ e, |I.flowOf Xs e - blend X e| ≤ (6 * ξ) * w e := by
    intro e
    have hb := BlockFlow.Ipm.Balance.blend_close
      (u := I.cap e) (f := I.flowOf X e) (s := I.slackOf X e)
      (fs := I.flowOf Xs e) (ss := I.slackOf Xs e) (ξ := ξ)
      (hX (.inl e)) (hX (.inr (.inl e))) hξ0 (hcap_eq e)
      (hclose (.inl e)).1 (hclose (.inr (.inl e))).1
    rw [abs_sub_comm]
    exact hb
  have hρ : (0 : ℝ) ≤ 6 * ξ := by linarith
  have hEB := BlockFlow.Ipm.Balance.exact_balance (G := I.G) (w := w) (F := F)
    (hmax := hF) (hw := hw) (b := I.shiftedDemand)
    (fs := fun e => I.flowOf Xs e) (fbar := blend X) (x := x) (ρ := 6 * ξ)
    (hρ := hρ) hfs_inflow hbclose hx
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact congr_fun hEB.1 v
  · intro e
    have h := hEB.2 e
    have heq : (1 + (I.m : ℝ)) * (6 * ξ) * w e =
        6 * ((I.m : ℝ) + 1) * ξ * min (I.flowOf X e) (I.slackOf X e) := by
      dsimp [w]
      ring
    rwa [heq] at h
  · intro e
    have hdist := hEB.2 e
    have heq : (1 + (I.m : ℝ)) * (6 * ξ) * w e =
        6 * ((I.m : ℝ) + 1) * ξ * w e := by ring
    rw [heq] at hdist
    have hf_le : I.flowOf X e ≤ (1 + 3 * ξ) * I.flowOf Xs e := by
      have h2 := (hclose (.inl e)).2
      have hle : X (.inl e) - Xs (.inl e) ≤ 3 * ξ * Xs (.inl e) := (abs_le.mp h2).2
      change X (.inl e) ≤ (1 + 3 * ξ) * Xs (.inl e)
      linarith
    have hs_le : I.slackOf X e ≤ (1 + 3 * ξ) * I.slackOf Xs e := by
      have h2 := (hclose (.inr (.inl e))).2
      have hle : X (.inr (.inl e)) - Xs (.inr (.inl e)) ≤
          3 * ξ * Xs (.inr (.inl e)) := (abs_le.mp h2).2
      change X (.inr (.inl e)) ≤ (1 + 3 * ξ) * Xs (.inr (.inl e))
      linarith
    have hmin_le : w e ≤ (1 + 3 * ξ) * min (I.flowOf Xs e) (I.slackOf Xs e) := by
      dsimp [w]
      rcases le_total (I.flowOf X e) (I.slackOf X e) with hle_fs | hle_sf
      · rw [min_eq_left hle_fs]
        have h2 : I.flowOf X e ≤ (1 + 3 * ξ) * I.slackOf Xs e :=
          le_trans hle_fs hs_le
        rcases le_total (I.flowOf Xs e) (I.slackOf Xs e) with h1 | h1
        · rw [min_eq_left h1]; exact hf_le
        · rw [min_eq_right h1]; exact h2
      · rw [min_eq_right hle_sf]
        have h2 : I.slackOf X e ≤ (1 + 3 * ξ) * I.flowOf Xs e :=
          le_trans hle_sf hf_le
        rcases le_total (I.flowOf Xs e) (I.slackOf Xs e) with h1 | h1
        · rw [min_eq_left h1]; exact h2
        · rw [min_eq_right h1]; exact hs_le
    have hm1pos : (0 : ℝ) < (I.m : ℝ) + 1 := by positivity
    have hCX : ((I.m : ℝ) + 1) * ξ ≤ 1 / 100 := by
      have hmul := mul_le_mul_of_nonneg_left hξ (le_of_lt hm1pos)
      have heq : ((I.m : ℝ) + 1) * (1 / (100 * ((I.m : ℝ) + 1))) = 1 / 100 := by
        field_simp [ne_of_gt hm1pos]
      rwa [heq] at hmul
    have hξ_le : ξ ≤ 1 / 100 := by
      have hC1 : 1 ≤ (I.m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ I.m := Nat.cast_nonneg I.m
        linarith
      have hfrac : 1 / (100 * ((I.m : ℝ) + 1)) ≤ 1 / 100 := by
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith
      linarith
    have hcoef : 6 * ((I.m : ℝ) + 1) * ξ * (1 + 3 * ξ) < 1 := by
      have h103 : 1 + 3 * ξ ≤ 103 / 100 := by linarith
      have hnonneg : 0 ≤ 1 + 3 * ξ := by linarith
      have hmul : ((I.m : ℝ) + 1) * ξ * (1 + 3 * ξ) ≤ (1 / 100) * (103 / 100) :=
        mul_le_mul hCX h103 hnonneg (by norm_num)
      have h6 : 6 * ((I.m : ℝ) + 1) * ξ * (1 + 3 * ξ) =
          6 * (((I.m : ℝ) + 1) * ξ * (1 + 3 * ξ)) := by ring
      nlinarith
    set fs := I.flowOf Xs e
    set ss := I.slackOf Xs e
    have hminpos : 0 < min fs ss := lt_min (hXs (.inl e)) (hXs (.inr (.inl e)))
    have hnonnegcoef : 0 ≤ 6 * ((I.m : ℝ) + 1) * ξ := by positivity
    have hB_le : 6 * ((I.m : ℝ) + 1) * ξ * w e ≤
        6 * ((I.m : ℝ) + 1) * ξ * ((1 + 3 * ξ) * min fs ss) :=
      mul_le_mul_of_nonneg_left hmin_le hnonnegcoef
    have hB_lt : 6 * ((I.m : ℝ) + 1) * ξ * w e < min fs ss := by
      have hmul := mul_lt_mul_of_pos_right hcoef hminpos
      have hEq : 6 * ((I.m : ℝ) + 1) * ξ * ((1 + 3 * ξ) * min fs ss) =
          (6 * ((I.m : ℝ) + 1) * ξ * (1 + 3 * ξ)) * min fs ss := by ring
      rw [hEq] at hB_le
      linarith
    have hB_fs : 6 * ((I.m : ℝ) + 1) * ξ * w e < fs :=
      lt_of_lt_of_le hB_lt (min_le_left _ _)
    have hB_ss : 6 * ((I.m : ℝ) + 1) * ξ * w e < ss :=
      lt_of_lt_of_le hB_lt (min_le_right _ _)
    have hlow : 0 < blend X e + x e := by
      have hneg := neg_abs_le (blend X e + x e - I.flowOf Xs e)
      have hfs_pos : 0 < I.flowOf Xs e := hXs (.inl e)
      have hdist' := hdist
      dsimp [w] at hB_fs
      linarith
    have hhigh : blend X e + x e < I.cap e := by
      have hup := le_abs_self (blend X e + x e - I.flowOf Xs e)
      have hcap := hcap_eq e
      have hdist' := hdist
      dsimp [w] at hB_ss
      linarith
    exact ⟨hlow, hhigh⟩

end BlockFlow.Ipm.Exit

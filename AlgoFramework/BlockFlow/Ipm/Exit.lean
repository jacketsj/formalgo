import BlockFlow.Ipm.ExitBalance
import BlockFlow.Ipm.ExitPrices
import BlockFlow.Ipm.LoopState

/-!
# A3e3: the exit certificate (task A3e3; part of C-A3)

Paper §6: at the end of a final stage (`c = 0`, `IpmInv` at `Γ ≤ ξ²`), the exactly balanced flow
`f̂ = blend + route` (A3e1) with prices `p = y_bal/τ` has certificate gap
`C(P f̂) − 𝒞(f̂, p) ≤ ν/τ + δ/8` once `ξ` is polynomially small. Linear cost (`costGrad = w`).
Polynomial bounds `R` (capacities, coefficients, inverse center coordinates) are hypotheses
(supplied by the loop's center-bound lemma, shared with P12b).

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Exit

open BlockFlow BlockFlow.Gen.ForestRouting BlockFlow.Ipm.CenterGap BlockFlow.Ipm.Certificate
  BlockFlow.Ipm.Loop

variable {I : BlockInstance}

private lemma exit_max_term_le {g gs a b as bs : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (g * a) (-(g * b)) ≤
      max (gs * as) (-(gs * bs)) + |g - gs| * max a b +
        |gs| * (|a - as| + |b - bs|) := by
  set M := max (gs * as) (-(gs * bs))
  have hM1 : gs * as ≤ M := le_max_left _ _
  have hM2 : -(gs * bs) ≤ M := le_max_right _ _
  have hleft : g * a ≤ M + |g - gs| * max a b + |gs| * (|a - as| + |b - bs|) := by
    have h1 : g * a = (g - gs) * a + gs * as + gs * (a - as) := by ring
    have h2 : (g - gs) * a ≤ |g - gs| * max a b := by
      calc (g - gs) * a ≤ |g - gs| * a :=
            mul_le_mul_of_nonneg_right (le_abs_self _) ha
          _ ≤ |g - gs| * max a b := mul_le_mul_of_nonneg_left (le_max_left a b) (abs_nonneg _)
    have h3 : gs * (a - as) ≤ |gs| * (|a - as| + |b - bs|) := by
      calc gs * (a - as) ≤ |gs * (a - as)| := le_abs_self _
        _ = |gs| * |a - as| := abs_mul _ _
        _ ≤ |gs| * (|a - as| + |b - bs|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg gs)
    linarith
  have hright : -(g * b) ≤ M + |g - gs| * max a b + |gs| * (|a - as| + |b - bs|) := by
    have h1 : -(g * b) = (gs - g) * b + (-(gs * bs)) + gs * (bs - b) := by ring
    have h2 : (gs - g) * b ≤ |g - gs| * max a b := by
      calc (gs - g) * b ≤ |gs - g| * b :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hb
          _ = |g - gs| * b := by rw [abs_sub_comm]
          _ ≤ |g - gs| * max a b := mul_le_mul_of_nonneg_left (le_max_right a b) (abs_nonneg _)
    have h3 : gs * (bs - b) ≤ |gs| * (|a - as| + |b - bs|) := by
      calc gs * (bs - b) ≤ |gs * (bs - b)| := le_abs_self _
        _ = |gs| * |bs - b| := abs_mul _ _
        _ = |gs| * |b - bs| := by rw [abs_sub_comm]
        _ ≤ |gs| * (|a - as| + |b - bs|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg gs)
    linarith
  exact max_le hleft hright

private lemma exit_mult_le_m (I : BlockInstance) (hm : 1 ≤ (I.m : ℝ)) (i : I.Coord) :
    I.mult i ≤ (I.m : ℝ) := by
  rcases i with e | e | j
  · show (1 : ℝ) ≤ (I.m : ℝ)
    exact hm
  · show (1 : ℝ) ≤ (I.m : ℝ)
    exact hm
  · simp only [BlockInstance.mult]
    unfold BlockInstance.groupSize
    have hcard : (Finset.univ.filter (fun e : Fin I.m => I.group e = j)).card ≤ I.m := by
      calc (Finset.univ.filter (fun e : Fin I.m => I.group e = j)).card
          ≤ (Finset.univ : Finset (Fin I.m)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = I.m := by simp
    exact_mod_cast hcard

private lemma exit_min_close (I : BlockInstance) {Xs X : I.Coord → ℝ} {ξ : ℝ}
    (hXspos : I.Pos Xs) (hξ13 : ξ ≤ 1 / 3)
    (hclose : ∀ i, |X i - Xs i| ≤ 3 * ξ * X i ∧ |X i - Xs i| ≤ 3 * ξ * Xs i)
    (e : Fin I.m) :
    min (I.flowOf X e) (I.slackOf X e) ≤
      2 * min (I.flowOf Xs e) (I.slackOf Xs e) := by
  have hflow : I.flowOf X e ≤ (1 + 3 * ξ) * I.flowOf Xs e := by
    have h2 := (hclose (.inl e)).2
    have hle : X (.inl e) - Xs (.inl e) ≤ 3 * ξ * Xs (.inl e) := (abs_le.mp h2).2
    change X (.inl e) ≤ (1 + 3 * ξ) * Xs (.inl e)
    linarith
  have hslack : I.slackOf X e ≤ (1 + 3 * ξ) * I.slackOf Xs e := by
    have h2 := (hclose (.inr (.inl e))).2
    have hle : X (.inr (.inl e)) - Xs (.inr (.inl e)) ≤
        3 * ξ * Xs (.inr (.inl e)) := (abs_le.mp h2).2
    change X (.inr (.inl e)) ≤ (1 + 3 * ξ) * Xs (.inr (.inl e))
    linarith
  have hc2 : 1 + 3 * ξ ≤ 2 := by linarith
  have hfS_nonneg : 0 ≤ I.flowOf Xs e := le_of_lt (hXspos (.inl e))
  have hsS_nonneg : 0 ≤ I.slackOf Xs e := le_of_lt (hXspos (.inr (.inl e)))
  have hflow2 : (1 + 3 * ξ) * I.flowOf Xs e ≤ 2 * I.flowOf Xs e :=
    mul_le_mul_of_nonneg_right hc2 hfS_nonneg
  have hslack2 : (1 + 3 * ξ) * I.slackOf Xs e ≤ 2 * I.slackOf Xs e :=
    mul_le_mul_of_nonneg_right hc2 hsS_nonneg
  rcases le_total (I.flowOf X e) (I.slackOf X e) with hle_fs | hle_sf
  · rw [min_eq_left hle_fs]
    rcases le_total (I.flowOf Xs e) (I.slackOf Xs e) with h1 | h1
    · rw [min_eq_left h1]
      linarith
    · rw [min_eq_right h1]
      linarith
  · rw [min_eq_right hle_sf]
    rcases le_total (I.flowOf Xs e) (I.slackOf Xs e) with h1 | h1
    · rw [min_eq_left h1]
      linarith
    · rw [min_eq_right h1]
      linarith

private lemma exit_recip_min_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |1 / a - 1 / b| * min a b ≤ 1 := by
  have heq : 1 / a - 1 / b = (b - a) / (a * b) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
  rw [heq, abs_div, abs_of_pos (mul_pos ha hb)]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hsim : (b - a) / (a * b) * a = (b - a) / b := by
      field_simp [ne_of_gt ha, ne_of_gt hb]
    rw [hsim, div_le_one hb]
    linarith
  · rw [min_eq_right hba, abs_of_nonpos (sub_nonpos.mpr hba)]
    have hsim : -(b - a) / (a * b) * b = (a - b) / a := by
      field_simp [ne_of_gt ha, ne_of_gt hb]
      ring
    rw [hsim, div_le_one ha]
    linarith

private lemma exit_gap_eq_sum (I : BlockInstance)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (fhat : Fin I.m → ℝ) (p : Fin I.n → ℝ) :
    I.objective fhat - certificateValue I gC fhat p =
      ∑ e, max (reducedGrad I gC p fhat e * (fhat e - I.lower e))
        (-(reducedGrad I gC p fhat e * (I.upper e - fhat e))) := by
  unfold certificateValue
  have h1 : I.objective fhat -
      (I.objective fhat + ∑ e, min (-(reducedGrad I gC p fhat e * (fhat e - I.lower e)))
        (reducedGrad I gC p fhat e * (I.upper e - fhat e))) =
      -(∑ e, min (-(reducedGrad I gC p fhat e * (fhat e - I.lower e)))
        (reducedGrad I gC p fhat e * (I.upper e - fhat e))) := by ring
  rw [h1, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  set A := reducedGrad I gC p fhat e * (fhat e - I.lower e)
  set B := reducedGrad I gC p fhat e * (I.upper e - fhat e)
  rcases le_total (-A) B with h | h
  · rw [min_eq_left h]
    have : -B ≤ A := by linarith
    rw [max_eq_left this]
    ring
  · rw [min_eq_right h]
    have : A ≤ -B := by linarith
    rw [max_eq_right this]

-- Sketch: objective(f) − 𝒞(f, p) = Σ_e max(g_e f'_e, −g_e (u'_e − f'_e)) (unfold
-- `certificateValue`; g independent of f for linear cost). Compare termwise with the center
-- (`center_gap`: ≤ ν/τ) using |max(ga, −gb) − max(g*a*, −g*b*)| ≤ |g − g*| max(a, b) +
-- |g*| (|a − a*| + |b − b*|): a, b ≤ cap ≤ R; |a − a*| = |b − b*| ≤ 6(m+1)ξ min(f, s)
-- (`exit_balance`) ≤ 13(m+1)ξ min(f*, s*); τ|g*| min(f*, s*) ≤ 1 + |coeff| k / z* · min(f*,s*)
-- ≤ 1 + m R³ (`center_reduced`); τ|g − g*| ≤ Σ_three (3ξ k_i + |X_i res_i|)/X_i (`reduced_diff`,
-- `AT_close`), with |X_i res_i| ≤ 2√(mΓ) ≤ 2√m ξ (IpmInv) and X_i ≥ X*_i/2 ≥ 1/(2R)
-- (`close_of_J`). Total ≤ ν/τ + 160 m³R³ξ/τ ≤ ν/τ + δ/8 by hξδ.
set_option maxHeartbeats 1000000 in
theorem exit_gap {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, Gen.Curvature.costGrad I.totalCost z = w)
    {ε ξ δ R : ℝ} (hm : 1 ≤ (I.m : ℝ)) (s : IpmState I)
    (hinv : IpmInv I (Gen.Curvature.costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ ξ ^ 2)
    (hτ : 0 < s.st.tau) (hc : ∀ i, s.st.c i = 0)
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / (100 * ((I.m : ℝ) + 1))) (hδ : 0 < δ) (hR : 1 ≤ R)
    {Xs : I.Coord → ℝ} {ys : I.Row → ℝ} (hXs : Center.IsCenter I s.st Xs)
    (hys : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) s.st Xs ys i = 0)
    (hcapR : ∀ e, I.cap e ≤ R) (hcoefR : ∀ e, |I.coeff e| ≤ R) (hXsR : ∀ i, 1 / R ≤ Xs i)
    (hξδ : 10000 * (I.m : ℝ) ^ 3 * R ^ 3 * ξ ≤ δ * s.st.tau / 8)
    (F : Finset (Fin I.m))
    (hF : MaxSpanningForest I.G (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) F)
    (x : Fin I.m → ℝ)
    (hx : Routes I.G F (fun v => I.shiftedDemand v - I.G.inflow (blend s.X) v) x) :
    let fhat : Fin I.m → ℝ := fun e => blend s.X e + x e + I.lower e
    I.Feasible fhat ∧
      I.objective fhat - certificateValue I (fun _ => w) fhat (vertexPrices I s.y s.st.tau) ≤
        I.nu / s.st.tau + δ / 8 := by
  let fbar : Fin I.m → ℝ := fun e => blend s.X e + x e
  let fhat : Fin I.m → ℝ := fun e => blend s.X e + x e + I.lower e
  change I.Feasible fhat ∧
    I.objective fhat - certificateValue I (fun _ => w) fhat (vertexPrices I s.y s.st.tau) ≤
      I.nu / s.st.tau + δ / 8
  rcases hinv with ⟨hStage, hposX, hΓpos, hΓle, hwres, hGval, hJcenter⟩
  have hslice : I.OnSlice Xs := hXs.1
  have hXspos : I.Pos Xs := hXs.2.1
  have hm0 : 0 ≤ (I.m : ℝ) := by positivity
  have hRpos : 0 < R := by linarith
  have hξ10 : ξ ≤ 1 / 10 := by
    have hfrac : 1 / (100 * ((I.m : ℝ) + 1)) ≤ 1 / 100 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith
    linarith
  have hξ13 : ξ ≤ 1 / 3 := by linarith
  have hJle : I.Jmeas (Gen.Curvature.costGrad I.totalCost) s.st Xs s.X ≤ ξ ^ 2 :=
    le_trans (hJcenter Xs hXs) hΓ
  have hclose := close_of_J hcurv s.st hτ hXspos hposX hξ0 hξ10 hJle
  have hEB := exit_balance hslice hXspos hposX hξ0 hξ hclose F hF x hx
  obtain ⟨hEBbal, hEBdist, hEBbounds⟩ := hEB
  have hfeas : I.Feasible fhat := by
    constructor
    · intro e
      have hb := hEBbounds e
      have hcap : I.cap e = I.upper e - I.lower e := rfl
      constructor <;> dsimp [fhat] <;> linarith
    · intro v
      have hfun : fhat = fbar + I.lower := by
        funext e; rfl
      rw [hfun, I.G.inflow_add, hEBbal v]
      unfold BlockInstance.shiftedDemand
      ring
  let gfun : (Fin I.J → ℝ) → Fin I.J → ℝ := fun _ => w
  let p : Fin I.n → ℝ := vertexPrices I s.y s.st.tau
  let pstar : Fin I.n → ℝ := vertexPrices I ys s.st.tau
  have hys_gfun : ∀ i, I.residual gfun s.st Xs ys i = 0 := by
    have hgrad : I.gradPsi gfun s.st Xs =
        I.gradPsi (Gen.Curvature.costGrad I.totalCost) s.st Xs := by
      funext c
      rcases c with e | e | j
      · rfl
      · rfl
      · simp only [BlockInstance.gradPsi, gfun]
        rw [hlin (I.loadOf Xs)]
    intro i
    rw [BlockInstance.residual, hgrad]
    have h := hys i
    rwa [BlockInstance.residual] at h
  have hcgap : I.objective (flowBack I Xs) -
      certificateValue I gfun (flowBack I Xs) pstar ≤ I.nu / s.st.tau :=
    center_gap (I := I) gfun s.st hτ hc hXspos hslice hys_gfun
  have hcap_center : ∀ e, I.flowOf Xs e + I.slackOf Xs e = I.cap e := by
    intro e
    have h := hslice (.inr (.inl e))
    simpa [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf, BlockInstance.slackOf,
      BlockInstance.cap] using h
  have hgap_eq : I.objective fhat - certificateValue I gfun fhat p =
      ∑ e, max (reducedGrad I gfun p fhat e * (fhat e - I.lower e))
        (-(reducedGrad I gfun p fhat e * (I.upper e - fhat e))) :=
    exit_gap_eq_sum I gfun fhat p
  have hgap_center_eq : I.objective (flowBack I Xs) -
      certificateValue I gfun (flowBack I Xs) pstar =
      ∑ e, max (reducedGrad I gfun pstar (flowBack I Xs) e * I.flowOf Xs e)
        (-(reducedGrad I gfun pstar (flowBack I Xs) e * I.slackOf Xs e)) := by
    rw [exit_gap_eq_sum I gfun (flowBack I Xs) pstar]
    apply Finset.sum_congr rfl
    intro e _
    have h1 : flowBack I Xs e - I.lower e = I.flowOf Xs e := by
      simp [flowBack, BlockInstance.flowOf]
    have h2 : I.upper e - flowBack I Xs e = I.slackOf Xs e := by
      have hc := hcap_center e
      simp [flowBack, BlockInstance.cap, BlockInstance.flowOf, BlockInstance.slackOf] at hc ⊢
      linarith
    rw [h1, h2]
  have hsqrt_le : Real.sqrt ((I.m : ℝ) * s.Γ) ≤ (I.m : ℝ) * ξ := by
    have hprod : (I.m : ℝ) * s.Γ ≤ ((I.m : ℝ) * ξ) ^ 2 := by
      have h1 : (I.m : ℝ) * s.Γ ≤ (I.m : ℝ) * ξ ^ 2 :=
        mul_le_mul_of_nonneg_left hΓ hm0
      have h2 : (I.m : ℝ) * ξ ^ 2 ≤ ((I.m : ℝ) * ξ) ^ 2 := by
        have hξ2 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
        nlinarith [hm, hξ2, hm0]
      linarith
    calc Real.sqrt ((I.m : ℝ) * s.Γ) ≤ Real.sqrt (((I.m : ℝ) * ξ) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = (I.m : ℝ) * ξ := Real.sqrt_sq (mul_nonneg hm0 hξ0)
  have hwres' : I.weightedResidual (Gen.Curvature.costGrad I.totalCost) s.st s.X s.y ≤
      2 * ((I.m : ℝ) * ξ) := by
    linarith [hwres, hsqrt_le]
  have hres_i : ∀ i, |s.X i * I.residual (Gen.Curvature.costGrad I.totalCost) s.st s.X s.y i| ≤
      2 * ((I.m : ℝ) * ξ) := by
    intro i
    have hnonneg : ∀ k ∈ (Finset.univ : Finset I.Coord),
        0 ≤ |s.X k * I.residual (Gen.Curvature.costGrad I.totalCost) s.st s.X s.y k| :=
      fun k _ => abs_nonneg _
    have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ i)
    exact le_trans (by simpa [BlockInstance.weightedResidual] using hsingle) hwres'
  have hX_lower : ∀ i, 1 / (2 * R) ≤ s.X i := by
    intro i
    have hc := (hclose i).2
    have hle := (abs_le.mp hc).1
    have hcoef : (1 - 3 * ξ) ≥ 1 / 2 := by linarith
    have hXsi_nonneg : 0 ≤ Xs i := le_of_lt (hXspos i)
    have h1 : (1 - 3 * ξ) * Xs i ≤ s.X i := by linarith
    have h2 : (1 / 2) * Xs i ≤ (1 - 3 * ξ) * Xs i :=
      mul_le_mul_of_nonneg_right hcoef hXsi_nonneg
    have h3 : (1 / 2) * (1 / R) ≤ (1 / 2) * Xs i :=
      mul_le_mul_of_nonneg_left (hXsR i) (by norm_num)
    have heq : (1 / 2) * (1 / R) = 1 / (2 * R) := by
      field_simp [ne_of_gt hRpos]
    linarith
  have hAT_i : ∀ i, |I.AT s.y i - I.AT ys i| ≤ 10 * (I.m : ℝ) * R * ξ := by
    intro i
    have h := AT_close w hlin s.st hc hXspos hposX (y := s.y) (ys := ys) hys
      (fun j => (hclose j).2) i
    apply le_trans h
    rw [div_le_iff₀ (hposX i)]
    have hmulti := exit_mult_le_m I hm i
    have hterm1 : 3 * ξ * I.mult i ≤ 3 * ξ * (I.m : ℝ) := by
      have h3ξ : 0 ≤ 3 * ξ := by linarith
      exact mul_le_mul_of_nonneg_left hmulti h3ξ
    have hres_i' := hres_i i
    have hnumle : 3 * ξ * I.mult i +
        |s.X i * I.residual (Gen.Curvature.costGrad I.totalCost) s.st s.X s.y i| ≤
        5 * (I.m : ℝ) * ξ := by
      nlinarith [hterm1, hres_i']
    have hcoefnn : 0 ≤ 10 * (I.m : ℝ) * R * ξ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0) hRpos.le) hξ0
    have hmul := mul_le_mul_of_nonneg_left (hX_lower i) hcoefnn
    have heq : (10 * (I.m : ℝ) * R * ξ) * (1 / (2 * R)) = 5 * (I.m : ℝ) * ξ := by
      field_simp [ne_of_gt hRpos]
      ring
    linarith [hmul, hnumle, heq]
  have hgdiff : ∀ e, |reducedGrad I gfun p fhat e -
      reducedGrad I gfun pstar (flowBack I Xs) e| ≤
      30 * (I.m : ℝ) * R ^ 2 * ξ / s.st.tau := by
    intro e
    have h := reduced_diff w s.st.tau hτ s.y ys fhat (flowBack I Xs) e
    have h1 := hAT_i (.inl e)
    have h2 := hAT_i (.inr (.inl e))
    have h3 := hAT_i (.inr (.inr (I.group e)))
    have hcoef := hcoefR e
    have hCnonneg : 0 ≤ |I.AT s.y (.inr (.inr (I.group e))) -
        I.AT ys (.inr (.inr (I.group e)))| := abs_nonneg _
    have hRle2 : R ≤ R ^ 2 := by nlinarith [hR]
    have hcξ : 0 ≤ 10 * (I.m : ℝ) * ξ :=
      mul_nonneg (mul_nonneg (by norm_num) hm0) hξ0
    have h1R : |I.AT s.y (.inl e) - I.AT ys (.inl e)| ≤
        10 * (I.m : ℝ) * R ^ 2 * ξ := by
      calc |I.AT s.y (.inl e) - I.AT ys (.inl e)|
          ≤ 10 * (I.m : ℝ) * R * ξ := h1
        _ = (10 * (I.m : ℝ) * ξ) * R := by ring
        _ ≤ (10 * (I.m : ℝ) * ξ) * R ^ 2 := mul_le_mul_of_nonneg_left hRle2 hcξ
        _ = 10 * (I.m : ℝ) * R ^ 2 * ξ := by ring
    have h2R : |I.AT s.y (.inr (.inl e)) - I.AT ys (.inr (.inl e))| ≤
        10 * (I.m : ℝ) * R ^ 2 * ξ := by
      calc |I.AT s.y (.inr (.inl e)) - I.AT ys (.inr (.inl e))|
          ≤ 10 * (I.m : ℝ) * R * ξ := h2
        _ = (10 * (I.m : ℝ) * ξ) * R := by ring
        _ ≤ (10 * (I.m : ℝ) * ξ) * R ^ 2 := mul_le_mul_of_nonneg_left hRle2 hcξ
        _ = 10 * (I.m : ℝ) * R ^ 2 * ξ := by ring
    have hprod3 : |I.coeff e| * |I.AT s.y (.inr (.inr (I.group e))) -
        I.AT ys (.inr (.inr (I.group e)))| ≤
        R * (10 * (I.m : ℝ) * R * ξ) :=
      mul_le_mul hcoef h3 hCnonneg hRpos.le
    have hprod3' : R * (10 * (I.m : ℝ) * R * ξ) = 10 * (I.m : ℝ) * R ^ 2 * ξ := by ring
    have hnum : |I.AT s.y (.inl e) - I.AT ys (.inl e)| +
        |I.AT s.y (.inr (.inl e)) - I.AT ys (.inr (.inl e))| +
        |I.coeff e| * |I.AT s.y (.inr (.inr (I.group e))) -
          I.AT ys (.inr (.inr (I.group e)))| ≤
        30 * (I.m : ℝ) * R ^ 2 * ξ := by
      linarith [h1R, h2R, hprod3, hprod3']
    have hleft : |reducedGrad I gfun p fhat e -
        reducedGrad I gfun pstar (flowBack I Xs) e| ≤
        (|I.AT s.y (.inl e) - I.AT ys (.inl e)| +
        |I.AT s.y (.inr (.inl e)) - I.AT ys (.inr (.inl e))| +
        |I.coeff e| * |I.AT s.y (.inr (.inr (I.group e))) -
          I.AT ys (.inr (.inr (I.group e)))|) / s.st.tau := by
      simpa [gfun, p, pstar] using h
    exact le_trans hleft (div_le_div_of_nonneg_right hnum hτ.le)
  have hcenter_term : ∀ e,
      |reducedGrad I gfun pstar (flowBack I Xs) e| *
        min (I.flowOf Xs e) (I.slackOf Xs e) ≤
        (1 + (I.m : ℝ) * R ^ 3) / s.st.tau := by
    intro e
    set j := I.group e
    have hred := center_reduced w hlin s.st hτ hc hys (flowBack I Xs) e
    have hred' : s.st.tau * reducedGrad I gfun pstar (flowBack I Xs) e =
        1 / I.flowOf Xs e - 1 / I.slackOf Xs e +
          I.coeff e * (I.groupSize j : ℝ) / I.loadOf Xs j := by
      simpa [gfun, pstar, j] using hred
    have hfpos : 0 < I.flowOf Xs e := hXspos (.inl e)
    have hspos : 0 < I.slackOf Xs e := hXspos (.inr (.inl e))
    have hminpos : 0 < min (I.flowOf Xs e) (I.slackOf Xs e) := lt_min hfpos hspos
    have hminnonneg : 0 ≤ min (I.flowOf Xs e) (I.slackOf Xs e) := le_of_lt hminpos
    have hfirst : |1 / I.flowOf Xs e - 1 / I.slackOf Xs e| *
        min (I.flowOf Xs e) (I.slackOf Xs e) ≤ 1 :=
      exit_recip_min_le hfpos hspos
    have hk_le : (I.groupSize j : ℝ) ≤ (I.m : ℝ) := by
      have h := exit_mult_le_m I hm (.inr (.inr j))
      simpa [BlockInstance.mult, j] using h
    have hk_nonneg : 0 ≤ (I.groupSize j : ℝ) := Nat.cast_nonneg _
    have hcoeff_le : I.coeff e ≤ R := by
      have hpos := le_of_lt (I.coeff_pos e)
      have habs := hcoefR e
      rwa [abs_of_nonneg hpos] at habs
    have hcoeff_nonneg : 0 ≤ I.coeff e := le_of_lt (I.coeff_pos e)
    have hmin_le_cap : min (I.flowOf Xs e) (I.slackOf Xs e) ≤ I.cap e := by
      have hcap := hcap_center e
      have hle1 : min (I.flowOf Xs e) (I.slackOf Xs e) ≤ I.flowOf Xs e := min_le_left _ _
      have hle2 : I.flowOf Xs e ≤ I.cap e := by linarith
      linarith
    have hmin_le_R : min (I.flowOf Xs e) (I.slackOf Xs e) ≤ R :=
      le_trans hmin_le_cap (hcapR e)
    have hz_ge : 1 / R ≤ I.loadOf Xs j := by
      change 1 / R ≤ Xs (.inr (.inr j))
      exact hXsR (.inr (.inr j))
    have hinvR_pos : 0 < 1 / R := one_div_pos.mpr hRpos
    have hz_pos : 0 < I.loadOf Xs j := lt_of_lt_of_le hinvR_pos hz_ge
    have hinvz_le : (I.loadOf Xs j)⁻¹ ≤ R := by
      have hle := one_div_le_one_div_of_le hinvR_pos hz_ge
      have hEq : 1 / (1 / R) = R := by field_simp [ne_of_gt hRpos]
      rw [hEq] at hle
      simpa [one_div] using hle
    have hmin_div_le : min (I.flowOf Xs e) (I.slackOf Xs e) / I.loadOf Xs j ≤ R * R := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hmin_le_R hinvz_le (inv_nonneg.mpr hz_pos.le) hRpos.le
    have hcoeffk : I.coeff e * (I.groupSize j : ℝ) ≤ R * (I.m : ℝ) :=
      mul_le_mul hcoeff_le hk_le hk_nonneg hRpos.le
    have hcoeffk_nonneg : 0 ≤ I.coeff e * (I.groupSize j : ℝ) :=
      mul_nonneg hcoeff_nonneg hk_nonneg
    have hmin_div_nonneg : 0 ≤ min (I.flowOf Xs e) (I.slackOf Xs e) / I.loadOf Xs j :=
      div_nonneg hminnonneg hz_pos.le
    have hsecond : I.coeff e * (I.groupSize j : ℝ) / I.loadOf Xs j *
        min (I.flowOf Xs e) (I.slackOf Xs e) ≤ (I.m : ℝ) * R ^ 3 := by
      calc I.coeff e * (I.groupSize j : ℝ) / I.loadOf Xs j *
            min (I.flowOf Xs e) (I.slackOf Xs e)
          = (I.coeff e * (I.groupSize j : ℝ)) *
              (min (I.flowOf Xs e) (I.slackOf Xs e) / I.loadOf Xs j) := by ring
        _ ≤ (R * (I.m : ℝ)) * (R * R) :=
            mul_le_mul hcoeffk hmin_div_le hmin_div_nonneg (mul_nonneg hRpos.le hm0)
        _ = (I.m : ℝ) * R ^ 3 := by ring
    have htau_abs : s.st.tau * |reducedGrad I gfun pstar (flowBack I Xs) e| *
        min (I.flowOf Xs e) (I.slackOf Xs e) ≤ 1 + (I.m : ℝ) * R ^ 3 := by
      have hred_abs_le : s.st.tau * |reducedGrad I gfun pstar (flowBack I Xs) e| ≤
          |1 / I.flowOf Xs e - 1 / I.slackOf Xs e| +
            I.coeff e * (I.groupSize j : ℝ) / I.loadOf Xs j := by
        calc s.st.tau * |reducedGrad I gfun pstar (flowBack I Xs) e|
            = |s.st.tau * reducedGrad I gfun pstar (flowBack I Xs) e| := by
              rw [abs_mul, abs_of_pos hτ]
          _ = |1 / I.flowOf Xs e - 1 / I.slackOf Xs e +
                I.coeff e * (I.groupSize j : ℝ) / I.loadOf Xs j| := by rw [hred']
          _ ≤ |1 / I.flowOf Xs e - 1 / I.slackOf Xs e| +
                |I.coeff e * (I.groupSize j : ℝ) / I.loadOf Xs j| := abs_add_le _ _
          _ = |1 / I.flowOf Xs e - 1 / I.slackOf Xs e| +
                I.coeff e * (I.groupSize j : ℝ) / I.loadOf Xs j := by
              rw [abs_of_nonneg (div_nonneg hcoeffk_nonneg hz_pos.le)]
      have hmul := mul_le_mul_of_nonneg_right hred_abs_le hminnonneg
      have hdecomp : (|1 / I.flowOf Xs e - 1 / I.slackOf Xs e| +
          I.coeff e * (I.groupSize j : ℝ) / I.loadOf Xs j) *
          min (I.flowOf Xs e) (I.slackOf Xs e) =
          |1 / I.flowOf Xs e - 1 / I.slackOf Xs e| *
            min (I.flowOf Xs e) (I.slackOf Xs e) +
          I.coeff e * (I.groupSize j : ℝ) / I.loadOf Xs j *
            min (I.flowOf Xs e) (I.slackOf Xs e) := by ring
      linarith [hmul, hfirst, hsecond, hdecomp]
    rw [le_div_iff₀ hτ]
    have heq : |reducedGrad I gfun pstar (flowBack I Xs) e| *
        min (I.flowOf Xs e) (I.slackOf Xs e) * s.st.tau =
        s.st.tau * |reducedGrad I gfun pstar (flowBack I Xs) e| *
          min (I.flowOf Xs e) (I.slackOf Xs e) := by ring
    rw [heq]
    exact htau_abs
  have hmin2 : ∀ e, min (I.flowOf s.X e) (I.slackOf s.X e) ≤
      2 * min (I.flowOf Xs e) (I.slackOf Xs e) :=
    fun e => exit_min_close I hXspos hξ13 (fun j => hclose j) e
  have hdist : ∀ e, |fbar e - I.flowOf Xs e| ≤
      6 * ((I.m : ℝ) + 1) * ξ * min (I.flowOf s.X e) (I.slackOf s.X e) := by
    intro e
    have h := hEBdist e
    simpa [fbar] using h
  have hd : ∀ e, |fbar e - I.flowOf Xs e| ≤
      12 * ((I.m : ℝ) + 1) * ξ * min (I.flowOf Xs e) (I.slackOf Xs e) := by
    intro e
    have h1 := hdist e
    have h2 := hmin2 e
    have hcoefnn : 0 ≤ 6 * ((I.m : ℝ) + 1) * ξ :=
      mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hξ0
    have hle := mul_le_mul_of_nonneg_left h2 hcoefnn
    calc |fbar e - I.flowOf Xs e|
        ≤ 6 * ((I.m : ℝ) + 1) * ξ *
            min (I.flowOf s.X e) (I.slackOf s.X e) := h1
      _ ≤ 6 * ((I.m : ℝ) + 1) * ξ *
            (2 * min (I.flowOf Xs e) (I.slackOf Xs e)) := hle
      _ = 12 * ((I.m : ℝ) + 1) * ξ *
            min (I.flowOf Xs e) (I.slackOf Xs e) := by ring
  have hfbar_eq : ∀ e, fhat e - I.lower e = fbar e := by
    intro e; dsimp [fhat, fbar]; ring
  have hb_eq : ∀ e, I.upper e - fhat e = I.cap e - fbar e := by
    intro e; unfold BlockInstance.cap; dsimp [fhat, fbar]; ring
  have hterm : ∀ e,
      max (reducedGrad I gfun p fhat e * (fhat e - I.lower e))
        (-(reducedGrad I gfun p fhat e * (I.upper e - fhat e))) ≤
      max (reducedGrad I gfun pstar (flowBack I Xs) e * I.flowOf Xs e)
        (-(reducedGrad I gfun pstar (flowBack I Xs) e * I.slackOf Xs e)) +
      |reducedGrad I gfun p fhat e -
        reducedGrad I gfun pstar (flowBack I Xs) e| *
        max (fhat e - I.lower e) (I.upper e - fhat e) +
      |reducedGrad I gfun pstar (flowBack I Xs) e| *
        (|(fhat e - I.lower e) - I.flowOf Xs e| +
         |(I.upper e - fhat e) - I.slackOf Xs e|) := by
    intro e
    have ha_nonneg : 0 ≤ fhat e - I.lower e := by
      rw [hfbar_eq e]
      exact le_of_lt (hEBbounds e).1
    have hb_nonneg : 0 ≤ I.upper e - fhat e := by
      rw [hb_eq e]
      linarith [(hEBbounds e).2]
    exact exit_max_term_le (g := reducedGrad I gfun p fhat e)
      (gs := reducedGrad I gfun pstar (flowBack I Xs) e)
      (a := fhat e - I.lower e) (b := I.upper e - fhat e)
      (as := I.flowOf Xs e) (bs := I.slackOf Xs e) ha_nonneg hb_nonneg
  have hD_le : ∀ e,
      |reducedGrad I gfun p fhat e -
        reducedGrad I gfun pstar (flowBack I Xs) e| *
        max (fhat e - I.lower e) (I.upper e - fhat e) ≤
      30 * (I.m : ℝ) * R ^ 3 * ξ / s.st.tau := by
    intro e
    have hgd := hgdiff e
    have hmax_le_R : max (fhat e - I.lower e) (I.upper e - fhat e) ≤ R := by
      apply max_le
      · rw [hfbar_eq e]
        exact le_trans (le_of_lt (hEBbounds e).2) (hcapR e)
      · rw [hb_eq e]
        have hb_le_cap : I.cap e - fbar e ≤ I.cap e := by
          have hpos := (hEBbounds e).1
          linarith
        exact le_trans hb_le_cap (hcapR e)
    have hgd_nonneg : 0 ≤ |reducedGrad I gfun p fhat e -
        reducedGrad I gfun pstar (flowBack I Xs) e| := abs_nonneg _
    calc |reducedGrad I gfun p fhat e -
          reducedGrad I gfun pstar (flowBack I Xs) e| *
          max (fhat e - I.lower e) (I.upper e - fhat e)
        ≤ |reducedGrad I gfun p fhat e -
            reducedGrad I gfun pstar (flowBack I Xs) e| * R :=
          mul_le_mul_of_nonneg_left hmax_le_R hgd_nonneg
      _ ≤ (30 * (I.m : ℝ) * R ^ 2 * ξ / s.st.tau) * R :=
          mul_le_mul_of_nonneg_right hgd hRpos.le
      _ = 30 * (I.m : ℝ) * R ^ 3 * ξ / s.st.tau := by ring
  have hsumabs_le : ∀ e,
      |(fhat e - I.lower e) - I.flowOf Xs e| +
        |(I.upper e - fhat e) - I.slackOf Xs e| ≤
      24 * ((I.m : ℝ) + 1) * ξ * min (I.flowOf Xs e) (I.slackOf Xs e) := by
    intro e
    have h1 : (fhat e - I.lower e) - I.flowOf Xs e = fbar e - I.flowOf Xs e := by
      rw [hfbar_eq e]
    have h2 : (I.upper e - fhat e) - I.slackOf Xs e = -(fbar e - I.flowOf Xs e) := by
      rw [hb_eq e, ← hcap_center e]
      ring
    have hd_e := hd e
    rw [h1, h2, abs_neg]
    linarith [hd_e]
  have hE_le : ∀ e,
      |reducedGrad I gfun pstar (flowBack I Xs) e| *
        (|(fhat e - I.lower e) - I.flowOf Xs e| +
         |(I.upper e - fhat e) - I.slackOf Xs e|) ≤
      24 * ((I.m : ℝ) + 1) * ξ * (1 + (I.m : ℝ) * R ^ 3) / s.st.tau := by
    intro e
    have hsabs := hsumabs_le e
    have hg0 := abs_nonneg (reducedGrad I gfun pstar (flowBack I Xs) e)
    have hcent := hcenter_term e
    have hcoefnn : 0 ≤ 24 * ((I.m : ℝ) + 1) * ξ :=
      mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hξ0
    have hstep1 : |reducedGrad I gfun pstar (flowBack I Xs) e| *
        (|(fhat e - I.lower e) - I.flowOf Xs e| +
         |(I.upper e - fhat e) - I.slackOf Xs e|) ≤
        |reducedGrad I gfun pstar (flowBack I Xs) e| *
          (24 * ((I.m : ℝ) + 1) * ξ *
            min (I.flowOf Xs e) (I.slackOf Xs e)) :=
      mul_le_mul_of_nonneg_left hsabs hg0
    have hstep2 : |reducedGrad I gfun pstar (flowBack I Xs) e| *
          (24 * ((I.m : ℝ) + 1) * ξ *
            min (I.flowOf Xs e) (I.slackOf Xs e)) =
        24 * ((I.m : ℝ) + 1) * ξ *
          (|reducedGrad I gfun pstar (flowBack I Xs) e| *
            min (I.flowOf Xs e) (I.slackOf Xs e)) := by ring
    have hstep3 : 24 * ((I.m : ℝ) + 1) * ξ *
          (|reducedGrad I gfun pstar (flowBack I Xs) e| *
            min (I.flowOf Xs e) (I.slackOf Xs e)) ≤
        24 * ((I.m : ℝ) + 1) * ξ * ((1 + (I.m : ℝ) * R ^ 3) / s.st.tau) :=
      mul_le_mul_of_nonneg_left hcent hcoefnn
    calc |reducedGrad I gfun pstar (flowBack I Xs) e| *
          (|(fhat e - I.lower e) - I.flowOf Xs e| +
           |(I.upper e - fhat e) - I.slackOf Xs e|)
        ≤ |reducedGrad I gfun pstar (flowBack I Xs) e| *
          (24 * ((I.m : ℝ) + 1) * ξ *
            min (I.flowOf Xs e) (I.slackOf Xs e)) := hstep1
      _ = 24 * ((I.m : ℝ) + 1) * ξ *
          (|reducedGrad I gfun pstar (flowBack I Xs) e| *
            min (I.flowOf Xs e) (I.slackOf Xs e)) := hstep2
      _ ≤ 24 * ((I.m : ℝ) + 1) * ξ * ((1 + (I.m : ℝ) * R ^ 3) / s.st.tau) := hstep3
      _ = 24 * ((I.m : ℝ) + 1) * ξ * (1 + (I.m : ℝ) * R ^ 3) / s.st.tau := by ring
  have hDsum : ∑ e, |reducedGrad I gfun p fhat e -
        reducedGrad I gfun pstar (flowBack I Xs) e| *
        max (fhat e - I.lower e) (I.upper e - fhat e) ≤
      30 * (I.m : ℝ) ^ 2 * R ^ 3 * ξ / s.st.tau := by
    calc ∑ e, |reducedGrad I gfun p fhat e -
          reducedGrad I gfun pstar (flowBack I Xs) e| *
          max (fhat e - I.lower e) (I.upper e - fhat e)
        ≤ ∑ _e : Fin I.m, (30 * (I.m : ℝ) * R ^ 3 * ξ / s.st.tau) :=
          Finset.sum_le_sum fun e _ => hD_le e
      _ = (I.m : ℝ) * (30 * (I.m : ℝ) * R ^ 3 * ξ / s.st.tau) := by simp
      _ = 30 * (I.m : ℝ) ^ 2 * R ^ 3 * ξ / s.st.tau := by ring
  have hEsum : ∑ e, |reducedGrad I gfun pstar (flowBack I Xs) e| *
        (|(fhat e - I.lower e) - I.flowOf Xs e| +
         |(I.upper e - fhat e) - I.slackOf Xs e|) ≤
      24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3) * ξ / s.st.tau := by
    calc ∑ e, |reducedGrad I gfun pstar (flowBack I Xs) e| *
          (|(fhat e - I.lower e) - I.flowOf Xs e| +
           |(I.upper e - fhat e) - I.slackOf Xs e|)
        ≤ ∑ _e : Fin I.m,
            (24 * ((I.m : ℝ) + 1) * ξ * (1 + (I.m : ℝ) * R ^ 3) / s.st.tau) :=
          Finset.sum_le_sum fun e _ => hE_le e
      _ = (I.m : ℝ) *
            (24 * ((I.m : ℝ) + 1) * ξ * (1 + (I.m : ℝ) * R ^ 3) / s.st.tau) := by simp
      _ = 24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3) * ξ / s.st.tau := by
          ring
  have hsum_bound : ∑ e, max (reducedGrad I gfun p fhat e * (fhat e - I.lower e))
        (-(reducedGrad I gfun p fhat e * (I.upper e - fhat e))) ≤
      (∑ e, max (reducedGrad I gfun pstar (flowBack I Xs) e * I.flowOf Xs e)
        (-(reducedGrad I gfun pstar (flowBack I Xs) e * I.slackOf Xs e))) +
      (∑ e, |reducedGrad I gfun p fhat e -
        reducedGrad I gfun pstar (flowBack I Xs) e| *
        max (fhat e - I.lower e) (I.upper e - fhat e)) +
      (∑ e, |reducedGrad I gfun pstar (flowBack I Xs) e| *
        (|(fhat e - I.lower e) - I.flowOf Xs e| +
         |(I.upper e - fhat e) - I.slackOf Xs e|)) := by
    calc ∑ e, max (reducedGrad I gfun p fhat e * (fhat e - I.lower e))
          (-(reducedGrad I gfun p fhat e * (I.upper e - fhat e)))
        ≤ ∑ e,
          (max (reducedGrad I gfun pstar (flowBack I Xs) e * I.flowOf Xs e)
            (-(reducedGrad I gfun pstar (flowBack I Xs) e * I.slackOf Xs e)) +
          |reducedGrad I gfun p fhat e -
            reducedGrad I gfun pstar (flowBack I Xs) e| *
            max (fhat e - I.lower e) (I.upper e - fhat e) +
          |reducedGrad I gfun pstar (flowBack I Xs) e| *
            (|(fhat e - I.lower e) - I.flowOf Xs e| +
             |(I.upper e - fhat e) - I.slackOf Xs e|)) :=
          Finset.sum_le_sum fun e _ => hterm e
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hgap_le : I.objective fhat - certificateValue I gfun fhat p ≤
      I.nu / s.st.tau +
        (30 * (I.m : ℝ) ^ 2 * R ^ 3 * ξ / s.st.tau +
         24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3) * ξ / s.st.tau) := by
    rw [hgap_eq]
    calc ∑ e, max (reducedGrad I gfun p fhat e * (fhat e - I.lower e))
          (-(reducedGrad I gfun p fhat e * (I.upper e - fhat e)))
        ≤ (∑ e, max (reducedGrad I gfun pstar (flowBack I Xs) e * I.flowOf Xs e)
            (-(reducedGrad I gfun pstar (flowBack I Xs) e * I.slackOf Xs e))) +
          (∑ e, |reducedGrad I gfun p fhat e -
            reducedGrad I gfun pstar (flowBack I Xs) e| *
            max (fhat e - I.lower e) (I.upper e - fhat e)) +
          (∑ e, |reducedGrad I gfun pstar (flowBack I Xs) e| *
            (|(fhat e - I.lower e) - I.flowOf Xs e| +
             |(I.upper e - fhat e) - I.slackOf Xs e|)) := hsum_bound
      _ = (I.objective (flowBack I Xs) -
            certificateValue I gfun (flowBack I Xs) pstar) +
          (∑ e, |reducedGrad I gfun p fhat e -
            reducedGrad I gfun pstar (flowBack I Xs) e| *
            max (fhat e - I.lower e) (I.upper e - fhat e)) +
          (∑ e, |reducedGrad I gfun pstar (flowBack I Xs) e| *
            (|(fhat e - I.lower e) - I.flowOf Xs e| +
             |(I.upper e - fhat e) - I.slackOf Xs e|)) := by
          rw [← hgap_center_eq]
      _ ≤ I.nu / s.st.tau +
          (30 * (I.m : ℝ) ^ 2 * R ^ 3 * ξ / s.st.tau +
           24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3) * ξ / s.st.tau) := by
          linarith [hcgap, hDsum, hEsum]
  have hcoef_le : 30 * (I.m : ℝ) ^ 2 * R ^ 3 +
      24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3) ≤
      10000 * (I.m : ℝ) ^ 3 * R ^ 3 := by
    have hR2 : 1 ≤ R ^ 2 := by nlinarith [hR]
    have hR3_ge1 : 1 ≤ R ^ 3 := by
      have hR3eq : R ^ 3 = R ^ 2 * R := by ring
      rw [hR3eq]
      have := mul_le_mul hR2 hR (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg R)
      simpa using this
    have hmR3_ge1 : 1 ≤ (I.m : ℝ) * R ^ 3 := by
      have h1 : 0 ≤ (I.m : ℝ) - 1 := by linarith
      have h2 : 0 ≤ R ^ 3 - 1 := by linarith
      have hprod := mul_nonneg h1 h2
      nlinarith [hprod, hm, hR3_ge1]
    have hterm1 : 30 * (I.m : ℝ) ^ 2 * R ^ 3 ≤ 30 * (I.m : ℝ) ^ 3 * R ^ 3 := by
      have hm2 : 0 ≤ (I.m : ℝ) ^ 2 := sq_nonneg _
      have hm_le : (I.m : ℝ) ^ 2 ≤ (I.m : ℝ) ^ 3 := by
        calc (I.m : ℝ) ^ 2 = (I.m : ℝ) ^ 2 * 1 := by ring
          _ ≤ (I.m : ℝ) ^ 2 * (I.m : ℝ) := mul_le_mul_of_nonneg_left hm hm2
          _ = (I.m : ℝ) ^ 3 := by ring
      have h1 := mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 30)
      have hR3nn : 0 ≤ R ^ 3 := pow_nonneg hRpos.le 3
      exact mul_le_mul_of_nonneg_right h1 hR3nn
    have hterm2 : 24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3) ≤
        96 * (I.m : ℝ) ^ 3 * R ^ 3 := by
      have hm1_le : (I.m : ℝ) + 1 ≤ 2 * (I.m : ℝ) := by linarith
      have hB_le : 1 + (I.m : ℝ) * R ^ 3 ≤ 2 * ((I.m : ℝ) * R ^ 3) := by linarith
      have hB_nonneg : 0 ≤ 1 + (I.m : ℝ) * R ^ 3 := by
        have : 0 ≤ (I.m : ℝ) * R ^ 3 := mul_nonneg hm0 (pow_nonneg hRpos.le 3)
        linarith
      have hprod : ((I.m : ℝ) + 1) * (1 + (I.m : ℝ) * R ^ 3) ≤
          (2 * (I.m : ℝ)) * (2 * ((I.m : ℝ) * R ^ 3)) :=
        mul_le_mul hm1_le hB_le hB_nonneg (by positivity)
      have hprod_m := mul_le_mul_of_nonneg_left hprod hm0
      have hleft : 24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3) =
          24 * ((I.m : ℝ) * (((I.m : ℝ) + 1) * (1 + (I.m : ℝ) * R ^ 3))) := by ring
      have hright : 24 * ((I.m : ℝ) * ((2 * (I.m : ℝ)) * (2 * ((I.m : ℝ) * R ^ 3)))) =
          96 * (I.m : ℝ) ^ 3 * R ^ 3 := by ring
      have hscaled := mul_le_mul_of_nonneg_left hprod_m (by norm_num : (0 : ℝ) ≤ 24)
      rw [hleft]
      exact le_trans hscaled (le_of_eq hright)
    calc 30 * (I.m : ℝ) ^ 2 * R ^ 3 +
          24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3)
        ≤ 30 * (I.m : ℝ) ^ 3 * R ^ 3 + 96 * (I.m : ℝ) ^ 3 * R ^ 3 :=
          add_le_add hterm1 hterm2
      _ = 126 * (I.m : ℝ) ^ 3 * R ^ 3 := by ring
      _ ≤ 10000 * (I.m : ℝ) ^ 3 * R ^ 3 := by
          have hmon : 0 ≤ (I.m : ℝ) ^ 3 * R ^ 3 :=
            mul_nonneg (pow_nonneg hm0 3) (pow_nonneg hRpos.le 3)
          nlinarith
  have hDE_le : 30 * (I.m : ℝ) ^ 2 * R ^ 3 * ξ / s.st.tau +
      24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3) * ξ / s.st.tau ≤
      δ / 8 := by
    have hcoefξ := mul_le_mul_of_nonneg_right hcoef_le hξ0
    have hdiv := div_le_div_of_nonneg_right hcoefξ hτ.le
    have hδbound : (10000 * (I.m : ℝ) ^ 3 * R ^ 3 * ξ) / s.st.tau ≤ δ / 8 := by
      rw [div_le_iff₀ hτ]
      have h := hξδ
      have h2 : δ * s.st.tau / 8 = (δ / 8) * s.st.tau := by ring
      linarith
    have heq_target : 30 * (I.m : ℝ) ^ 2 * R ^ 3 * ξ / s.st.tau +
        24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3) * ξ / s.st.tau =
        (30 * (I.m : ℝ) ^ 2 * R ^ 3 +
          24 * ((I.m : ℝ) + 1) * (I.m : ℝ) * (1 + (I.m : ℝ) * R ^ 3)) * ξ / s.st.tau := by
      ring
    rw [heq_target]
    exact le_trans hdiv hδbound
  refine ⟨hfeas, ?_⟩
  have hfinal : I.objective fhat - certificateValue I gfun fhat p ≤
      I.nu / s.st.tau + δ / 8 := by
    linarith [hgap_le, hDE_le]
  simpa [gfun, p] using hfinal

end BlockFlow.Ipm.Exit

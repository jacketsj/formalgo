import BlockFlow.Rbcd.System

/-!
# Existence of solutions of the regularized system (paper §4, §5.2), task P8a (generic)

If `F` is the gradient of a convex potential `φ` on the domain, `φ` has an affine lower
bound, and `φ` blows up (relative to that bound) at the boundary `r_c → lo_c`, then:
* Eq. (5) has a unique solution in the domain (paper §4: "Eliminating v gives the gradient
  equation of a strictly convex function of r … Hence there is a unique solution.");
* every block has a unique exact response, Eq. (6) (paper §5.2 "Size of local solutions").

The concrete system of P8c satisfies these hypotheses (task P8a-inst).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset Filter
open scoped Topology

variable (S : SaddleSystem)

/-- Potential hypotheses: `φ` is convex and differentiable on the domain with gradient `F`,
bounded below by an affine function, and blows up relative to it at the boundary. -/
structure Potential (φ : (Fin S.N → ℝ) → ℝ) : Prop where
  convex : ConvexOn ℝ {r | S.Dom r} φ
  grad : ∀ r, S.Dom r → HasFDerivAt φ (∑ c, S.F r c • (ContinuousLinearMap.proj c : (Fin S.N → ℝ) →L[ℝ] ℝ)) r
  affine_lb : ∃ (a : ℝ) (b : Fin S.N → ℝ), ∀ r, S.Dom r → a + ∑ c, b c * r c ≤ φ r
  barrier : ∃ (a : ℝ) (b : Fin S.N → ℝ), ∀ M : ℝ, ∃ ε > 0, ∀ r, S.Dom r →
    (∃ c, r c < S.lo c + ε) → M + a + ∑ c, b c * r c ≤ φ r

variable {S}

/-! ## Auxiliary lemmas -/

private lemma Phi1_continuous : Continuous Phi1 := by
  have hdiff : Differentiable ℝ Phi1 := fun s => (Phi1_deriv s).differentiableAt
  exact hdiff.continuous

private lemma Hinv_neg_aux (y : ℝ) : Hinv (-y) = -Hinv y := by
  apply H_strictMono.injective
  calc
    H (Hinv (-y)) = -y := H_Hinv (-y)
    _ = -(H (Hinv y)) := by rw [H_Hinv]
    _ = H (-Hinv y) := by rw [H_neg]

private lemma Hinv_nonneg_of_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Hinv y := by
  have h0 : Hinv 0 = 0 := by
    have h := Hinv_H 0
    rwa [H_zero] at h
  rw [← h0]
  exact Hinv_strictMono.monotone hy

private lemma Hinv_nonpos_of_nonpos {y : ℝ} (hy : y ≤ 0) : Hinv y ≤ 0 := by
  have h0 : Hinv 0 = 0 := by
    have h := Hinv_H 0
    rwa [H_zero] at h
  rw [← h0]
  exact Hinv_strictMono.monotone hy

private noncomputable def Lam (mu : ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, Hinv (t / mu)

private lemma Lam_deriv (mu : ℝ) (s : ℝ) :
    HasDerivAt (Lam mu) (Hinv (s / mu)) s := by
  unfold Lam
  have hcont : Continuous (fun t : ℝ => Hinv (t / mu)) :=
    Hinv_continuous.comp (continuous_id.div_const mu)
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 s)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

private lemma Lam_continuous (mu : ℝ) : Continuous (Lam mu) := by
  have hdiff : Differentiable ℝ (Lam mu) := fun s => (Lam_deriv mu s).differentiableAt
  exact hdiff.continuous

private lemma Lam_nonneg {mu : ℝ} (hmu : 0 < mu) (s : ℝ) : 0 ≤ Lam mu s := by
  unfold Lam
  by_cases hs : 0 ≤ s
  · refine intervalIntegral.integral_nonneg hs ?_
    intro t ht
    exact Hinv_nonneg_of_nonneg (div_nonneg ht.1 (le_of_lt hmu))
  · have hs' : s ≤ 0 := le_of_not_ge hs
    rw [intervalIntegral.integral_symm s 0]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hs' ?_
    intro t ht
    have htnonpos : t ≤ 0 := ht.2
    have hdiv : t / mu ≤ 0 := div_nonpos_of_nonpos_of_nonneg htnonpos (le_of_lt hmu)
    exact neg_nonneg.mpr (Hinv_nonpos_of_nonpos hdiv)

private lemma tendsto_phi_lin_atTop {mu b : ℝ} (hmu : 0 < mu) :
    Tendsto (fun s : ℝ => mu * Phi1 s + b * s) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let A : ℝ := (1 - b) / mu
  obtain ⟨N0, hN0⟩ := (Filter.tendsto_atTop_atTop.mp Phi1_superlinear) A
  refine ⟨max (max N0 1) B, ?_⟩
  intro s hs
  have hsN0 : N0 ≤ s :=
    le_trans (le_max_left N0 1) (le_trans (le_max_left (max N0 1) B) hs)
  have hs1 : (1 : ℝ) ≤ s :=
    le_trans (le_max_right N0 1) (le_trans (le_max_left (max N0 1) B) hs)
  have hsB : B ≤ s := le_trans (le_max_right (max N0 1) B) hs
  have hspos : 0 < s := by linarith
  have hq : A ≤ Phi1 s / s := hN0 s hsN0
  have hmul : A * s ≤ Phi1 s := (le_div_iff₀ hspos).mp hq
  have hmuA : mu * A = 1 - b := by
    dsimp [A]
    field_simp [ne_of_gt hmu]
  have hmulmu : mu * (A * s) ≤ mu * Phi1 s :=
    mul_le_mul_of_nonneg_left hmul (le_of_lt hmu)
  have hlin : (mu * A) * s ≤ mu * Phi1 s := by linarith
  have hfinal : s ≤ mu * Phi1 s + b * s := by
    rw [hmuA] at hlin
    linarith
  linarith

private lemma tendsto_phi_lin_atBot {mu b : ℝ} (hmu : 0 < mu) :
    Tendsto (fun s : ℝ => mu * Phi1 s + b * s) atBot atTop := by
  have htop := tendsto_phi_lin_atTop (mu := mu) (b := -b) hmu
  have hcomp : Tendsto (fun s : ℝ => mu * Phi1 (-s) + (-b) * (-s)) atBot atTop :=
    htop.comp tendsto_neg_atBot_atTop
  convert hcomp using 1
  funext s
  rw [Phi1_even s]
  ring

private lemma affine_phi_bounded_below {mu b : ℝ} (hmu : 0 < mu) :
    ∃ m : ℝ, ∀ s : ℝ, m ≤ mu * Phi1 s + b * s := by
  let h : ℝ → ℝ := fun s => mu * Phi1 s + b * s
  have hcont : Continuous h := by
    dsimp [h]
    exact (continuous_const.mul Phi1_continuous).add (continuous_const.mul continuous_id)
  obtain ⟨Ntop, hNtop⟩ :=
    (Filter.tendsto_atTop_atTop.mp (tendsto_phi_lin_atTop (mu := mu) (b := b) hmu)) 0
  obtain ⟨Nbot, hNbot⟩ :=
    (Filter.tendsto_atBot_atTop.mp (tendsto_phi_lin_atBot (mu := mu) (b := b) hmu)) 0
  let L : ℝ := min Nbot Ntop
  let U : ℝ := max Nbot Ntop
  have hLU : L ≤ U := le_trans (min_le_left _ _) (le_max_left _ _)
  obtain ⟨s0, hs0, hmin⟩ :=
    (isCompact_Icc (a := L) (b := U)).exists_isMinOn (⟨L, le_rfl, hLU⟩ : (Set.Icc L U).Nonempty)
      hcont.continuousOn
  refine ⟨min (h s0) 0, fun s => ?_⟩
  by_cases hsL : s < L
  · have hsNbot : s ≤ Nbot := le_trans (le_of_lt hsL) (min_le_left _ _)
    have h0 : 0 ≤ h s := hNbot s hsNbot
    exact le_trans (min_le_right _ _) h0
  · by_cases hsU : U < s
    · have hNtop_le : Ntop ≤ s := le_trans (le_max_right _ _) (le_of_lt hsU)
      have h0 : 0 ≤ h s := hNtop s hNtop_le
      exact le_trans (min_le_right _ _) h0
    · have hsL' : L ≤ s := le_of_not_gt hsL
      have hsU' : s ≤ U := le_of_not_gt hsU
      have hle : h s0 ≤ h s := hmin ⟨hsL', hsU'⟩
      exact le_trans (min_le_left _ _) hle

private lemma exists_coord_upper_bound {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    (b : Fin N → ℝ) (C : ℝ) :
    ∃ U : Fin N → ℝ, (∀ c, 0 ≤ U c) ∧
      ∀ r : Fin N → ℝ, (∑ c, (b c * r c + mu * Phi1 (r c))) ≤ C → ∀ c, r c ≤ U c := by
  classical
  have hlow : ∀ c : Fin N, ∃ m : ℝ, ∀ s : ℝ, m ≤ b c * s + mu * Phi1 s := by
    intro c
    obtain ⟨m, hm⟩ := affine_phi_bounded_below (mu := mu) (b := b c) hmu
    exact ⟨m, fun s => by simpa [add_comm, mul_comm] using hm s⟩
  choose m hm using hlow
  have hU : ∀ c : Fin N, ∃ Nc : ℝ, ∀ s : ℝ, Nc ≤ s →
      (C - ∑ c' ∈ Finset.univ.erase c, m c') + 1 ≤ b c * s + mu * Phi1 s := by
    intro c
    have htop : Tendsto (fun s : ℝ => mu * Phi1 s + b c * s) atTop atTop :=
      tendsto_phi_lin_atTop (mu := mu) (b := b c) hmu
    obtain ⟨Nc, hNc⟩ :=
      (Filter.tendsto_atTop_atTop.mp htop) (C - ∑ c' ∈ Finset.univ.erase c, m c' + 1)
    exact ⟨Nc, fun s hs => by
      have := hNc s hs
      simpa [add_comm, mul_comm] using this⟩
  choose Nc hNc using hU
  refine ⟨fun c => max (Nc c) 0, fun c => le_max_right _ _, fun r hsum c => ?_⟩
  by_contra hle
  have hlt : max (Nc c) 0 < r c := lt_of_not_ge hle
  have hNcle : Nc c ≤ r c := le_trans (le_max_left _ _) (le_of_lt hlt)
  have hc_ge := hNc c (r c) hNcle
  have hsplit : ∑ c', (b c' * r c' + mu * Phi1 (r c')) =
      (b c * r c + mu * Phi1 (r c)) +
        ∑ c' ∈ Finset.univ.erase c, (b c' * r c' + mu * Phi1 (r c')) := by
    exact (Finset.add_sum_erase Finset.univ
      (fun c' => b c' * r c' + mu * Phi1 (r c')) (Finset.mem_univ c)).symm
  have hother : ∑ c' ∈ Finset.univ.erase c, m c' ≤
      ∑ c' ∈ Finset.univ.erase c, (b c' * r c' + mu * Phi1 (r c')) :=
    Finset.sum_le_sum fun c' _ => hm c' (r c')
  have : C + 1 ≤ ∑ c', (b c' * r c' + mu * Phi1 (r c')) := by
    rw [hsplit]
    linarith
  linarith

private lemma hasDerivAt_phi_line {S : SaddleSystem} {φ : (Fin S.N → ℝ) → ℝ}
    (hφ : S.Potential φ) {r : Fin S.N → ℝ} (hr : S.Dom r) (w : Fin S.N → ℝ) :
    HasDerivAt (fun t : ℝ => φ (r + t • w)) (∑ c, S.F r c * w c) 0 := by
  have hline : HasDerivAt (fun t : ℝ => r + t • w) w 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
    simpa using hlin.const_add r
  have hgrad := hφ.grad r hr
  have hcomp := hgrad.comp_hasDerivAt_of_eq 0 hline (by simp : r = r + (0 : ℝ) • w)
  have heval : (∑ c, S.F r c •
      (ContinuousLinearMap.proj c : (Fin S.N → ℝ) →L[ℝ] ℝ)) w =
      ∑ c, S.F r c * w c := by
    simp [ContinuousLinearMap.sum_apply]
  simpa [heval, Function.comp_def] using hcomp

private lemma hasDerivAt_Phi_line {d : ℕ} (r w : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => Phi (r + t • w)) (∑ c, H (r c) * w c) 0 := by
  have hline : HasDerivAt (fun t : ℝ => r + t • w) w 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
    simpa using hlin.const_add r
  have hgrad := HasGradientAt_Phi r
  have hcomp := hgrad.comp_hasDerivAt_of_eq 0 hline (by simp : r = r + (0 : ℝ) • w)
  have heval : dotCLM (HVec r) w = ∑ c, H (r c) * w c := by
    simp [dotCLM, HVec, ContinuousLinearMap.sum_apply]
  simpa [heval, Function.comp_def] using hcomp

private lemma hasDerivAt_Lam_comp {S : SaddleSystem} (j : Fin S.p) (r w : Fin S.N → ℝ) :
    HasDerivAt (fun t : ℝ => Lam S.mu (S.g j + S.MT (r + t • w) j))
      (Hinv ((S.g j + S.MT r j) / S.mu) * S.MT w j) 0 := by
  have hline : HasDerivAt (fun t : ℝ => S.g j + S.MT (r + t • w) j) (S.MT w j) 0 := by
    have hMTline : ∀ t : ℝ, S.MT (r + t • w) j = S.MT r j + t * S.MT w j := by
      intro t
      unfold SaddleSystem.MT
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hfun : (fun t : ℝ => S.g j + S.MT (r + t • w) j) =
        fun t : ℝ => (S.g j + S.MT r j) + t * S.MT w j := by
      funext t
      rw [hMTline t]
      ring
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => t * S.MT w j) (S.MT w j) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (S.MT w j)
    simpa using h1.const_add (S.g j + S.MT r j)
  have hL := Lam_deriv S.mu (S.g j + S.MT r j)
  have hcomp := HasDerivAt.comp_of_eq (0 : ℝ) hL hline (by simp)
  simpa [Function.comp_def, mul_comm] using hcomp

private noncomputable def vOf (S : SaddleSystem) (r : Fin S.N → ℝ) : Fin S.p → ℝ :=
  fun j => Hinv (-((S.g j + S.MT r j) / S.mu))

private lemma H_vOf (S : SaddleSystem) (r : Fin S.N → ℝ) (j : Fin S.p) :
    H (vOf S r j) = -(S.g j + S.MT r j) / S.mu := by
  unfold vOf
  rw [H_Hinv]
  ring

private lemma Mv_vOf (S : SaddleSystem) (r : Fin S.N → ℝ) (c : Fin S.N) :
    S.Mv (vOf S r) c = -∑ j, S.M c j * Hinv ((S.g j + S.MT r j) / S.mu) := by
  unfold SaddleSystem.Mv vOf
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Hinv_neg_aux]
  ring

private noncomputable def Psi (S : SaddleSystem) (φ : (Fin S.N → ℝ) → ℝ)
    (r : Fin S.N → ℝ) : ℝ :=
  φ r + S.mu * Phi r + ∑ j, Lam S.mu (S.g j + S.MT r j)

private lemma hasDerivAt_Psi_line (S : SaddleSystem) {φ : (Fin S.N → ℝ) → ℝ}
    (hφ : S.Potential φ) {r : Fin S.N → ℝ} (hr : S.Dom r) (w : Fin S.N → ℝ) :
    HasDerivAt (fun t : ℝ => Psi S φ (r + t • w))
      (∑ c, S.primalResidual r (vOf S r) c * w c) 0 := by
  have hφline := hasDerivAt_phi_line (S := S) hφ hr w
  have hPhiline := hasDerivAt_Phi_line r w
  have hmuPhi : HasDerivAt (fun t : ℝ => S.mu * Phi (r + t • w))
      (S.mu * (∑ c, H (r c) * w c)) 0 := by
    simpa using hPhiline.const_mul S.mu
  have hLamSum : HasDerivAt
      (fun t : ℝ => ∑ j, Lam S.mu (S.g j + S.MT (r + t • w) j))
      (∑ j, Hinv ((S.g j + S.MT r j) / S.mu) * S.MT w j) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.univ) ?_
    intro j _
    exact hasDerivAt_Lam_comp j r w
  have hsum := (hφline.add hmuPhi).add hLamSum
  have hfun : (fun t : ℝ => Psi S φ (r + t • w)) =
      ((fun t : ℝ => φ (r + t • w)) + fun t : ℝ => S.mu * Phi (r + t • w)) +
        fun t : ℝ => ∑ j, Lam S.mu (S.g j + S.MT (r + t • w) j) := by
    funext t
    simp [Psi, Pi.add_apply]
  have hcombine : ∀ c, S.F r c * w c + S.mu * (H (r c) * w c) +
      ∑ j, (S.M c j * Hinv ((S.g j + S.MT r j) / S.mu)) * w c =
      S.primalResidual r (vOf S r) c * w c := by
    intro c
    unfold SaddleSystem.primalResidual
    rw [Mv_vOf]
    have hsum : ∑ j, (S.M c j * Hinv ((S.g j + S.MT r j) / S.mu)) * w c =
        (∑ j, S.M c j * Hinv ((S.g j + S.MT r j) / S.mu)) * w c := by
      rw [Finset.sum_mul]
    rw [hsum]
    ring
  have hLamRearr : ∑ j, Hinv ((S.g j + S.MT r j) / S.mu) * S.MT w j =
      ∑ c, (∑ j, (S.M c j * Hinv ((S.g j + S.MT r j) / S.mu)) * w c) := by
    simp only [SaddleSystem.MT]
    calc
      (∑ j, Hinv ((S.g j + S.MT r j) / S.mu) * ∑ c, S.M c j * w c)
          = ∑ j, ∑ c, Hinv ((S.g j + S.MT r j) / S.mu) * (S.M c j * w c) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ c, ∑ j, Hinv ((S.g j + S.MT r j) / S.mu) * (S.M c j * w c) :=
            Finset.sum_comm
      _ = ∑ c, (∑ j, (S.M c j * Hinv ((S.g j + S.MT r j) / S.mu)) * w c) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
  have hderEq : (∑ c, S.F r c * w c + S.mu * ∑ c, H (r c) * w c +
      ∑ j, Hinv ((S.g j + S.MT r j) / S.mu) * S.MT w j) =
      ∑ c, S.primalResidual r (vOf S r) c * w c := by
    rw [hLamRearr]
    have hphiPhi : ∑ c, S.F r c * w c + S.mu * ∑ c, H (r c) * w c =
        ∑ c, (S.F r c * w c + S.mu * (H (r c) * w c)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hphiPhi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact hcombine c
  rw [hderEq] at hsum
  rw [hfun]
  exact hsum


private lemma MT_sub (S : SaddleSystem) (r r' : Fin S.N → ℝ) (j : Fin S.p) :
    S.MT (r - r') j = S.MT r j - S.MT r' j := by
  unfold SaddleSystem.MT
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.sub_apply]
  ring

private lemma Mv_sub (S : SaddleSystem) (v v' : Fin S.p → ℝ) (c : Fin S.N) :
    S.Mv (v - v') c = S.Mv v c - S.Mv v' c := by
  unfold SaddleSystem.Mv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring

private lemma solution_unique (S : SaddleSystem) {r v r' v'}
    (h : S.IsSolution r v) (h' : S.IsSolution r' v') :
    r = r' ∧ v = v' := by
  obtain ⟨hrDom, hrprice, hrprimal⟩ := h
  obtain ⟨hr'Dom, hr'price, hr'primal⟩ := h'
  let dr : Fin S.N → ℝ := r - r'
  let dv : Fin S.p → ℝ := v - v'
  have hpriceDiff : ∀ j, S.MT dr j + S.mu * (H (v j) - H (v' j)) = 0 := by
    intro j
    have h1 := hrprice j
    have h2 := hr'price j
    unfold SaddleSystem.priceResidual at h1 h2
    have hmtd : S.MT dr j = S.MT r j - S.MT r' j := by
      dsimp [dr]
      exact MT_sub S r r' j
    linarith
  have hprimalDiff : ∀ c, S.Mv dv c =
      (S.F r c - S.F r' c) + S.mu * (H (r c) - H (r' c)) := by
    intro c
    have h1 := hrprimal c
    have h2 := hr'primal c
    unfold SaddleSystem.primalResidual at h1 h2
    have hmvd : S.Mv dv c = S.Mv v c - S.Mv v' c := by
      dsimp [dv]
      exact Mv_sub S v v' c
    rw [hmvd]
    linarith
  have hswap : ∑ j, S.MT dr j * dv j = ∑ c, dr c * S.Mv dv c := by
    unfold SaddleSystem.MT SaddleSystem.Mv
    calc
      ∑ j, (∑ c, S.M c j * dr c) * dv j
          = ∑ j, ∑ c, (S.M c j * dr c) * dv j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ c, ∑ j, (S.M c j * dr c) * dv j := Finset.sum_comm
      _ = ∑ c, dr c * ∑ j, S.M c j * dv j := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
  let A : ℝ := ∑ c, (S.F r c - S.F r' c) * (r c - r' c)
  let B : ℝ := ∑ c, (H (r c) - H (r' c)) * (r c - r' c)
  let C : ℝ := ∑ j, (H (v j) - H (v' j)) * (v j - v' j)
  have hA : 0 ≤ A := S.F_mono r r' hrDom hr'Dom
  have hBterm : ∀ c, 0 ≤ (H (r c) - H (r' c)) * (r c - r' c) := by
    intro c
    rcases le_total (r c) (r' c) with hle | hle
    · have hHle : H (r c) ≤ H (r' c) := H_strictMono.monotone hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hHge : H (r' c) ≤ H (r c) := H_strictMono.monotone hle
      exact mul_nonneg (by linarith) (by linarith)
  have hCterm : ∀ j, 0 ≤ (H (v j) - H (v' j)) * (v j - v' j) := by
    intro j
    rcases le_total (v j) (v' j) with hle | hle
    · have hHle : H (v j) ≤ H (v' j) := H_strictMono.monotone hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hHge : H (v' j) ≤ H (v j) := H_strictMono.monotone hle
      exact mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ B := Finset.sum_nonneg fun c _ => hBterm c
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => hCterm j
  have hEq : ∑ j, S.MT dr j * dv j = A + S.mu * B := by
    rw [hswap]
    calc
      ∑ c, dr c * S.Mv dv c
          = ∑ c, dr c * ((S.F r c - S.F r' c) + S.mu * (H (r c) - H (r' c))) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hprimalDiff c]
      _ = A + S.mu * B := by
            simp only [A, B, dr, dv, Pi.sub_apply]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            ring
  have htotal1 : (∑ j, S.MT dr j * dv j) +
      S.mu * (∑ j, (H (v j) - H (v' j)) * dv j) = 0 := by
    have hzero : ∀ j, S.MT dr j * dv j + S.mu * ((H (v j) - H (v' j)) * dv j) = 0 := by
      intro j
      have h1 := hpriceDiff j
      calc
        S.MT dr j * dv j + S.mu * ((H (v j) - H (v' j)) * dv j)
            = (S.MT dr j + S.mu * (H (v j) - H (v' j))) * dv j := by ring
        _ = 0 := by rw [h1]; ring
    have hs := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) => hzero j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    exact hs
  have hCrel : ∑ j, (H (v j) - H (v' j)) * dv j = C := by
    simp [C, dv]
  have htotal : A + S.mu * (B + C) = 0 := by
    rw [hEq, hCrel] at htotal1
    have hring : A + S.mu * (B + C) = (A + S.mu * B) + S.mu * C := by ring
    linarith
  have hmuBC_nonneg : 0 ≤ S.mu * (B + C) :=
    mul_nonneg (le_of_lt S.mu_pos) (add_nonneg hB hC)
  have hAzero : A = 0 := by linarith
  have hmuBCzero : S.mu * (B + C) = 0 := by linarith
  have hBCzero : B + C = 0 :=
    (mul_eq_zero.mp hmuBCzero).resolve_left (ne_of_gt S.mu_pos)
  have hBzero : B = 0 := by linarith
  have hBtermzero : ∀ c ∈ Finset.univ, (H (r c) - H (r' c)) * (r c - r' c) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hBterm c).mp hBzero
  have hrc : ∀ c, r c = r' c := by
    intro c
    have ht := hBtermzero c (Finset.mem_univ c)
    rcases mul_eq_zero.mp ht with hH | hr
    · exact H_strictMono.injective (sub_eq_zero.mp hH)
    · exact sub_eq_zero.mp hr
  have hreq : r = r' := funext hrc
  have hvc : ∀ j, v j = v' j := by
    intro j
    have h1 := hrprice j
    have h2 := hr'price j
    unfold SaddleSystem.priceResidual at h1 h2
    rw [← hreq] at h2
    have hprod : S.mu * (H (v j) - H (v' j)) = 0 := by linarith
    have hsub := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt S.mu_pos)
    exact H_strictMono.injective (sub_eq_zero.mp hsub)
  exact ⟨hreq, funext hvc⟩

private lemma dom_open (S : SaddleSystem) : IsOpen {r : Fin S.N → ℝ | S.Dom r} := by
  have h : {r : Fin S.N → ℝ | S.Dom r} = ⋂ c, {r : Fin S.N → ℝ | S.lo c < r c} := by
    ext r
    simp [SaddleSystem.Dom]
  rw [h]
  exact isOpen_iInter_of_finite fun c => isOpen_lt continuous_const (continuous_apply c)

private lemma psi_continuousOn_dom (S : SaddleSystem) {φ : (Fin S.N → ℝ) → ℝ}
    (hφ : S.Potential φ) :
    ContinuousOn (Psi S φ) {r : Fin S.N → ℝ | S.Dom r} := by
  have hPhidiff : Differentiable ℝ (Phi : (Fin S.N → ℝ) → ℝ) :=
    fun x => (HasGradientAt_Phi x).differentiableAt
  have hMTcont : Continuous (fun x : Fin S.N → ℝ => fun j : Fin S.p => S.MT x j) := by
    refine continuous_pi fun j => ?_
    unfold SaddleSystem.MT
    refine continuous_finset_sum _ fun c _ => ?_
    exact continuous_const.mul (continuous_apply c)
  have hLamsum : Continuous (fun x : Fin S.N → ℝ =>
      ∑ j, Lam S.mu (S.g j + S.MT x j)) := by
    refine continuous_finset_sum _ fun j _ => ?_
    exact (Lam_continuous S.mu).comp
      (continuous_const.add ((continuous_apply j).comp hMTcont))
  intro r hr
  have hphi : ContinuousAt φ r := (hφ.grad r hr).continuousAt
  have h1 : ContinuousAt (fun x : Fin S.N → ℝ => φ x) r := hphi
  have h2 : ContinuousAt (fun x : Fin S.N → ℝ => S.mu * Phi x) r :=
    (continuous_const.mul hPhidiff.continuous).continuousAt
  have h3 : ContinuousAt (fun x : Fin S.N → ℝ =>
      ∑ j, Lam S.mu (S.g j + S.MT x j)) r := hLamsum.continuousAt
  have hfun : Psi S φ =
      ((fun x : Fin S.N → ℝ => φ x) + fun x => S.mu * Phi x) +
        fun x => ∑ j, Lam S.mu (S.g j + S.MT x j) := by
    funext x
    simp [Psi, Pi.add_apply]
  have hcont : ContinuousAt (Psi S φ) r := by
    rw [hfun]
    exact (h1.add h2).add h3
  exact hcont.continuousWithinAt

-- Sketch (paper §4): for fixed r, the price equation g_j + (Mᵀr)_j + µH(v_j) = 0 has the unique
-- solution v_j(r) = Hinv(−(g_j + (Mᵀr)_j)/µ) (`H_Hinv`). Substituting, (5) becomes the gradient
-- equation of Ψ(r) = φ(r) + µΦ(r) + Σ_j Λ((g + Mᵀr)_j), where Λ(s) := µ·Φ₁^*(s/µ)-type term with
-- Λ' (s) = Hinv(s/µ)·… — concretely define Λ(s) := ∫₀ˢ Hinv(t/µ) dt (convex, ≥ 0, derivative
-- Hinv(s/µ)). Then ∇Ψ(r)_c = F(r)_c + µH(r_c) + Σ_j M c j Hinv((g+Mᵀr)_j/µ)
-- = primal residual at (r, v(r)) (with v(r) = −Hinv((g + Mᵀr)/µ)… check signs carefully and
-- adjust Λ accordingly). Ψ is strictly convex on Dom (µΦ strictly convex; φ, Λ∘affine convex),
-- coercive: affine lower bound + Φ superlinear (`Phi1_superlinear`) beats it at infinity, and the
-- barrier keeps minimizing sequences away from the boundary. So the sublevel set
-- {r ∈ Dom | Ψ r ≤ Ψ 0} is compact and inside Dom; a minimizer exists (`IsCompact.exists_isMinOn`),
-- its gradient vanishes (`IsLocalMin.hasFDerivAt_eq_zero` on the open Dom), giving a solution.
-- Uniqueness from strict convexity (or from strict monotonicity of the residual map: two
-- solutions give ⟨F r − F r', r − r'⟩ + µ⟨H r − H r', r − r'⟩ + µ⟨H v − H v', v − v'⟩ = 0, each
-- term ≥ 0 and the H terms > 0 unless equal).
/-- Paper §4: the regularized system Eq. (5) has a unique solution in the domain. -/
theorem exists_unique_solution {φ : (Fin S.N → ℝ) → ℝ} (hφ : S.Potential φ) :
    ∃! rv : (Fin S.N → ℝ) × (Fin S.p → ℝ), S.IsSolution rv.1 rv.2 := by
  classical
  obtain ⟨a0, b0, hb0⟩ := hφ.affine_lb
  obtain ⟨abar, bbar, hbar⟩ := hφ.barrier
  let C0 : ℝ := Psi S φ 0
  let K : Set (Fin S.N → ℝ) :=
    {r | S.Dom r ∧ Psi S φ r ≤ Psi S φ 0}
  have h0Dom : S.Dom (0 : Fin S.N → ℝ) := fun c => by
    simpa using S.lo_neg c
  have h0K : (0 : Fin S.N → ℝ) ∈ K := ⟨h0Dom, le_rfl⟩
  have hPsi_lb : ∀ r, S.Dom r →
      a0 + ∑ c, (b0 c * r c + S.mu * Phi1 (r c)) ≤ Psi S φ r := by
    intro r hr
    have hφlb := hb0 r hr
    have hPhi_nn : 0 ≤ S.mu * Phi r := by
      have hsum : 0 ≤ ∑ c, Phi1 (r c) :=
        Finset.sum_nonneg fun c _ => Phi1_nonneg (r c)
      have hPhi_eq : Phi r = ∑ c, Phi1 (r c) := rfl
      rw [hPhi_eq]
      exact mul_nonneg (le_of_lt S.mu_pos) hsum
    have hLam_nn : 0 ≤ ∑ j, Lam S.mu (S.g j + S.MT r j) :=
      Finset.sum_nonneg fun j _ => Lam_nonneg S.mu_pos (S.g j + S.MT r j)
    have hsplit : ∑ c, (b0 c * r c + S.mu * Phi1 (r c)) =
        (∑ c, b0 c * r c) + S.mu * Phi r := by
      rw [Phi, Finset.mul_sum, Finset.sum_add_distrib]
    unfold Psi
    linarith
  obtain ⟨U, hUnn, hUbound⟩ :=
    exists_coord_upper_bound (N := S.N) (mu := S.mu) S.mu_pos b0 (C0 - a0)
  have hK_U : ∀ r ∈ K, ∀ c, r c ≤ U c := by
    intro r hrK c
    apply hUbound r
    have h1 := hPsi_lb r hrK.1
    have h2 : Psi S φ r ≤ C0 := hrK.2
    linarith
  let Kb : Fin S.N → ℝ := fun c => min (bbar c * S.lo c) (bbar c * U c)
  let Lb : ℝ := ∑ c, Kb c
  have hLb_le : ∀ r ∈ K, Lb ≤ ∑ c, bbar c * r c := by
    intro r hrK
    refine Finset.sum_le_sum fun c _ => ?_
    dsimp [Kb]
    by_cases hbc : 0 ≤ bbar c
    · have hlo : bbar c * S.lo c ≤ bbar c * r c :=
        mul_le_mul_of_nonneg_left (le_of_lt (hrK.1 c)) hbc
      exact le_trans (min_le_left _ _) hlo
    · have hbc' : bbar c ≤ 0 := le_of_not_ge hbc
      have hUc := hK_U r hrK c
      have hle : bbar c * U c ≤ bbar c * r c :=
        mul_le_mul_of_nonpos_left hUc hbc'
      exact le_trans (min_le_right _ _) hle
  let M : ℝ := C0 - abar - Lb + 1
  obtain ⟨ε, hεpos, hε⟩ := hbar M
  have hK_lower : ∀ r ∈ K, ∀ c, S.lo c + ε ≤ r c := by
    intro r hrK c
    by_contra hnot
    have hlt : r c < S.lo c + ε := lt_of_not_ge hnot
    have hbar_lb := hε r hrK.1 ⟨c, hlt⟩
    have hphi_le : φ r ≤ Psi S φ r := by
      unfold Psi
      have hmu : 0 ≤ S.mu * Phi r := by
        have hsum : 0 ≤ ∑ c', Phi1 (r c') :=
          Finset.sum_nonneg fun c' _ => Phi1_nonneg (r c')
        have hPhi_eq : Phi r = ∑ c', Phi1 (r c') := rfl
        rw [hPhi_eq]
        exact mul_nonneg (le_of_lt S.mu_pos) hsum
      have hLam : 0 ≤ ∑ j, Lam S.mu (S.g j + S.MT r j) :=
        Finset.sum_nonneg fun j _ => Lam_nonneg S.mu_pos (S.g j + S.MT r j)
      linarith
    have hsum_ge := hLb_le r hrK
    have hM_le : C0 + 1 ≤ M + abar + ∑ c', bbar c' * r c' := by
      dsimp [M]
      linarith
    linarith [hrK.2, hphi_le, hbar_lb, hM_le]
  let Cc : Set (Fin S.N → ℝ) :=
    {r | ∀ c, S.lo c + ε ≤ r c ∧ r c ≤ U c}
  have hKsubC : ∀ r ∈ K, r ∈ Cc := fun r hr c =>
    ⟨hK_lower r hr c, hK_U r hr c⟩
  have h0C : (0 : Fin S.N → ℝ) ∈ Cc := hKsubC 0 h0K
  have hCcompact : IsCompact Cc := by
    have heq : Cc = Set.univ.pi (fun c => Set.Icc (S.lo c + ε) (U c)) := by
      ext r
      simp [Cc, Pi.le_def, forall_and]
    rw [heq]
    exact isCompact_univ_pi fun c => isCompact_Icc
  have hCdom : ∀ r ∈ Cc, S.Dom r := by
    intro r hr c
    have h := (hr c).1
    have := hεpos
    linarith
  have hPsi_contC : ContinuousOn (Psi S φ) Cc :=
    (psi_continuousOn_dom S hφ).mono hCdom
  obtain ⟨rstar, hrstarC, hminC⟩ :=
    hCcompact.exists_isMinOn ⟨0, h0C⟩ hPsi_contC
  have hstarDom : S.Dom rstar := hCdom rstar hrstarC
  have hglobal : ∀ r, S.Dom r → Psi S φ rstar ≤ Psi S φ r := by
    intro r hr
    by_cases hle : Psi S φ r ≤ Psi S φ 0
    · have hrK : r ∈ K := ⟨hr, hle⟩
      exact hminC (hKsubC r hrK)
    · have hgt : Psi S φ 0 < Psi S φ r := lt_of_not_ge hle
      have hle0 : Psi S φ rstar ≤ Psi S φ 0 := hminC h0C
      linarith
  have hlocalMin : ∀ w : Fin S.N → ℝ,
      IsLocalMin (fun t : ℝ => Psi S φ (rstar + t • w)) 0 := by
    intro w
    have hopen := dom_open S
    have hcont : Continuous (fun t : ℝ => rstar + t • w) := by
      have h1 : Continuous (fun t : ℝ => t • w) :=
        (continuous_id.smul continuous_const)
      exact continuous_const.add h1
    have hmem : rstar + (0 : ℝ) • w ∈ {r : Fin S.N → ℝ | S.Dom r} := by
      simpa using hstarDom
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), rstar + t • w ∈ {r : Fin S.N → ℝ | S.Dom r} :=
      (hopen.preimage hcont).mem_nhds hmem
    filter_upwards [hev] with t ht
    simp only [zero_smul, add_zero]
    exact hglobal (rstar + t • w) ht
  have hres : ∀ c, S.primalResidual rstar (vOf S rstar) c = 0 := by
    intro c
    let w : Fin S.N → ℝ := Pi.single c (1 : ℝ)
    have hloc := hlocalMin w
    have hder := hasDerivAt_Psi_line S hφ hstarDom w
    have hzero := hloc.hasDerivAt_eq_zero hder
    have hsum : ∑ c', S.primalResidual rstar (vOf S rstar) c' * w c' =
        S.primalResidual rstar (vOf S rstar) c := by
      dsimp [w]
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb
        simp [Pi.single_apply, hb]
      · intro hc
        simp at hc
    rw [hsum] at hzero
    exact hzero
  let vstar : Fin S.p → ℝ := vOf S rstar
  have hprice : ∀ j, S.priceResidual rstar vstar j = 0 := by
    intro j
    unfold SaddleSystem.priceResidual
    have hHv : H (vstar j) = -(S.g j + S.MT rstar j) / S.mu := H_vOf S rstar j
    rw [hHv]
    field_simp [ne_of_gt S.mu_pos]
    ring
  have hsol : S.IsSolution rstar vstar := ⟨hstarDom, hprice, hres⟩
  refine ⟨(rstar, vstar), hsol, ?_⟩
  rintro ⟨r', v'⟩ hr'v'
  have huniq := solution_unique S hsol hr'v'
  exact Prod.ext huniq.1.symm huniq.2.symm


private lemma exists_finset_upper_bound {N : ℕ} {mu : ℝ} (hmu : 0 < mu)
    (b : Fin N → ℝ) (B : Finset (Fin N)) (C : ℝ) :
    ∃ U : Fin N → ℝ, (∀ c, 0 ≤ U c) ∧
      ∀ r : Fin N → ℝ,
        (∑ c ∈ B, (b c * r c + mu * Phi1 (r c))) ≤ C → ∀ c ∈ B, r c ≤ U c := by
  classical
  have hlow : ∀ c : Fin N, ∃ m : ℝ, ∀ s : ℝ, m ≤ b c * s + mu * Phi1 s := by
    intro c
    obtain ⟨m, hm⟩ := affine_phi_bounded_below (mu := mu) (b := b c) hmu
    exact ⟨m, fun s => by simpa [add_comm, mul_comm] using hm s⟩
  choose m hm using hlow
  have hN : ∀ c : Fin N, ∃ Nc : ℝ, ∀ s : ℝ, Nc ≤ s →
      (C - ∑ c' ∈ B.erase c, m c') + 1 ≤ b c * s + mu * Phi1 s := by
    intro c
    have htop : Tendsto (fun s : ℝ => mu * Phi1 s + b c * s) atTop atTop :=
      tendsto_phi_lin_atTop (mu := mu) (b := b c) hmu
    obtain ⟨Nc, hNc⟩ :=
      (Filter.tendsto_atTop_atTop.mp htop) (C - ∑ c' ∈ B.erase c, m c' + 1)
    exact ⟨Nc, fun s hs => by
      have := hNc s hs
      simpa [add_comm, mul_comm] using this⟩
  choose Nc hNc using hN
  refine ⟨fun c => max (Nc c) 0, fun c => le_max_right _ _, fun r hsum c hcB => ?_⟩
  by_contra hle
  have hlt : max (Nc c) 0 < r c := lt_of_not_ge hle
  have hNcle : Nc c ≤ r c := le_trans (le_max_left _ _) (le_of_lt hlt)
  have hc_ge := hNc c (r c) hNcle
  have hsplit : ∑ c' ∈ B, (b c' * r c' + mu * Phi1 (r c')) =
      (b c * r c + mu * Phi1 (r c)) +
        ∑ c' ∈ B.erase c, (b c' * r c' + mu * Phi1 (r c')) := by
    exact (Finset.add_sum_erase B
      (fun c' => b c' * r c' + mu * Phi1 (r c')) hcB).symm
  have hother : ∑ c' ∈ B.erase c, m c' ≤
      ∑ c' ∈ B.erase c, (b c' * r c' + mu * Phi1 (r c')) :=
    Finset.sum_le_sum fun c' _ => hm c' (r c')
  have : C + 1 ≤ ∑ c' ∈ B, (b c' * r c' + mu * Phi1 (r c')) := by
    rw [hsplit]
    linarith
  linarith

private lemma blockResponse_unique (S : SaddleSystem) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {i : Fin S.q} {r1 r2 : Fin S.N → ℝ}
    (h1 : S.IsBlockResponse r v i r1) (h2 : S.IsBlockResponse r v i r2)
    (hRpos : 0 < S.blockRate r v i) : r1 = r2 := by
  classical
  let R : ℝ := S.blockRate r v i
  let B : Finset (Fin S.N) := Finset.univ.filter (fun c => S.blk c = i)
  have hrel : ∀ c ∈ B,
      (S.F r1 c - S.F r2 c) * (r1 c - r2 c) =
        -R * ((H (r1 c) - H (r2 c)) * (r1 c - r2 c)) := by
    intro c hcB
    have hblk : S.blk c = i := by simpa [B] using hcB
    have e1 := h1.2.2 c hblk
    have e2 := h2.2.2 c hblk
    have hH : H (r1 c) - H (r2 c) +
        (S.F r1 c - S.F r2 c) / R = 0 := by
      dsimp [R]
      have hB : S.blockRate r v i ≠ 0 := ne_of_gt hRpos
      have hsub : H (r1 c) + S.F r1 c / S.blockRate r v i =
          H (r2 c) + S.F r2 c / S.blockRate r v i := by linarith [e1, e2]
      have hcalc : H (r1 c) - H (r2 c) +
          (S.F r1 c - S.F r2 c) / S.blockRate r v i =
          (H (r1 c) + S.F r1 c / S.blockRate r v i) -
          (H (r2 c) + S.F r2 c / S.blockRate r v i) := by
        field_simp [hB]
        ring
      rw [hcalc]
      linarith
    have hRne : R ≠ 0 := ne_of_gt hRpos
    have hF : S.F r1 c - S.F r2 c = -R * (H (r1 c) - H (r2 c)) := by
      have := hH
      field_simp [hRne] at this
      linarith
    rw [hF]
    ring
  have hHterm : ∀ c, 0 ≤ (H (r1 c) - H (r2 c)) * (r1 c - r2 c) := by
    intro c
    rcases le_total (r1 c) (r2 c) with hle | hle
    · have hHle : H (r1 c) ≤ H (r2 c) := H_strictMono.monotone hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hHge : H (r2 c) ≤ H (r1 c) := H_strictMono.monotone hle
      exact mul_nonneg (by linarith) (by linarith)
  have hBnonneg : 0 ≤ ∑ c ∈ B, (H (r1 c) - H (r2 c)) * (r1 c - r2 c) :=
    Finset.sum_nonneg fun c _ => hHterm c
  have hsum_nonneg : 0 ≤ ∑ c, (S.F r1 c - S.F r2 c) * (r1 c - r2 c) :=
    S.F_mono r1 r2 h1.1 h2.1
  have hsumB : ∑ c ∈ B, (S.F r1 c - S.F r2 c) * (r1 c - r2 c) =
      ∑ c, (S.F r1 c - S.F r2 c) * (r1 c - r2 c) := by
    symm
    have hsdiff := Finset.sum_sdiff (Finset.subset_univ B)
      (f := fun c => (S.F r1 c - S.F r2 c) * (r1 c - r2 c))
    have h0 : ∑ c ∈ Finset.univ \ B,
        (S.F r1 c - S.F r2 c) * (r1 c - r2 c) = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hcnot : c ∉ B := (Finset.mem_sdiff.mp hc).2
      have hne : S.blk c ≠ i := by
        intro hblk
        apply hcnot
        simp [B, hblk]
      have hoff1 := h1.2.1 c hne
      have hoff2 := h2.2.1 c hne
      rw [hoff1, hoff2]
      ring
    linarith
  have hsum_eq : ∑ c ∈ B, (S.F r1 c - S.F r2 c) * (r1 c - r2 c) =
      -R * ∑ c ∈ B, (H (r1 c) - H (r2 c)) * (r1 c - r2 c) := by
    calc
      ∑ c ∈ B, (S.F r1 c - S.F r2 c) * (r1 c - r2 c)
          = ∑ c ∈ B, -R * ((H (r1 c) - H (r2 c)) * (r1 c - r2 c)) :=
            Finset.sum_congr rfl fun c hc => hrel c hc
      _ = -R * ∑ c ∈ B, (H (r1 c) - H (r2 c)) * (r1 c - r2 c) := by
            rw [Finset.mul_sum]
  have hBsum_nonneg : 0 ≤ ∑ c ∈ B, (S.F r1 c - S.F r2 c) * (r1 c - r2 c) := by
    rw [hsumB]
    exact hsum_nonneg
  have hneg_nonneg : 0 ≤ -R * ∑ c ∈ B, (H (r1 c) - H (r2 c)) * (r1 c - r2 c) := by
    rw [← hsum_eq]
    exact hBsum_nonneg
  have hle0 : -R * ∑ c ∈ B, (H (r1 c) - H (r2 c)) * (r1 c - r2 c) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hBnonneg
  have hzero : -R * ∑ c ∈ B, (H (r1 c) - H (r2 c)) * (r1 c - r2 c) = 0 :=
    le_antisymm hle0 hneg_nonneg
  have hBzero : ∑ c ∈ B, (H (r1 c) - H (r2 c)) * (r1 c - r2 c) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (by linarith)
  have htermzero : ∀ c ∈ B, (H (r1 c) - H (r2 c)) * (r1 c - r2 c) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hHterm c).mp hBzero
  funext c
  by_cases hblk : S.blk c = i
  · have hcB : c ∈ B := by simp [B, hblk]
    have ht := htermzero c hcB
    rcases mul_eq_zero.mp ht with hH | hrd
    · exact H_strictMono.injective (sub_eq_zero.mp hH)
    · exact sub_eq_zero.mp hrd
  · have hoff1 := h1.2.1 c hblk
    have hoff2 := h2.2.1 c hblk
    rw [hoff1, hoff2]

private lemma hasDerivAt_blockG_line (S : SaddleSystem) {φ : (Fin S.N → ℝ) → ℝ}
    (hφ : S.Potential φ) {r : Fin S.N → ℝ} (i : Fin S.q) (hr : S.Dom r)
    (R : ℝ) (rhs : Fin S.N → ℝ) (w : Fin S.N → ℝ)
    (hwOff : ∀ c, S.blk c ≠ i → w c = 0) :
    HasDerivAt (fun t : ℝ => φ (r + t • w) +
        R * (∑ c ∈ Finset.univ.filter (fun c => S.blk c = i), Phi1 ((r + t • w) c)) -
        ∑ c ∈ Finset.univ.filter (fun c => S.blk c = i),
          (R * rhs c) * ((r + t • w) c))
      (∑ c ∈ Finset.univ.filter (fun c => S.blk c = i),
        (S.F r c + R * H (r c) - R * rhs c) * w c) 0 := by
  classical
  let B : Finset (Fin S.N) := Finset.univ.filter (fun c => S.blk c = i)
  have hφline := hasDerivAt_phi_line (S := S) hφ hr w
  have hcoord : ∀ c : Fin S.N,
      HasDerivAt (fun t : ℝ => (r + t • w) c) (w c) 0 := by
    intro c
    have h1 : HasDerivAt (fun t : ℝ => t * w c) (w c) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (w c)
    have h2 : HasDerivAt (fun t : ℝ => r c + t * w c) (w c) 0 :=
      h1.const_add (r c)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h2
  have hPhiCoord : ∀ c : Fin S.N,
      HasDerivAt (fun t : ℝ => Phi1 ((r + t • w) c)) (H (r c) * w c) 0 := by
    intro c
    have hcomp := HasDerivAt.comp_of_eq (0 : ℝ) (Phi1_deriv (r c)) (hcoord c) (by simp)
    simpa [Function.comp_def, mul_comm] using hcomp
  have hPhiSum : HasDerivAt (fun t : ℝ => ∑ c ∈ B, Phi1 ((r + t • w) c))
      (∑ c ∈ B, H (r c) * w c) 0 := by
    refine HasDerivAt.fun_sum (u := B) ?_
    intro c _
    exact hPhiCoord c
  have hPhiSumR : HasDerivAt (fun t : ℝ => R * (∑ c ∈ B, Phi1 ((r + t • w) c)))
      (R * (∑ c ∈ B, H (r c) * w c)) 0 := by
    simpa using hPhiSum.const_mul R
  have hLinCoord : ∀ c : Fin S.N, HasDerivAt
      (fun t : ℝ => (R * rhs c) * ((r + t • w) c)) ((R * rhs c) * w c) 0 := by
    intro c
    exact (hcoord c).const_mul (R * rhs c)
  have hLinSum : HasDerivAt
      (fun t : ℝ => ∑ c ∈ B, (R * rhs c) * ((r + t • w) c))
      (∑ c ∈ B, (R * rhs c) * w c) 0 := by
    refine HasDerivAt.fun_sum (u := B) ?_
    intro c _
    exact hLinCoord c
  have hcomb := (hφline.add hPhiSumR).sub hLinSum
  have hfun : (fun t : ℝ => φ (r + t • w) +
        R * (∑ c ∈ B, Phi1 ((r + t • w) c)) -
        ∑ c ∈ B, (R * rhs c) * ((r + t • w) c)) =
      ((fun t : ℝ => φ (r + t • w)) +
        fun t : ℝ => R * (∑ c ∈ B, Phi1 ((r + t • w) c))) -
        fun t : ℝ => ∑ c ∈ B, (R * rhs c) * ((r + t • w) c) := by
    funext t
    simp [Pi.add_apply, Pi.sub_apply]
  rw [hfun]
  have hFsum : ∑ c, S.F r c * w c = ∑ c ∈ B, S.F r c * w c := by
    symm
    have hsdiff := Finset.sum_sdiff (Finset.subset_univ B)
      (f := fun c => S.F r c * w c)
    have h0 : ∑ c ∈ Finset.univ \ B, S.F r c * w c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hcnot : c ∉ B := (Finset.mem_sdiff.mp hc).2
      have hne : S.blk c ≠ i := by
        intro hblk
        apply hcnot
        simp [B, hblk]
      simp [hwOff c hne]
    linarith
  have hderEq : ∑ c, S.F r c * w c + R * ∑ c ∈ B, H (r c) * w c -
      ∑ c ∈ B, (R * rhs c) * w c =
      ∑ c ∈ B, (S.F r c + R * H (r c) - R * rhs c) * w c := by
    rw [hFsum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hderEq] at hcomb
  exact hcomb

-- Sketch: same structure with only block i varying: minimize over r' (agreeing with r off block
-- i, in Dom) the function φ(r')/R_i + Σ_{c∈i} (Φ₁(r'_c) − rhs_c · r'_c), where
-- rhs_c = H(r_c) + ((M v̂)_c − µH(r_c))/R_i. Strictly convex (Φ₁ strictly convex), coercive
-- (superlinear Φ₁ vs affine bound of φ restricted to the block), barrier at the boundary; the
-- gradient condition is Eq. (6). R_i > 0 when the block is nonempty (rates ≥ 200 b_i ≥ 200);
-- an empty block is trivial (r' = r). Uniqueness: strict monotonicity of H plus monotone F.
/-- Paper §5.2: every block has a unique exact response (Eq. (6)) from any state with
`r` in the domain. -/
theorem exists_unique_blockResponse {φ : (Fin S.N → ℝ) → ℝ} (hφ : S.Potential φ)
    {r : Fin S.N → ℝ} (hr : S.Dom r) (v : Fin S.p → ℝ) (i : Fin S.q) :
    ∃! r', S.IsBlockResponse r v i r' := by
  classical
  by_cases hnempty : ∃ c : Fin S.N, S.blk c = i
  · obtain ⟨c0, hc0⟩ := hnempty
    obtain ⟨a0, b0, hb0⟩ := hφ.affine_lb
    obtain ⟨abar, bbar, hbar⟩ := hφ.barrier
    let R : ℝ := S.blockRate r v i
    have hRpos : 0 < R := by
      have hcardpos : 0 < (Finset.univ.filter fun c => S.blk c = i).card := by
        apply Finset.card_pos.mpr
        exact ⟨c0, by simp [hc0]⟩
      have hbpos : 0 < S.bCoef r i := by
        unfold SaddleSystem.bCoef
        have hcardcast : (0 : ℝ) <
            ((Finset.univ.filter fun c => S.blk c = i).card : ℝ) := by
          exact_mod_cast hcardpos
        have hsum : 0 ≤ ∑ c with S.blk c = i, |r c| :=
          Finset.sum_nonneg fun c _ => abs_nonneg _
        linarith
      have hFs : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
        Finset.sum_nonneg fun c _ => abs_nonneg _
      have hm : ∀ j : Fin S.p, 0 ≤ S.mBlock i j := fun j =>
        Finset.sum_nonneg fun c _ => abs_nonneg _
      have ha : ∀ j : Fin S.p, 0 < S.aCoef v j := fun j => by
        unfold SaddleSystem.aCoef
        linarith [abs_nonneg (v j)]
      have hsum2 : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hm j) (le_of_lt (ha j))
      have hbr : R = 200 * (S.bCoef r i +
          (∑ c with S.blk c = i, |S.F 0 c|) +
          ∑ j, S.mBlock i j * S.aCoef v j) := by
        dsimp [R]
        unfold SaddleSystem.blockRate
        ring
      rw [hbr]
      nlinarith [hbpos]
    let B : Finset (Fin S.N) := Finset.univ.filter (fun c => S.blk c = i)
    let rhs : Fin S.N → ℝ := fun c =>
      H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / R
    let G : (Fin S.N → ℝ) → ℝ := fun r' =>
      φ r' + R * (∑ c ∈ B, Phi1 (r' c)) - ∑ c ∈ B, (R * rhs c) * r' c
    let offsum : ℝ := ∑ c ∈ Finset.univ \ B, b0 c * r c
    let Cb : ℝ := G r - a0 - offsum
    let Kb : Set (Fin S.N → ℝ) :=
      {r' | S.Dom r' ∧ (∀ c, S.blk c ≠ i → r' c = r c) ∧ G r' ≤ G r}
    have hG_lb : ∀ r', S.Dom r' → (∀ c, S.blk c ≠ i → r' c = r c) →
        a0 + offsum + ∑ c ∈ B,
          ((b0 c - R * rhs c) * r' c + R * Phi1 (r' c)) ≤ G r' := by
      intro r' hr'Dom hr'Off
      have hφlb := hb0 r' hr'Dom
      have hsumsplit : ∑ c, b0 c * r' c =
          ∑ c ∈ B, b0 c * r' c + ∑ c ∈ Finset.univ \ B, b0 c * r' c := by
        have hs := Finset.sum_sdiff (Finset.subset_univ B)
          (f := fun c => b0 c * r' c)
        linarith
      have hoff_eq : ∑ c ∈ Finset.univ \ B, b0 c * r' c = offsum := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hcnot : c ∉ B := (Finset.mem_sdiff.mp hc).2
        have hne : S.blk c ≠ i := by
          intro hblk
          apply hcnot
          simp [B, hblk]
        rw [hr'Off c hne]
      have hcombine : ∑ c ∈ B, b0 c * r' c +
          (R * (∑ c ∈ B, Phi1 (r' c)) - ∑ c ∈ B, (R * rhs c) * r' c) =
          ∑ c ∈ B, ((b0 c - R * rhs c) * r' c + R * Phi1 (r' c)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      dsimp [G]
      linarith
    obtain ⟨U, hUnn, hUbound⟩ :=
      exists_finset_upper_bound (N := S.N) (mu := R) hRpos
        (fun c => b0 c - R * rhs c) B Cb
    have hKb_upper : ∀ r' ∈ Kb, ∀ c ∈ B, r' c ≤ U c := by
      intro r' hr'K c hcB
      refine hUbound r' ?_ c hcB
      have h1 := hG_lb r' hr'K.1 hr'K.2.1
      have h2 : G r' ≤ G r := hr'K.2.2
      dsimp [Cb]
      linarith
    let Lb : ℝ :=
      (∑ c ∈ B, min (bbar c * S.lo c) (bbar c * U c)) +
        ∑ c ∈ Finset.univ \ B, bbar c * r c
    have hLb_le : ∀ r' ∈ Kb, Lb ≤ ∑ c, bbar c * r' c := by
      intro r' hr'K
      have hsumsplit : ∑ c, bbar c * r' c =
          ∑ c ∈ B, bbar c * r' c +
            ∑ c ∈ Finset.univ \ B, bbar c * r' c := by
        have hs := Finset.sum_sdiff (Finset.subset_univ B)
          (f := fun c => bbar c * r' c)
        linarith
      have hBle : ∑ c ∈ B, min (bbar c * S.lo c) (bbar c * U c) ≤
          ∑ c ∈ B, bbar c * r' c := by
        refine Finset.sum_le_sum fun c hcB => ?_
        have hUpper := hKb_upper r' hr'K c hcB
        by_cases hbc : 0 ≤ bbar c
        · have hlo : bbar c * S.lo c ≤ bbar c * r' c :=
            mul_le_mul_of_nonneg_left (le_of_lt (hr'K.1 c)) hbc
          exact le_trans (min_le_left _ _) hlo
        · have hbc' : bbar c ≤ 0 := le_of_not_ge hbc
          have hle : bbar c * U c ≤ bbar c * r' c :=
            mul_le_mul_of_nonpos_left hUpper hbc'
          exact le_trans (min_le_right _ _) hle
      have hOffeq : ∑ c ∈ Finset.univ \ B, bbar c * r' c =
          ∑ c ∈ Finset.univ \ B, bbar c * r c := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hcnot : c ∉ B := (Finset.mem_sdiff.mp hc).2
        have hne : S.blk c ≠ i := by
          intro hblk
          apply hcnot
          simp [B, hblk]
        rw [hr'K.2.1 c hne]
      dsimp [Lb]
      linarith
    let Mphi : ℝ := G r +
      ∑ c ∈ B, max (R * rhs c * S.lo c) (R * rhs c * U c)
    have hPhi_ub : ∀ r' ∈ Kb, φ r' ≤ Mphi := by
      intro r' hr'K
      have hGle : G r' ≤ G r := hr'K.2.2
      have hPhi_nn : 0 ≤ ∑ c ∈ B, Phi1 (r' c) :=
        Finset.sum_nonneg fun c _ => Phi1_nonneg _
      have hlin_bound : ∑ c ∈ B, (R * rhs c) * r' c ≤
          ∑ c ∈ B, max (R * rhs c * S.lo c) (R * rhs c * U c) := by
        refine Finset.sum_le_sum fun c hcB => ?_
        have hUpper := hKb_upper r' hr'K c hcB
        let acoef : ℝ := R * rhs c
        have hc1 : acoef * r' c ≤ max (R * rhs c * S.lo c) (R * rhs c * U c) := by
          by_cases ha : 0 ≤ acoef
          · have hle : acoef * r' c ≤ acoef * U c :=
              mul_le_mul_of_nonneg_left hUpper ha
            exact le_trans hle (le_max_right _ _)
          · have ha' : acoef ≤ 0 := le_of_not_ge ha
            have hlo_le : S.lo c ≤ r' c := le_of_lt (hr'K.1 c)
            have hle : acoef * r' c ≤ acoef * S.lo c :=
              mul_le_mul_of_nonpos_left hlo_le ha'
            exact le_trans hle (le_max_left _ _)
        simpa [acoef] using hc1
      have hGunfold : G r' = φ r' + R * (∑ c ∈ B, Phi1 (r' c)) -
          ∑ c ∈ B, (R * rhs c) * r' c := rfl
      have hRsum_nn : 0 ≤ R * (∑ c ∈ B, Phi1 (r' c)) :=
        mul_nonneg (le_of_lt hRpos) hPhi_nn
      dsimp [Mphi]
      linarith
    let Mbar : ℝ := Mphi - abar - Lb + 1
    obtain ⟨ε, hεpos, hε⟩ := hbar Mbar
    have hKb_lower : ∀ r' ∈ Kb, ∀ c, S.lo c + ε ≤ r' c := by
      intro r' hr'K c
      by_contra hnot
      have hlt : r' c < S.lo c + ε := lt_of_not_ge hnot
      have hbar_lb := hε r' hr'K.1 ⟨c, hlt⟩
      have hsum_ge := hLb_le r' hr'K
      have hMle : Mphi + 1 ≤ Mbar + abar + ∑ c', bbar c' * r' c' := by
        dsimp [Mbar]
        linarith
      have hphi_ub := hPhi_ub r' hr'K
      linarith
    let Box : Set (Fin S.N → ℝ) :=
      Set.univ.pi (fun c => if h : S.blk c = i then
        Set.Icc (S.lo c + ε) (U c) else {r c})
    have hKb_box : ∀ r' ∈ Kb, r' ∈ Box := by
      intro r' hr'K
      intro c _
      by_cases hblk : S.blk c = i
      · simp only [dif_pos hblk]
        exact ⟨hKb_lower r' hr'K c,
          hKb_upper r' hr'K c (by simp [B, hblk])⟩
      · simp only [dif_neg hblk]
        exact Set.mem_singleton_iff.mpr (hr'K.2.1 c hblk)
    have hBox_dom : ∀ r' ∈ Box, S.Dom r' := by
      intro r' hr' c
      have hc := hr' c (Set.mem_univ c)
      by_cases hblk : S.blk c = i
      · have hmem : r' c ∈ Set.Icc (S.lo c + ε) (U c) := by
          simpa [Box, hblk] using hc
        have := hmem.1
        linarith
      · have hmem : r' c ∈ ({r c} : Set ℝ) := by
          simpa [Box, hblk] using hc
        have heq : r' c = r c := Set.mem_singleton_iff.mp hmem
        rw [heq]
        exact hr c
    have hBox_compact : IsCompact Box := by
      have hEach : ∀ c : Fin S.N, IsCompact
          (if h : S.blk c = i then Set.Icc (S.lo c + ε) (U c) else {r c}) := by
        intro c
        by_cases hblk : S.blk c = i
        · simp only [dif_pos hblk]
          exact isCompact_Icc
        · simp only [dif_neg hblk]
          exact isCompact_singleton
      have := isCompact_univ_pi hEach
      simpa [Box] using this
    have hrKb : r ∈ Kb := ⟨hr, fun c _ => rfl, le_rfl⟩
    have hrBox : r ∈ Box := hKb_box r hrKb
    have hGcont : ContinuousOn G Box := by
      intro r' hr'
      have hr'Dom : S.Dom r' := hBox_dom r' hr'
      have hphi : ContinuousAt (fun x : Fin S.N → ℝ => φ x) r' :=
        (hφ.grad r' hr'Dom).continuousAt
      have hPhiSumCont : Continuous (fun x : Fin S.N → ℝ =>
          ∑ c ∈ B, Phi1 (x c)) := by
        refine continuous_finsetSum B fun c _ => ?_
        exact Phi1_continuous.comp (continuous_apply c)
      have hPhiTerm : ContinuousAt (fun x : Fin S.N → ℝ =>
          R * (∑ c ∈ B, Phi1 (x c))) r' :=
        (continuous_const.mul hPhiSumCont).continuousAt
      have hLinCont : Continuous (fun x : Fin S.N → ℝ =>
          ∑ c ∈ B, (R * rhs c) * x c) := by
        refine continuous_finsetSum B fun c _ => ?_
        exact continuous_const.mul (continuous_apply c)
      have hLinTerm : ContinuousAt (fun x : Fin S.N → ℝ =>
          ∑ c ∈ B, (R * rhs c) * x c) r' := hLinCont.continuousAt
      have hGfun : G = ((fun x : Fin S.N → ℝ => φ x) +
          fun x => R * (∑ c ∈ B, Phi1 (x c))) -
          fun x => ∑ c ∈ B, (R * rhs c) * x c := by
        funext x
        simp [G, Pi.add_apply, Pi.sub_apply]
      have hcont : ContinuousAt G r' := by
        rw [hGfun]
        exact (hphi.add hPhiTerm).sub hLinTerm
      exact hcont.continuousWithinAt
    obtain ⟨rstar, hrstarBox, hminBox⟩ :=
      hBox_compact.exists_isMinOn ⟨r, hrBox⟩ hGcont
    have hstarDom : S.Dom rstar := hBox_dom rstar hrstarBox
    have hstarOff : ∀ c, S.blk c ≠ i → rstar c = r c := by
      intro c hne
      have hc := hrstarBox c (Set.mem_univ c)
      have hblk : ¬ S.blk c = i := hne
      have hmem : rstar c ∈ ({r c} : Set ℝ) := by
        simpa [Box, hblk] using hc
      exact Set.mem_singleton_iff.mp hmem
    have hglobal : ∀ r', S.Dom r' → (∀ c, S.blk c ≠ i → r' c = r c) →
        G rstar ≤ G r' := by
      intro r' hr'Dom hr'Off
      by_cases hle : G r' ≤ G r
      · have hr'K : r' ∈ Kb := ⟨hr'Dom, hr'Off, hle⟩
        exact hminBox (hKb_box r' hr'K)
      · have hgt : G r < G r' := lt_of_not_ge hle
        have hle0 : G rstar ≤ G r := hminBox hrBox
        linarith
    have hlocalG : ∀ w : Fin S.N → ℝ, (∀ c, S.blk c ≠ i → w c = 0) →
        IsLocalMin (fun t : ℝ => G (rstar + t • w)) 0 := by
      intro w hwOff
      have hopen := dom_open S
      have hcontline : Continuous (fun t : ℝ => rstar + t • w) := by
        have h1 : Continuous (fun t : ℝ => t • w) :=
          continuous_id.smul continuous_const
        exact continuous_const.add h1
      have hmem : rstar + (0 : ℝ) • w ∈ {x : Fin S.N → ℝ | S.Dom x} := by
        simpa using hstarDom
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
          rstar + t • w ∈ {x : Fin S.N → ℝ | S.Dom x} :=
        (hopen.preimage hcontline).mem_nhds hmem
      filter_upwards [hev] with t ht
      have hofft : ∀ c, S.blk c ≠ i → (rstar + t • w) c = r c := by
        intro c hc
        have hw := hwOff c hc
        have hs := hstarOff c hc
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, mul_zero, add_zero]
        exact hs
      have hmin := hglobal (rstar + t • w) ht hofft
      simpa [zero_smul, add_zero] using hmin
    have hresp_cond : ∀ c, S.blk c = i →
        H (rstar c) + S.F rstar c / R = rhs c := by
      intro c hblk
      let w : Fin S.N → ℝ := Pi.single c (1 : ℝ)
      have hwOff : ∀ c', S.blk c' ≠ i → w c' = 0 := by
        intro c' hc'
        have hne : c' ≠ c := by
          intro h
          apply hc'
          rw [h]
          exact hblk
        simp [w, Pi.single_apply, hne]
      have hloc := hlocalG w hwOff
      have hder := hasDerivAt_blockG_line S hφ i hstarDom R rhs w hwOff
      have hzero := hloc.hasDerivAt_eq_zero hder
      have hsum : ∑ c' ∈ B,
          (S.F rstar c' + R * H (rstar c') - R * rhs c') * w c' =
          S.F rstar c + R * H (rstar c) - R * rhs c := by
        dsimp [B, w]
        rw [Finset.sum_filter]
        rw [Finset.sum_eq_single c]
        · simp [hblk]
        · intro c' _ hc'
          have hne : c ≠ c' := fun h => hc' h.symm
          simp [w, Pi.single_apply, hne]
        · intro hcnot
          simp at hcnot
      rw [hsum] at hzero
      have hRne : R ≠ 0 := ne_of_gt hRpos
      have h1 : S.F rstar c = R * rhs c - R * H (rstar c) := by linarith
      rw [h1]
      field_simp [hRne]
      ring
    have hresponse : S.IsBlockResponse r v i rstar := by
      refine ⟨hstarDom, hstarOff, fun c hblk => ?_⟩
      have := hresp_cond c hblk
      simpa [rhs, R] using this
    refine ⟨rstar, hresponse, ?_⟩
    intro r' hr'
    exact blockResponse_unique S hr' hresponse hRpos
  · have hAllNe : ∀ c : Fin S.N, S.blk c ≠ i := fun c hc => hnempty ⟨c, hc⟩
    refine ⟨r, ⟨hr, fun c _ => rfl, fun c hc => absurd hc (hAllNe c)⟩, ?_⟩
    intro r' hr'
    exact funext fun c => hr'.2.1 c (hAllNe c)

end BlockFlow.Rbcd.SaddleSystem

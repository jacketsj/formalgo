import BlockFlow.Ipm.Center
import BlockFlow.Ipm.Progress
import BlockFlow.Gen.Curvature

/-!
# Starting point and center cost bounds (paper §6 "Proof of Theorem 1.1"), tasks P10a + P10b

* `liftStart`: the supplied strictly feasible flow `f⁰`, with slacks and loads, as `X⁰`.
* `startStage`: `c⁰_i = k_i / X⁰_i`, `τ₀ = 1/(10 L (1 + C(z⁰)))`.
* `start_residual` (P10a): with prices `0`, `‖W e‖₁ ≤ 5 L τ₀ C(z⁰) ≤ 1/2`.
* `center_G_le_start` (P10b): for any stage with `c ≤ c⁰` coordinatewise and `τ = τ₀`,
  `G(X*) ≤ 2ν + 1`, hence `Σ k_i X⁰_i/X*_i ≤ 2ν + 1` (from L2.1 with `Z = X⁰`).
* `center_G_le_opt` (P10b): with `c = 0`, `G(X*) ≤ τ·OPT + ν` (L2.1 with an optimal flow).
* `start_J` (P10a): at the first stage, `J(X⁰) ≤ ν + 1`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Start

open BlockFlow Finset

variable (I : BlockInstance)

/-- The lifted starting point `(f⁰ − ℓ, u − f⁰, z(f⁰))`. -/
def liftStart (f0 : Fin I.m → ℝ) : I.Coord → ℝ :=
  I.mkCoord (fun e => f0 e - I.lower e) (fun e => I.upper e - f0 e) (I.load f0)

/-- The first stage: `c⁰ = k / X⁰`, `τ₀ = 1/(10 L (1 + C(z⁰)))`. -/
noncomputable def startStage (f0 : Fin I.m → ℝ) (L : ℝ) : I.Stage where
  tau := 1 / (10 * L * (1 + I.totalCost (I.load f0)))
  c := fun i => I.mult i / liftStart I f0 i

variable {I}

lemma liftStart_pos (hf0 : I.StrictlyFeasible f0) : I.Pos (liftStart I f0) := by
  intro i
  rcases i with e | e | j
  · change 0 < f0 e - I.lower e
    linarith [(hf0.1 e).1]
  · change 0 < I.upper e - f0 e
    linarith [(hf0.1 e).2]
  · change 0 < I.load f0 j
    unfold BlockInstance.load
    rcases I.group_nonempty j with ⟨e0, he0⟩
    have hmem : e0 ∈ Finset.univ.filter (fun e : Fin I.m => I.group e = j) := by
      simp [he0]
    have hnonneg : ∀ e ∈ Finset.univ.filter (fun e : Fin I.m => I.group e = j),
        0 ≤ I.coeff e * (f0 e - I.lower e) := by
      intro e _
      exact mul_nonneg (le_of_lt (I.coeff_pos e)) (sub_nonneg.mpr (le_of_lt (hf0.1 e).1))
    have hpos : 0 < I.coeff e0 * (f0 e0 - I.lower e0) :=
      mul_pos (I.coeff_pos e0) (sub_pos.mpr (hf0.1 e0).1)
    exact Finset.sum_pos' hnonneg ⟨e0, hmem, hpos⟩

lemma liftStart_onSlice (hf0 : I.StrictlyFeasible f0) : I.OnSlice (liftStart I f0) := by
  apply I.onSlice_of_feasible
  exact ⟨fun e => ⟨le_of_lt (hf0.1 e).1, le_of_lt (hf0.1 e).2⟩, hf0.2⟩

lemma AT_zero_apply (I : BlockInstance) (i : I.Coord) :
    I.AT (fun _ => 0) i = 0 := by
  rcases i with e | e | j <;> simp [BlockInstance.AT]

lemma mult_ge_one (I : BlockInstance) (i : I.Coord) : 1 ≤ I.mult i := by
  rcases i with e | e | j
  · simp [BlockInstance.mult]
  · simp [BlockInstance.mult]
  · simp only [BlockInstance.mult]
    unfold BlockInstance.groupSize
    rcases I.group_nonempty j with ⟨e0, he0⟩
    have hmem : e0 ∈ Finset.univ.filter (fun e : Fin I.m => I.group e = j) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ e0, he0⟩
    have hpos : 0 < (Finset.univ.filter (fun e : Fin I.m => I.group e = j)).card :=
      Finset.card_pos.mpr ⟨e0, hmem⟩
    exact_mod_cast Nat.succ_le_of_lt hpos

-- Sketch: X⁰ > 0 (strict feasibility; loads positive since groups are nonempty with positive
-- coefficients and f⁰ > ℓ). With y = 0, AT 0 = 0, so e = gradPsi: on flows/slacks
-- c⁰ − 1/X⁰ = 1/X⁰ − 1/X⁰ = 0 (mult = 1); on loads τ₀ gC(z⁰) + c⁰ − k/z⁰ = τ₀ gC(z⁰).
-- So ‖W e‖₁ = τ₀ Σ_j |z⁰_j gC(z⁰)_j| ≤ 5 L τ₀ C(z⁰) (`Gen.Curvature.l1_grad_bound`), and
-- 5 L C/(10 L (1 + C)) ≤ 1/2 (C ≥ 0).
/-- Paper §6 "First stage": the starting residual. -/
theorem start_residual {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) :
    I.Pos (liftStart I f0) ∧
      I.weightedResidual (Gen.Curvature.costGrad I.totalCost) (startStage I f0 L)
        (liftStart I f0) (fun _ => 0) ≤ 1 / 2 := by
  have hXpos := liftStart_pos hf0
  refine ⟨hXpos, ?_⟩
  set z0 : Fin I.J → ℝ := I.load f0
  have hzpos : ∀ j, 0 < z0 j := fun j => hXpos (.inr (.inr j))
  have hCnonneg : 0 ≤ I.totalCost z0 := hcurv.2.2.1 z0 hzpos
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hcurv.1
  have htau_pos : 0 < (startStage I f0 L).tau := by
    unfold startStage
    positivity
  have hflow : ∀ e : Fin I.m,
      I.residual (Gen.Curvature.costGrad I.totalCost) (startStage I f0 L)
        (liftStart I f0) (fun _ => 0) (.inl e) = 0 := by
    intro e
    simp [BlockInstance.residual, BlockInstance.gradPsi, startStage, liftStart,
      BlockInstance.mult, AT_zero_apply]
  have hslack : ∀ e : Fin I.m,
      I.residual (Gen.Curvature.costGrad I.totalCost) (startStage I f0 L)
        (liftStart I f0) (fun _ => 0) (.inr (.inl e)) = 0 := by
    intro e
    simp [BlockInstance.residual, BlockInstance.gradPsi, startStage, liftStart,
      BlockInstance.mult, AT_zero_apply]
  have hload : ∀ j : Fin I.J,
      I.residual (Gen.Curvature.costGrad I.totalCost) (startStage I f0 L)
        (liftStart I f0) (fun _ => 0) (.inr (.inr j)) =
      (startStage I f0 L).tau * Gen.Curvature.costGrad I.totalCost z0 j := by
    intro j
    simp only [BlockInstance.residual, BlockInstance.gradPsi, startStage,
      BlockInstance.mult]
    rw [AT_zero_apply]
    have hloadEq : I.loadOf (liftStart I f0) = z0 := rfl
    rw [hloadEq]
    ring
  have hres : I.weightedResidual (Gen.Curvature.costGrad I.totalCost)
      (startStage I f0 L) (liftStart I f0) (fun _ => 0) =
      (startStage I f0 L).tau *
        ∑ j, |z0 j * Gen.Curvature.costGrad I.totalCost z0 j| := by
    unfold BlockInstance.weightedResidual
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hfz : ∑ e : Fin I.m, |liftStart I f0 (.inl e) *
        I.residual (Gen.Curvature.costGrad I.totalCost) (startStage I f0 L)
          (liftStart I f0) (fun _ => 0) (.inl e)| = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      rw [hflow e, mul_zero, abs_zero]
    have hsz : ∑ e : Fin I.m, |liftStart I f0 (.inr (.inl e)) *
        I.residual (Gen.Curvature.costGrad I.totalCost) (startStage I f0 L)
          (liftStart I f0) (fun _ => 0) (.inr (.inl e))| = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      rw [hslack e, mul_zero, abs_zero]
    have hloadsum : ∑ j : Fin I.J, |liftStart I f0 (.inr (.inr j)) *
        I.residual (Gen.Curvature.costGrad I.totalCost) (startStage I f0 L)
          (liftStart I f0) (fun _ => 0) (.inr (.inr j))| =
        (startStage I f0 L).tau *
          ∑ j, |z0 j * Gen.Curvature.costGrad I.totalCost z0 j| := by
      calc
        ∑ j : Fin I.J, |liftStart I f0 (.inr (.inr j)) *
            I.residual (Gen.Curvature.costGrad I.totalCost) (startStage I f0 L)
              (liftStart I f0) (fun _ => 0) (.inr (.inr j))|
            = ∑ j : Fin I.J, (startStage I f0 L).tau *
                |z0 j * Gen.Curvature.costGrad I.totalCost z0 j| := by
              apply Finset.sum_congr rfl
              intro j _
              rw [hload j]
              have hXj : liftStart I f0 (.inr (.inr j)) = z0 j := rfl
              rw [hXj]
              rw [show z0 j * ((startStage I f0 L).tau *
                  Gen.Curvature.costGrad I.totalCost z0 j) =
                  (startStage I f0 L).tau *
                    (z0 j * Gen.Curvature.costGrad I.totalCost z0 j) by ring]
              rw [abs_mul, abs_of_nonneg htau_pos.le]
        _ = (startStage I f0 L).tau *
              ∑ j, |z0 j * Gen.Curvature.costGrad I.totalCost z0 j| := by
              rw [Finset.mul_sum]
    rw [hfz, hsz, hloadsum]
    ring
  rw [hres]
  have hgrad := Gen.Curvature.l1_grad_bound hcurv z0 hzpos
  have htau_eq : (startStage I f0 L).tau =
      1 / (10 * L * (1 + I.totalCost z0)) := rfl
  have hsum_nonneg : 0 ≤ ∑ j, |z0 j * Gen.Curvature.costGrad I.totalCost z0 j| :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hstep : (startStage I f0 L).tau *
      ∑ j, |z0 j * Gen.Curvature.costGrad I.totalCost z0 j| ≤
      (startStage I f0 L).tau * (5 * L * I.totalCost z0) := by
    exact mul_le_mul_of_nonneg_left hgrad htau_pos.le
  refine le_trans hstep ?_
  rw [htau_eq]
  have hden : 0 < 10 * L * (1 + I.totalCost z0) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith [hLpos, hCnonneg]

-- Sketch: `Center.center_variational` with Z = X⁰ (on the slice: `onSlice_of_feasible`):
-- G(X*) + Σ k X⁰/X* ≤ G(X⁰) + ν, and G(X⁰) = τ₀ C(z⁰) + Σ c_i X⁰_i ≤ 1/10 + Σ c⁰_i X⁰_i =
-- 1/10 + ν (c ≤ c⁰, X⁰ > 0; τ₀ C ≤ 1/10). Both terms on the left are ≥ 0 (G ≥ 0 at X* > 0 with
-- c ≥ 0), so each is ≤ 2ν + 1/10 ≤ 2ν + 1.
/-- Paper §6 "Center costs" (first part). -/
theorem center_G_le_start {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) (st : I.Stage)
    (htau : st.tau = (startStage I f0 L).tau) (hc0 : ∀ i, 0 ≤ st.c i)
    (hcle : ∀ i, st.c i ≤ (startStage I f0 L).c i)
    (hok : Center.StageOK I st (Gen.Curvature.costGrad I.totalCost))
    {Xs : I.Coord → ℝ} (hXs : Center.IsCenter I st Xs) :
    I.Gval st Xs ≤ 2 * I.nu + 1 ∧
      ∑ i, I.mult i * liftStart I f0 i / Xs i ≤ 2 * I.nu + 1 := by
  have hX0pos := liftStart_pos hf0
  have hX0slice := liftStart_onSlice hf0
  have hX0nonneg : ∀ i, 0 ≤ liftStart I f0 i := fun i => (hX0pos i).le
  have hvar := Center.center_variational hok hXs hX0slice hX0nonneg
  set z0 : Fin I.J → ℝ := I.load f0
  have hzpos : ∀ j, 0 < z0 j := fun j => hX0pos (.inr (.inr j))
  have hCnonneg : 0 ≤ I.totalCost z0 := hcurv.2.2.1 z0 hzpos
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hcurv.1
  have hGX0 : I.Gval st (liftStart I f0) ≤ 1 / 10 + I.nu := by
    unfold BlockInstance.Gval
    have hloadEq : I.loadOf (liftStart I f0) = z0 := rfl
    rw [hloadEq]
    have htau_eq : st.tau = 1 / (10 * L * (1 + I.totalCost z0)) := by
      rw [htau]; rfl
    have htauC : st.tau * I.totalCost z0 ≤ 1 / 10 := by
      rw [htau_eq]
      have hden : 0 < 10 * L * (1 + I.totalCost z0) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      have hmul : 0 ≤ (L - 1) * I.totalCost z0 :=
        mul_nonneg (by linarith [hcurv.1]) hCnonneg
      nlinarith [hcurv.1, hCnonneg, hmul]
    have hlin : ∑ i, st.c i * liftStart I f0 i ≤ I.nu := by
      have hle : ∑ i, st.c i * liftStart I f0 i ≤
          ∑ i, (startStage I f0 L).c i * liftStart I f0 i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hcle i) (hX0pos i).le
      have heq : ∑ i, (startStage I f0 L).c i * liftStart I f0 i = I.nu := by
        have hterm : ∀ i, (startStage I f0 L).c i * liftStart I f0 i = I.mult i := by
          intro i
          unfold startStage
          simp only
          have hposi : liftStart I f0 i ≠ 0 := ne_of_gt (hX0pos i)
          field_simp [hposi]
        rw [Finset.sum_congr rfl (fun i _ => hterm i), I.sum_mult]
      linarith
    linarith
  have hGXnonneg : 0 ≤ I.Gval st Xs :=
    Center.Gval_nonneg I st hok.tau_pos hc0 (fun i => (hXs.2.1 i).le)
  have hSnonneg : 0 ≤ ∑ i, I.mult i * liftStart I f0 i / Xs i := by
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (I.mult_pos i).le (hX0pos i).le) (hXs.2.1 i).le
  constructor
  · have hboundG : I.Gval st Xs + ∑ i, I.mult i * liftStart I f0 i / Xs i ≤
        2 * I.nu + 1 / 10 := by
      linarith
    linarith
  · linarith

-- Sketch: `exists_optimal` gives a feasible optimal f; lift it to Z ≥ 0 on the slice
-- (`onSlice_of_feasible`); with c = 0, G(Z) = τ C(z(f)) = τ OPT. `center_variational`:
-- G(X*) ≤ G(X*) + Σ k Z/X* ≤ τ OPT + ν.
/-- Paper §6 "Center costs" (second part). -/
theorem center_G_le_opt (st : I.Stage) (hc : ∀ i, st.c i = 0)
    (hok : Center.StageOK I st (Gen.Curvature.costGrad I.totalCost))
    {Xs : I.Coord → ℝ} (hXs : Center.IsCenter I st Xs) :
    I.Gval st Xs ≤ st.tau * I.OPT + I.nu := by
  have hfeas : ∃ f, I.Feasible f := by
    rcases hok.strict with ⟨f, hf⟩
    exact ⟨f, ⟨fun e => ⟨le_of_lt (hf.1 e).1, le_of_lt (hf.1 e).2⟩, hf.2⟩⟩
  obtain ⟨fstar, hfstar_feas, hfstar_obj⟩ := I.exists_optimal hfeas
  set Z : I.Coord → ℝ :=
    I.mkCoord (fun e => fstar e - I.lower e) (fun e => I.upper e - fstar e) (I.load fstar)
  have hZslice : I.OnSlice Z := I.onSlice_of_feasible hfstar_feas
  have hZ0 : ∀ i, 0 ≤ Z i := by
    intro i
    rcases i with e | e | j
    · change 0 ≤ fstar e - I.lower e
      linarith [(hfstar_feas.1 e).1]
    · change 0 ≤ I.upper e - fstar e
      linarith [(hfstar_feas.1 e).2]
    · change 0 ≤ I.load fstar j
      exact I.load_nonneg (fun e => (hfstar_feas.1 e).1) j
  have hvar := Center.center_variational hok hXs hZslice hZ0
  have hGZ : I.Gval st Z = st.tau * I.OPT := by
    unfold BlockInstance.Gval
    have hloadZ : I.loadOf Z = I.load fstar := rfl
    rw [hloadZ]
    have hcsum : ∑ i, st.c i * Z i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hc i, zero_mul]
    rw [hcsum]
    have hobj : I.objective fstar = I.OPT := hfstar_obj
    show st.tau * I.totalCost (I.load fstar) + 0 = st.tau * I.OPT
    rw [← hobj]
    unfold BlockInstance.objective
    ring
  have hSnonneg : 0 ≤ ∑ i, I.mult i * Z i / Xs i := by
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (I.mult_pos i).le (hZ0 i)) (hXs.2.1 i).le
  rw [hGZ] at hvar
  linarith

-- Sketch: J(X⁰) = ⟨∇ψ(X⁰) − ∇ψ(X*), X⁰ − X*⟩ and ∇ψ(X*) = AT y* (center prices), whose
-- pairing with X⁰ − X* vanishes (both on the slice: `pairing_AT`). So J(X⁰) = ⟨e⁰, X⁰ − X*⟩ with
-- e⁰ = the starting residual (y = 0), = Σ_i (X⁰ e⁰)_i (1 − X*_i/X⁰_i) ≤ ‖W e⁰‖₁ · (1 + max_i
-- X*_i/X⁰_i). From `center_G_le_start`: k_i X*_i... careful — that bound is on X⁰/X*; here use
-- the residual only on loads and the bound Σ k X*/X⁰ ≤ G(X*) (from c⁰ X* = Σ k X*/X⁰ ≤ G(X*))
-- ≤ 2ν + 1, so each X*_i/X⁰_i ≤ 2ν + 1 (k ≥ 1), giving J ≤ (1/2)(1 + 2ν + 1) = ν + 1.
/-- Paper §6 "First stage": `J(X⁰) ≤ ν + 1`. -/
theorem start_J {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0)
    (hok : Center.StageOK I (startStage I f0 L) (Gen.Curvature.costGrad I.totalCost))
    {Xs : I.Coord → ℝ} (hXs : Center.IsCenter I (startStage I f0 L) Xs) :
    I.Jmeas (Gen.Curvature.costGrad I.totalCost) (startStage I f0 L) Xs (liftStart I f0) ≤
      I.nu + 1 := by
  set gC : (Fin I.J → ℝ) → Fin I.J → ℝ := Gen.Curvature.costGrad I.totalCost
  set st : I.Stage := startStage I f0 L
  set X0 : I.Coord → ℝ := liftStart I f0
  have hXpos : I.Pos X0 := liftStart_pos hf0
  have hXslice : I.OnSlice X0 := liftStart_onSlice hf0
  have hnu_nonneg : 0 ≤ I.nu := by
    unfold BlockInstance.nu
    positivity
  have hGle : I.Gval st Xs ≤ 2 * I.nu + 1 := by
    have h := center_G_le_start hcurv hf0 st rfl
      (fun i => div_nonneg (I.mult_pos i).le (hXpos i).le) (fun i => le_rfl) hok hXs
    exact h.1
  have hsum_le : ∑ k, st.c k * Xs k ≤ 2 * I.nu + 1 := by
    have hunfold : I.Gval st Xs =
        st.tau * I.totalCost (I.loadOf Xs) + ∑ k, st.c k * Xs k := rfl
    have htauC : 0 ≤ st.tau * I.totalCost (I.loadOf Xs) := by
      apply mul_nonneg hok.tau_pos.le
      exact hcurv.2.2.1 (I.loadOf Xs) (fun j => hXs.2.1 (.inr (.inr j)))
    linarith
  have hratio : ∀ i, Xs i / X0 i ≤ 2 * I.nu + 1 := by
    intro i
    have hci : st.c i = I.mult i / X0 i := rfl
    have hterm_eq : st.c i * Xs i = I.mult i * Xs i / X0 i := by
      rw [hci]
      field_simp [ne_of_gt (hXpos i)]
    have hterm_nonneg : 0 ≤ st.c i * Xs i :=
      mul_nonneg (div_nonneg (I.mult_pos i).le (hXpos i).le) (hXs.2.1 i).le
    have hsingle : st.c i * Xs i ≤ ∑ k, st.c k * Xs k :=
      Finset.single_le_sum
        (fun k _ => mul_nonneg (div_nonneg (I.mult_pos k).le (hXpos k).le)
          (hXs.2.1 k).le)
        (Finset.mem_univ i)
    have hXi_nonneg : 0 ≤ Xs i / X0 i := div_nonneg (hXs.2.1 i).le (hXpos i).le
    have hmul := mult_ge_one I i
    have hmul_le : Xs i / X0 i ≤ I.mult i * (Xs i / X0 i) := by
      nlinarith
    calc
      Xs i / X0 i ≤ I.mult i * (Xs i / X0 i) := hmul_le
      _ = I.mult i * Xs i / X0 i := by ring
      _ = st.c i * Xs i := hterm_eq.symm
      _ ≤ ∑ k, st.c k * Xs k := hsingle
      _ ≤ 2 * I.nu + 1 := hsum_le
  obtain ⟨y, hy⟩ := Center.center_prices hok hXs
  have hgradXs : ∀ i, I.gradPsi gC st Xs i = I.AT y i := by
    intro i
    have h := hy i
    unfold BlockInstance.residual at h
    exact sub_eq_zero.mp h
  have hres0 : ∀ i, I.residual gC st X0 (fun _ => 0) i =
      I.gradPsi gC st X0 i := by
    intro i
    unfold BlockInstance.residual
    rw [AT_zero_apply I i]
    ring
  have hJ1 : I.Jmeas gC st Xs X0 =
      ∑ i, I.residual gC st X0 y i * (X0 i - Xs i) := by
    unfold BlockInstance.Jmeas
    apply Finset.sum_congr rfl
    intro i _
    unfold BlockInstance.residual
    rw [hgradXs i]
  have hpair : ∑ i, I.AT y i * (X0 i - Xs i) = 0 := by
    change ∑ i, I.AT y i * (X0 - Xs) i = 0
    rw [I.pairing_AT (X0 - Xs) y]
    apply Finset.sum_eq_zero
    intro r _
    have hlin : Center.ALinear I (X0 - Xs) = 0 := by
      rw [map_sub,
        (Center.ALinear_eq_rhs_iff I X0).mpr hXslice,
        (Center.ALinear_eq_rhs_iff I Xs).mpr hXs.1, sub_self]
    have hr : I.A (X0 - Xs) r = 0 := by
      change (Center.ALinear I (X0 - Xs)) r = 0
      rw [hlin]
      rfl
    rw [hr, mul_zero]
  have hJ2 : ∑ i, I.residual gC st X0 y i * (X0 i - Xs i) =
      ∑ i, I.gradPsi gC st X0 i * (X0 i - Xs i) := by
    have hsplit : ∀ i, I.residual gC st X0 y i * (X0 i - Xs i) =
        I.gradPsi gC st X0 i * (X0 i - Xs i) -
          I.AT y i * (X0 i - Xs i) := by
      intro i
      unfold BlockInstance.residual
      ring
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib,
      hpair, sub_zero]
  have hWR : I.weightedResidual gC st X0 (fun _ => 0) =
      ∑ i, |X0 i * I.gradPsi gC st X0 i| := by
    unfold BlockInstance.weightedResidual
    apply Finset.sum_congr rfl
    intro i _
    rw [hres0 i]
  have hWRle : ∑ i, |X0 i * I.gradPsi gC st X0 i| ≤ 1 / 2 := by
    rw [← hWR]
    exact (start_residual hcurv hf0).2
  have hfinal : I.Jmeas gC st Xs X0 ≤
      (2 * I.nu + 2) * ∑ i, |X0 i * I.gradPsi gC st X0 i| := by
    rw [hJ1, hJ2]
    calc
      ∑ i, I.gradPsi gC st X0 i * (X0 i - Xs i)
          ≤ ∑ i, |I.gradPsi gC st X0 i * (X0 i - Xs i)| := by
            apply Finset.sum_le_sum
            intro i _
            exact le_abs_self _
      _ = ∑ i, |X0 i * I.gradPsi gC st X0 i| * |1 - Xs i / X0 i| := by
            apply Finset.sum_congr rfl
            intro i _
            have hterm : I.gradPsi gC st X0 i * (X0 i - Xs i) =
                (X0 i * I.gradPsi gC st X0 i) * (1 - Xs i / X0 i) := by
              field_simp [ne_of_gt (hXpos i)]
            rw [hterm, abs_mul]
      _ ≤ ∑ i, |X0 i * I.gradPsi gC st X0 i| * (2 * I.nu + 2) := by
            apply Finset.sum_le_sum
            intro i _
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have hfun := hratio i
            have hr0 : 0 ≤ Xs i / X0 i :=
              div_nonneg (hXs.2.1 i).le (hXpos i).le
            have habs : |1 - Xs i / X0 i| ≤ 1 + Xs i / X0 i := by
              rw [abs_le]
              constructor <;> linarith
            linarith
      _ = (2 * I.nu + 2) * ∑ i, |X0 i * I.gradPsi gC st X0 i| := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
  have hcoef_nonneg : 0 ≤ 2 * I.nu + 2 := by linarith
  have hbound : (2 * I.nu + 2) * ∑ i, |X0 i * I.gradPsi gC st X0 i| ≤
      (2 * I.nu + 2) * (1 / 2) := by
    exact mul_le_mul_of_nonneg_left hWRle hcoef_nonneg
  calc
    I.Jmeas gC st Xs X0 ≤ (2 * I.nu + 2) * ∑ i, |X0 i * I.gradPsi gC st X0 i| := hfinal
    _ ≤ (2 * I.nu + 2) * (1 / 2) := hbound
    _ = I.nu + 1 := by ring

end BlockFlow.Ipm.Start

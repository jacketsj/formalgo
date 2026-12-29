import BlockFlow.Ipm.Start

/-!
# A3m: polynomial bounds on every stage center (task A3m; part of C-A3, shared with P12b)

Paper §2 "By Lemma 2.1 applied to the supplied positive point, all center coordinates are at least
inverse polynomial", plus the slice equations for upper bounds. Used by the exit (A3e3) and by
P12b's region bounds.

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Loop

open BlockFlow BlockFlow.Ipm.Start

variable {I : BlockInstance}

-- Sketch: `Center.center_variational` with Z = X⁰ = liftStart f0 (on the slice, positive):
-- G(X*) + Σ_i k_i X⁰_i / X*_i ≤ G(X⁰) + ν; G(X*) ≥ 0 (C ≥ 0 at positive loads, c ≥ 0, τ ≥ 0) and
-- every summand is ≥ 0, so k_i X⁰_i / X*_i ≤ G(X⁰) + ν; k_i ≥ 1.
theorem center_lower {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) (st : I.Stage) (hτ : 0 ≤ st.tau)
    (hc : ∀ i, 0 ≤ st.c i) (hok : Center.StageOK I st (Gen.Curvature.costGrad I.totalCost))
    {Xs : I.Coord → ℝ} (hXs : Center.IsCenter I st Xs) (i : I.Coord) :
    liftStart I f0 i / (I.Gval st (liftStart I f0) + I.nu) ≤ Xs i := by
  set X0 : I.Coord → ℝ := liftStart I f0
  set D : ℝ := I.Gval st X0 + I.nu
  have hXpos : I.Pos X0 := liftStart_pos hf0
  have hXslice : I.OnSlice X0 := liftStart_onSlice hf0
  have hle : I.mult i * X0 i / D ≤ Xs i :=
    Center.center_lower hok hXs hXslice hXpos i
  have hDpos : 0 < D := by
    have hmpos : 0 < I.m := by
      rcases i with e | e | j
      · have := e.isLt; omega
      · have := e.isLt; omega
      · rcases I.group_nonempty j with ⟨e, _⟩
        have := e.isLt; omega
    have hnu_pos : 0 < I.nu := by
      unfold BlockInstance.nu
      exact mul_pos (by norm_num) (Nat.cast_pos.mpr hmpos)
    have hGnonneg : 0 ≤ I.Gval st X0 :=
      Center.Gval_nonneg I st hok.tau_pos hc (fun k => (hXpos k).le)
    unfold D
    linarith
  have hmul : X0 i ≤ I.mult i * X0 i := by
    have hge : 1 ≤ I.mult i := mult_ge_one I i
    nlinarith [hXpos i]
  exact le_trans (div_le_div_of_nonneg_right hmul hDpos.le) hle

-- Sketch: on the slice f + s = cap with f, s > 0, so f, s < cap; z = P f = Σ_{group e = j} coeff_e f_e
-- ≤ Σ_e coeff_e cap_e (coeff > 0).
theorem center_upper {Xs : I.Coord → ℝ} (hslice : I.OnSlice Xs) (hpos : I.Pos Xs) :
    (∀ e, I.flowOf Xs e ≤ I.cap e ∧ I.slackOf Xs e ≤ I.cap e) ∧
      ∀ j, I.loadOf Xs j ≤ ∑ e, I.coeff e * I.cap e := by
  have hcap : ∀ e, 0 < I.cap e := by
    intro e
    unfold BlockInstance.cap
    linarith [I.lower_lt_upper e]
  have hcap_eq : ∀ e, I.flowOf Xs e + I.slackOf Xs e = I.cap e := by
    intro e
    have h := hslice (.inr (.inl e))
    simpa [BlockInstance.A, BlockInstance.rhs] using h
  constructor
  · intro e
    have hf : 0 < I.flowOf Xs e := hpos (.inl e)
    have hs : 0 < I.slackOf Xs e := hpos (.inr (.inl e))
    have he := hcap_eq e
    constructor <;> linarith
  · intro j
    have hload : I.loadOf Xs j = I.P (I.flowOf Xs) j := by
      have h := hslice (.inr (.inr j))
      simpa [BlockInstance.A, BlockInstance.rhs] using sub_eq_zero.mp h
    rw [hload]
    unfold BlockInstance.P
    calc
      (∑ e with I.group e = j, I.coeff e * I.flowOf Xs e)
          ≤ ∑ e with I.group e = j, I.coeff e * I.cap e := by
            refine Finset.sum_le_sum fun e _ => ?_
            have hfe : I.flowOf Xs e ≤ I.cap e := by
              have he := hcap_eq e
              have hs : 0 < I.slackOf Xs e := hpos (.inr (.inl e))
              linarith
            exact mul_le_mul_of_nonneg_left hfe (le_of_lt (I.coeff_pos e))
      _ ≤ ∑ e, I.coeff e * I.cap e := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro e _ _
            exact mul_nonneg (le_of_lt (I.coeff_pos e)) (le_of_lt (hcap e))

end BlockFlow.Ipm.Loop

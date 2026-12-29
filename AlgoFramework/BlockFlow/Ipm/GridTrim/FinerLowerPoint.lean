import BlockFlow.Ipm.GridTrim.LowerPoint

/-! Monotonicity of the conservative coordinate enclosure in the grid
resolution. Every denominator at least the sharp grid keeps the same
absolute and relative perturbation budgets. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

variable {I : BlockInstance} {C : Nat}

/-- At B ^ 240 the combined input and one-quotient rounding errors are at
most B^-227. -/
private theorem lower_error_cap {B : ℝ} (hB : 2 ≤ B) :
    1 / B ^ 240 + 2 / B ^ 240 + B ^ 11 * (2 / B ^ 240) ≤ 1 / B ^ 227 := by
  have hBpos : 0 < B := by linarith
  have h3 : 3 ≤ B ^ 11 := calc
    _ ≤ B ^ 2 := by nlinarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hB2 : 3 ≤ B ^ 2 := by nlinarith
  calc
    _ = (3 + 2 * B ^ 11) / B ^ 240 := by ring
    _ ≤ 3 * B ^ 11 / B ^ 240 := div_le_div_of_nonneg_right (by linarith) (pow_nonneg hBpos.le _)
    _ ≤ B ^ 2 * B ^ 11 / B ^ 240 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB2 (pow_nonneg hBpos.le _)) (pow_nonneg hBpos.le _)
    _ = _ := by field_simp

private theorem lower_unit_cap {B : ℝ} (hB : 2 ≤ B) : 2 / B ^ 240 ≤ 1 / B ^ 227 := by
  have hBpos : 0 < B := by linarith
  have hpow : 2 ≤ B ^ 13 := calc
    _ ≤ B := hB
    _ ≤ _ := by simpa using pow_le_pow_right₀ (show 1 ≤ B by linarith) (show 1 ≤ (13:Nat) by decide)
  calc
    _ ≤ B ^ 13 / B ^ 240 := div_le_div_of_nonneg_right hpow (pow_nonneg hBpos.le _)
    _ = _ := by field_simp

/-- A positive exact trim retains positive decoded coordinates after
one-sided rounding on any finer grid. The relative perturbation is
at most B^-202, far below the smallest scheduled Γ. -/
theorem active_lowerPoint_bounds_finer {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {S : Nat} (hS : sharpGrid R ≤ S)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x S)
    (hg : x.group = I.group)
    (hslack : ∀ e, |point S (x.slack e) - I.slackOf s.X e| ≤ 1 / (S : ℝ))
    (lam : Fin I.J → Nat) (hlam : TrimOK s (fun j => point S (lam j))) :
    let Y := (trimState s (fun j => point S (lam j))).X
    let Z := lowerPoint x S lam
    I.Pos Z ∧ ∀ i, Z i ≤ Y i ∧ |Z i - Y i| ≤ 1 / (dyadicScale R) ^ 227 ∧
      |Z i / Y i - 1| ≤ 1 / (dyadicScale R) ^ 202 := by
  let B := dyadicScale R
  let Y := (trimState s (fun j => point S (lam j))).X
  let Z := lowerPoint x S lam
  have hB := h.mono (le_dyadicScale R)
  have hBpos : 0 < B := by linarith [hB.two_le]
  have hX := hs.ipm.2.1
  have hx := active_point_bounds hf0 hcurv hm h hs
  have hY := trimmed_point_bounds hf0 hcurv hm h hs hlam
  change ∀ i, 1 / B ^ 25 ≤ Y i ∧ Y i ≤ B ^ 10 at hY
  have hSpos : 0 < S := (sharpGrid_pos R).trans_le hS
  have hscale : B ^ 240 ≤ (S : ℝ) := by
    rw [← sharpGrid_cast R]
    exact_mod_cast hS
  have hq : 1 / (S : ℝ) ≤ 1 / B ^ 240 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hBpos _) hscale
  have hq2 : 2 / (S : ℝ) ≤ 2 / B ^ 240 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hBpos _) hscale
  have hunit : 2 / (S : ℝ) ≤ 1 / B ^ 227 := hq2.trans (lower_unit_cap hB.two_le)
  have hsmall (i : I.Coord) : Z i ≤ Y i ∧ |Z i - Y i| ≤ 1 / B ^ 227 := by
    rcases i with e | (e | j)
    · have ha := I.coeff_pos e
      have hf : 0 ≤ I.flowOf s.X e := (hX (.inl e)).le
      have hratio : I.flowOf s.X e / I.coeff e ≤ B ^ 11 := by
        rw [div_eq_mul_inv, show B ^ 11 = B ^ 10 * B by ring]
        exact mul_le_mul (hx (.inl e)).2 (hB.inv_coeff_le e)
          (inv_nonneg.mpr ha.le) (pow_nonneg hBpos.le _)
      have hround := FixedGridTrim.Apply.lowerIndex_good S (lam (I.group e))
        hSpos (x.coeff e,x.flow e) ha hf (hr.coeff e) (hr.flow e)
      change Z (.inl e) ≤ Y (.inl e) ∧ |Z (.inl e)-Y (.inl e)| ≤ _
      have heq : Z (.inl e) =
          point S (FixedGridTrim.Apply.lowerIndex S (lam (I.group e)) (x.coeff e,x.flow e)) := by
        simp only [Z, lowerPoint, lowerIndices, hg]
      rw [heq]
      refine ⟨hround.1, hround.2.trans ?_⟩
      exact (add_le_add (add_le_add hq hq2)
        (mul_le_mul hratio hq2 (by positivity) (by positivity))).trans
        (lower_error_cap hB.two_le)
    · have hround := FixedGrid.lower_good S (x.slack e) (hX (.inr (.inl e))).le (hslack e)
      exact ⟨hround.1,hround.2.trans hunit⟩
    · have hround := FixedGrid.lower_of_upper S (x.load j) (hX (.inr (.inr j))).le
        (hr.loadLower j) (hr.loadError j)
      have hu : 1 / (S : ℝ) ≤ 2 / (S : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
      exact ⟨hround.1,hround.2.trans (hu.trans hunit)⟩
  have hη : 1 / B ^ 202 ≤ 1 / 2 := by
    have hpow : 2 ≤ B ^ 202 := calc
      _ ≤ B := hB.two_le
      _ ≤ _ := by
        simpa using (pow_le_pow_right₀ (show 1 ≤ B by linarith [hB.two_le])
          (show 1 ≤ (202:Nat) by decide))
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow
  have hrel (i : I.Coord) : |Z i - Y i| ≤ (1 / B ^ 202) * Y i := by
    apply (hsmall i).2.trans
    rw [show 1 / B ^ 227 = (1 / B ^ 202) * (1 / B ^ 25) by field_simp]
    exact mul_le_mul_of_nonneg_left (hY i).1 (by positivity)
  have hYpos (i : I.Coord) : 0 < Y i := (by positivity : 0 < 1 / B ^ 25).trans_le (hY i).1
  have hZpos (i : I.Coord) : 0 < Z i := by
    have hh := mul_le_mul_of_nonneg_right hη (hYpos i).le
    linarith [(abs_le.mp (hrel i)).1, hYpos i]
  refine ⟨hZpos, fun i => ⟨(hsmall i).1, (hsmall i).2, ?_⟩⟩
  change |Z i / Y i - 1| ≤ _
  rw [show Z i / Y i - 1 = (Z i - Y i) / Y i by field_simp [ne_of_gt (hYpos i)],
    abs_div, abs_of_pos (hYpos i)]
  exact (div_le_iff₀ (hYpos i)).mpr (hrel i)

end BlockFlow.Ipm.GridTrim

import BlockFlow.Ipm.GridTrim.Finer
import Engine.FixedGridTrimLowerApply

/-! A finer public grid for numerical refinement composition. The
conservative point update decodes below the exact trim at every
coordinate, while retaining an error much smaller than the smallest
scheduled progress budget. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

variable {I : BlockInstance} {C : Nat}

/-- The finer grid leaves room even at the last scheduled refinement. -/
noncomputable def sharpGrid (R : ℝ) : Nat := gridAt R 240

/-- Positive and sufficiently fine for the original trim contract. -/
theorem sharpGrid_ge (R : ℝ) : gridScale R ≤ sharpGrid R := gridAt_ge R (by decide)

theorem sharpGrid_pos (R : ℝ) : 0 < sharpGrid R := gridAt_pos R 240

theorem sharpGrid_cast (R : ℝ) : (sharpGrid R : ℝ) = dyadicScale R ^ 240 := gridAt_cast R 240

/-- The conservative output numerator for each coordinate. Only the
flow coordinate evaluates a rational trim formula. -/
def lowerIndices (x : IpmIn Nat I.n I.m I.J C I.K) (S : Nat) (lam : Fin I.J → Nat) :
    I.Coord → Nat
  | .inl e => FixedGridTrim.Apply.lowerIndex S (lam (x.group e)) (x.coeff e,x.flow e)
  | .inr (.inl e) => FixedGrid.lower (x.slack e)
  | .inr (.inr j) => FixedGrid.lower (x.load j)

noncomputable def lowerPoint (x : IpmIn Nat I.n I.m I.J C I.K) (S : Nat) (lam : Fin I.J → Nat) :
    I.Coord → ℝ := fun i => point S (lowerIndices x S lam i)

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
one-sided rounding on the sharper grid. The relative perturbation is
at most B^-202, far below the smallest scheduled Γ. -/
theorem active_lowerPoint_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (sharpGrid R))
    (hg : x.group = I.group)
    (hslack : ∀ e, |point (sharpGrid R) (x.slack e) - I.slackOf s.X e| ≤ 1 / (sharpGrid R : ℝ))
    (lam : Fin I.J → Nat) (hlam : TrimOK s (fun j => point (sharpGrid R) (lam j))) :
    let Y := (trimState s (fun j => point (sharpGrid R) (lam j))).X
    let Z := lowerPoint x (sharpGrid R) lam
    I.Pos Z ∧ ∀ i, Z i ≤ Y i ∧ |Z i - Y i| ≤ 1 / (dyadicScale R) ^ 227 ∧
      |Z i / Y i - 1| ≤ 1 / (dyadicScale R) ^ 202 := by
  let B := dyadicScale R
  let S := sharpGrid R
  let Y := (trimState s (fun j => point S (lam j))).X
  let Z := lowerPoint x S lam
  have hB := h.mono (le_dyadicScale R)
  have hBpos : 0 < B := by linarith [hB.two_le]
  have hX := hs.ipm.2.1
  have hx := active_point_bounds hf0 hcurv hm h hs
  have hY := trimmed_point_bounds hf0 hcurv hm h hs hlam
  change ∀ i, 1 / B ^ 25 ≤ Y i ∧ Y i ≤ B ^ 10 at hY
  have hunit : 2 / (S : ℝ) ≤ 1 / B ^ 227 := by
    rw [sharpGrid_cast]
    exact lower_unit_cap hB.two_le
  have hsmall (i : I.Coord) : Z i ≤ Y i ∧ |Z i - Y i| ≤ 1 / B ^ 227 := by
    rcases i with e | (e | j)
    · have ha := I.coeff_pos e
      have hf : 0 ≤ I.flowOf s.X e := (hX (.inl e)).le
      have hratio : I.flowOf s.X e / I.coeff e ≤ B ^ 11 := by
        rw [div_eq_mul_inv, show B ^ 11 = B ^ 10 * B by ring]
        exact mul_le_mul (hx (.inl e)).2 (hB.inv_coeff_le e)
          (inv_nonneg.mpr ha.le) (pow_nonneg hBpos.le _)
      have hround := FixedGridTrim.Apply.lowerIndex_good S (lam (I.group e))
        (sharpGrid_pos R) (x.coeff e,x.flow e) ha hf (hr.coeff e) (hr.flow e)
      change Z (.inl e) ≤ Y (.inl e) ∧ |Z (.inl e)-Y (.inl e)| ≤ _
      have heq : Z (.inl e) =
          point S (FixedGridTrim.Apply.lowerIndex S (lam (I.group e)) (x.coeff e,x.flow e)) := by
        simp only [Z, lowerPoint, lowerIndices, hg]
      rw [heq]
      refine ⟨hround.1, hround.2.trans ?_⟩
      rw [sharpGrid_cast]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio (by positivity))).trans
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

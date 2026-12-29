import MachineKit.FixedPolynomialRegion

/-! The fixed-polynomial cap generation pays its static scalar
operation count independently of the measured input value. -/
namespace MachineKit.Control.VerifiedRegion

-- Sketch: The base initializes one accumulator, then each
-- fixed exponent step contributes exactly one multiplication.
theorem fixedPowerKeep_cost (d x : ℕ) : (fixedPowerKeep d).plan.cost x=d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [fixedPowerKeep]
    change (fixedPowerKeep d).plan.cost x+1=d+1+1
    omega

-- Sketch: The static coefficient program recurses on its
-- halved coefficient, paying exactly one additional operation
-- per binary digit. The coarser constant c+1 is enough here.
theorem fixedScaleKeep_cost (c x : ℕ) : (fixedScaleKeep c).plan.cost x≤c+1 := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    rw [fixedScaleKeep]
    split_ifs with h he
    · subst c; rfl
    all_goals
      change (fixedScaleKeep (c/2)).plan.cost x+1≤c+1
      have hd := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide : 1<2)
      have hh := ih (c/2) hd
      omega

-- Sketch: Add the initial affine step, power and coefficient
-- circuits, and their final scalar projections.
theorem polynomial_cost (c d x : ℕ) : (polynomial c d).plan.cost x≤c+d+5 := by
  change 1+((fixedPowerKeep d).plan.cost (x+2)+1)+((fixedScaleKeep c).plan.cost ((x+2)^d)+1)≤_
  rw [fixedPowerKeep_cost]
  have h := fixedScaleKeep_cost c ((x+2)^d)
  omega

end MachineKit.Control.VerifiedRegion

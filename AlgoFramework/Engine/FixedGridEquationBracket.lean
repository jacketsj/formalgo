import Engine.FixedGridEquationSearch

/-! Construct the signed scalar-equation bracket from finite rounded h
and supplied exponent and power caps. The lower endpoint is the
rounding toward zero of `-(1 - 2^-nDown)/h`; the upper endpoint is the
positive integer `2^nUp`. The finite construction is total on every
input and the real-law premises certify the intended branches. -/

namespace Engine.FixedGrid.Equation

/-- Common grid, coefficients, power cap, up exponent, down exponent,
and bisection depth. -/
abbrev BracketInput := Nat × Coeffs × Nat × Nat × Nat × Nat

def powerCap (x : BracketInput) : Nat := x.2.2.1
def up (x : BracketInput) : Nat := x.2.2.2.1
def down (x : BracketInput) : Nat := x.2.2.2.2.1
def bis (x : BracketInput) : Nat := x.2.2.2.2.2

def hNumerator (x : BracketInput) : Nat := magnitude (normalize x.2.1.2.2.2.1)

def loMagnitude (x : BracketInput) (k : Nat) : Nat :=
  x.1 * x.1 * (k-1) / (hNumerator x * k)

def bracketWith (x : BracketInput) (upPow downPow : Nat) : SearchInput :=
  let l := loMagnitude x downPow
  (x.1,x.2.1,(0,l),x.1*upPow+l,bis x)

def bracket (x : BracketInput) : SearchInput :=
  bracketWith x (Library.cappedPower (up x) (powerCap x))
    (Library.cappedPower (down x) (powerCap x))

def bracketPlan : Algorithm bracket :=
  let first := (Library.cappedPowerLogPlan.first BracketInput).prepare
    (fun x => ((up x,powerCap x),x))
  let second := (Library.cappedPowerLogPlan.first (Nat × BracketInput)).prepare
    (fun z : Nat × BracketInput => ((down z.2,powerCap z.2),z))
  (first.thenDo second).map (fun z => bracketWith z.2.2 z.2.1 z.1)

@[simp] theorem bracketPlan_cost (x : BracketInput) :
    bracketPlan.cost x = 4 * ((powerCap x).log2+1) + 9 := by
  change 1 + (2*((powerCap x).log2+1)+3) + (1 + (2*((powerCap x).log2+1)+3)) + 1 = _
  omega

/-- Both bracket endpoints are bounded in numerator magnitude by a
polynomial in the input grid and power cap. This bound is independent
of the represented h, even at zero h or insufficient power cap. -/
theorem loMagnitude_le (x : BracketInput) (k : Nat) :
    loMagnitude x k ≤ x.1 * x.1 * k :=
  (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

def bracketWordBound (x : BracketInput) : Nat :=
  2*x.1*x.1*powerCap x + x.1*powerCap x + x.1

theorem bracket_fee_le (x : BracketInput) :
    fee (bracket x) ≤ 4 * (bracketWordBound x).log2 + 17 := by
  let l := loMagnitude x (Library.cappedPower (down x) (powerCap x))
  let u := x.1 * Library.cappedPower (up x) (powerCap x)
  have hl : l ≤ x.1*x.1*powerCap x := (loMagnitude_le _ _).trans
    (Nat.mul_le_mul_left _ (Library.cappedPower_le _ _))
  have hu : u ≤ x.1*powerCap x := Nat.mul_le_mul_left _ (Library.cappedPower_le _ _)
  have hh : 0+l+(u+l)+x.1 ≤ bracketWordBound x := by
    unfold bracketWordBound
    nlinarith
  have hlog : (0+l+(u+l)+x.1).log2 ≤ (bracketWordBound x).log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right hh
  change 4*(0+l+(u+l)+x.1).log2+17 ≤ _
  omega

def autoSolve (x : BracketInput) : Parts := solve (bracket x)

def autoWork (x : BracketInput) : Nat :=
  4*((powerCap x).log2+1)+9 + (bis x+1)*(4*(bracketWordBound x).log2+23)+7

def autoPlan : Algorithm autoSolve :=
  (bracketPlan.thenDo solvePlan).bound autoWork (by
    intro x
    change bracketPlan.cost x + solvePlan.cost (bracket x) ≤ _
    rw [bracketPlan_cost, solvePlan_cost]
    change 4*((powerCap x).log2+1)+9 + ((bis x+1)*(fee (bracket x)+6)+7) ≤ _
    have h := Nat.mul_le_mul_left (bis x+1) (Nat.add_le_add_right (bracket_fee_le x) 6)
    have hfee : 4*(bracketWordBound x).log2+17+6 = 4*(bracketWordBound x).log2+23 := by omega
    rw [hfee] at h
    unfold autoWork
    omega)

@[simp] theorem autoPlan_cost (x : BracketInput) : autoPlan.cost x = autoWork x := rfl

theorem autoSolves : autoPlan.kernel.Solves (fun x y => y = autoSolve x) autoWork :=
  autoPlan.correct

set_option maxHeartbeats 4000000 in
-- Includes the two capped dyadic power calls and the full scalar bisection compiler.
build_word autoCompiled from autoSolves

end Engine.FixedGrid.Equation

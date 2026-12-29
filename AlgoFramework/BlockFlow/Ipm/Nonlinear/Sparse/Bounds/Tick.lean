import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Scale

/-! # Weighted cost of price-only ticks

Deduplicated sampling trees cost logarithmic work per tick.
Weight the two tree depths by m times the block width before
applying the index-space estimate, so oversized declared
block counts add only their linear contribution.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse.Bounds

open BlockFlow.Gen Driver Raw Cache

def tickCoefficient (a : ℕ) : ℕ := 285+2*Work.precisionFactor a

theorem tick_fee_le (p q hCost : ℕ) :
    1+selectionFee p q q+priceFee p q hCost ≤ 29+2*hCost+16*logSpan p q := by
  have h : Nat.log 2 q ≤ Nat.log 2 (p+q+p) := Nat.log_mono_right (by omega)
  unfold selectionFee priceFee logSpan
  omega

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Raw.Job d a)

local notation "S" => systemFor j
local notation "ell" => scaleBits d.R

theorem tick_weighted_le (hCost T : ℕ) (hH : hCost ≤ Work.bitBudget d a) :
    (I.m*width I) * (1+selectionFee (S).p (S).q (S).q+priceFee (S).p (S).q hCost) ≤
      tickCoefficient a * mass I T * ell := by
  let w := I.m*width I
  let M := mass I T
  let P := Work.precisionFactor a
  have he := scaleBits_pos d.data.two_le
  have hw : w ≤ M := width_le_mass I T
  have hK : I.K ≤ M := blocks_le_mass I T
  have hK' : I.K ≤ M*ell := hK.trans (Nat.le_mul_of_pos_right _ he)
  have hsmall : 29+2*hCost ≤ (29+2*P)*ell := by
    rw [Nat.add_mul,Nat.mul_assoc]
    have h29 := Nat.le_mul_of_pos_right 29 he
    have hh := Nat.mul_le_mul_left 2 hH
    exact Nat.add_le_add h29 hh
  calc
    _ ≤ w*(29+2*hCost+16*logSpan (S).p (S).q) :=
      Nat.mul_le_mul_left _ (tick_fee_le _ _ _)
    _ = w*(29+2*hCost)+16*(w*logSpan (S).p (S).q) := by ring
    _ ≤ w*((29+2*P)*ell)+16*(15*w*ell+I.K) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hsmall)
        (Nat.mul_le_mul_left _ (weighted_span_le j))
    _ ≤ M*((29+2*P)*ell)+16*(15*M*ell+M*ell) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hw)
        (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)) hK'))
    _ = _ := by unfold tickCoefficient M P; ring

end BlockFlow.Ipm.Nonlinear.Sparse.Bounds

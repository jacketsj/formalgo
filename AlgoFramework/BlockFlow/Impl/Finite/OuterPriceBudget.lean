import BlockFlow.Impl.Finite.OuterMagnitude
import BlockFlow.Impl.Settings.FractionWidth
import BlockFlow.Ipm.Driver.Schedule

/-! Uniform price magnitude throughout the scheduled finite driver.
Each refinement increases a linear counter by one. Each objective
stage change can double the price vector only once, on top of
the same bounded count of completed actions. -/

namespace BlockFlow.Impl.Finite.Outer

open BlockFlow.Ipm.Driver BlockFlow.Impl.Settings Engine Engine.FixedGrid

variable {I : BlockInstance}

/-- Count the actual objective doublings in the current phase. -/
def doubles : Phase → ℕ
  | .penalty _ => 0
  | .objective k => k

/-- Initial rank minus remaining rank bounds the elapsed action
count. Every refinement or stage transition spends one rank. -/
def spent (a : Schedule I) (phase : Phase) (r : ℕ) : ℕ :=
  a.rank (.penalty 0) a.refinements-a.rank phase r

/-- Reserve one common integer increment per elapsed action,
multiplied by the actual objective price-doubling factor. -/
def priceAllowance (a : Schedule I) (C : ℕ) (phase : Phase) (r : ℕ) : ℕ :=
  2^doubles phase * (spent a phase r * C)

/-- Valid active rank does not exceed the original rank. -/
-- Sketch: Remaining stages weakly decrease over the legal
-- phase range, and the refinement countdown never grows past cap.
theorem rank_le_initial (a : Schedule I) (phase : Phase) (r : ℕ)
    (hr : r ≤ a.refinements) : a.rank phase r ≤ a.rank (.penalty 0) a.refinements := by
  have hstage : a.stagesLeft phase  ≤  a.stagesLeft (.penalty 0) := by
    cases phase <;> simp [Schedule.stagesLeft] <;> omega
  unfold Schedule.rank
  have h := Nat.mul_le_mul_right (a.refinements+1) (Nat.sub_le_sub_right hstage 1)
  omega

/-- The elapsed action counter increases by one per refinement. -/
-- Sketch: Rearrange the rank decrement within the initial rank.
theorem spent_refine (a : Schedule I) (phase : Phase) (r : ℕ) (hr : r+1 ≤ a.refinements) :
    spent a phase r = spent a phase (r+1)+1 := by
  unfold spent
  have h := a.rank_refine phase r
  have hl := rank_le_initial a phase (r+1) hr
  omega

/-- The elapsed action counter increases by one at each legal
stage boundary, including the reset of the refinement target. -/
-- Sketch: Use the exact stage-change rank identity.
theorem spent_change (a : Schedule I) {p q : Phase} (h : a.Next p q) :
    spent a q a.refinements = spent a p 0+1 := by
  unfold spent
  have he := a.rank_change h
  have hl := rank_le_initial a p 0 (Nat.zero_le _)
  omega

/-- A refinement may add its entire public price increment to
the old bound while retaining the scheduled magnitude invariant. -/
-- Sketch: The next elapsed counter adds one, and 2^d is at least one.
theorem priceAllowance_refine (a : Schedule I) (C : ℕ) (phase : Phase) (r : ℕ)
    (hr : r+1 ≤ a.refinements) :
    priceAllowance a C phase (r+1)+C  ≤  priceAllowance a C phase r := by
  unfold priceAllowance
  rw [spent_refine a phase r hr,Nat.add_mul,Nat.one_mul,Nat.mul_add]
  have h : C  ≤  2^doubles phase * C := by
    simpa using Nat.mul_le_mul_right C (show 1 ≤ (2:ℕ)^doubles phase from one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
  omega

/-- A penalty stage change does not alter the price array,
so its old allowance fits the next stage's allowance. -/
-- Sketch: The elapsed action count increases and both phases
-- have zero objective doublings.
theorem priceAllowance_halve (a : Schedule I) (C k : ℕ) (hk : k < a.halvings) :
    priceAllowance a C (.penalty k) 0  ≤  priceAllowance a C (.penalty (k+1)) a.refinements := by
  simp only [priceAllowance,doubles,pow_zero,one_mul,spent_change a (.halve k hk),Nat.add_mul,Nat.one_mul]
  omega

/-- Dropping the penalty also keeps the represented price array. -/
-- Sketch: The same elapsed-count increase with no price doubling.
theorem priceAllowance_drop (a : Schedule I) (C : ℕ) :
    priceAllowance a C (.penalty a.halvings) 0  ≤  priceAllowance a C (.objective 0) a.refinements := by
  simp only [priceAllowance,doubles,pow_zero,one_mul,spent_change a (.drop),Nat.add_mul,Nat.one_mul]
  omega

/-- At an objective stage boundary the actual doubling is paid
by the next phase's factor of two. -/
-- Sketch: Multiply the monotone elapsed count by the next power.
theorem priceAllowance_double (a : Schedule I) (C k : ℕ) (hk : k < a.doublings) :
    2*priceAllowance a C (.objective k) 0  ≤
      priceAllowance a C (.objective (k+1)) a.refinements := by
  simp only [priceAllowance,doubles,pow_succ,spent_change a (.double k hk),Nat.add_mul,Nat.one_mul]
  rw [show 2*(2^k*(spent a (.objective k) 0*C)) = (2^k*2)*(spent a (.objective k) 0*C) by ring]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- The initial reserve is zero, matching the stored zero prices. -/
-- Sketch: Initial rank minus itself vanishes.
theorem priceAllowance_initial (a : Schedule I) (C : ℕ) :
    priceAllowance a C (.penalty 0) a.refinements=0 := by simp [priceAllowance,spent,doubles]

/-- Every active price reserve is bounded by one public product. -/
-- Sketch: The remaining rank is subtracted from initial rank,
-- and the number of doublings never exceeds the schedule cap.
theorem priceAllowance_le (a : Schedule I) (C : ℕ) (phase : Phase) (r : ℕ)
    (hp : a.Valid phase) : priceAllowance a C phase r  ≤
      2^a.doublings*(a.rank (.penalty 0) a.refinements*C) := by
  have hd : doubles phase  ≤  a.doublings := by cases phase <;> simp_all [doubles,Schedule.Valid]
  unfold priceAllowance spent
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd)
    (Nat.mul_le_mul_right C (Nat.sub_le _ _))

/-- A single natural operand width bounds a price increment,
including the integer products formed before the quotient. -/
-- Sketch: The product of the two rational numerators and two
-- outer scale factors consumes four widths, the solver coordinate
-- one width, and the overlap factor at most one width plus two bits.
theorem priceIncrement_width {D S M W : ℕ} {α h : Fraction}
    (ho : NatFits D W) (hS : NatFits S W) (hM : NatFits M W)
    (hα : α.Fits W) (hh : h.Fits W) :
    NatFits ((2*D+1)*((α*h).num*S*S*M)) (6*W+3) := by
  have htwo : NatFits 2 1 := by unfold NatFits; decide
  have hone : NatFits 1 0 := by unfold NatFits; decide
  have hD : NatFits (2*D+1) (W+2) := by
    exact ((htwo.mul ho).add hone).mono (by omega)
  have ha : NatFits ((α*h).num) (2*W) := by
    exact ((hα.mul hh).num).mono (by omega)
  exact (hD.mul (((ha.mul hS).mul hS).mul hM)).mono (by omega)

/-- The public price reserve is bounded by a linear number of
bits once the public rank and the maximum doubling count fit. -/
-- Sketch: Multiply the increment bound by the initial rank and
-- one power of two for all possible objective doublings.
theorem priceAllowance_width (a : Schedule I) (C W : ℕ) (phase : Phase) (r : ℕ)
    (hp : a.Valid phase) (hC : NatFits C (6*W+3))
    (hR : NatFits (a.rank (.penalty 0) a.refinements) W) (hd : a.doublings ≤ W) :
    NatFits (priceAllowance a C phase r) (8*W+3) := by
  have hpow : NatFits (2^a.doublings) W := Nat.pow_le_pow_right (by decide) hd
  exact ((hpow.mul (hR.mul hC)).mono (by omega)).of_le (priceAllowance_le a C phase r hp)

end BlockFlow.Impl.Finite.Outer

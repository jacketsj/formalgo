import Engine.FixedGridScatter
import Engine.FixedGridRational
import Engine.FixedGridDyadicPlan

/-! The retained column dot and sparse primal dot are exact signed
numerators on the squared grid. Evaluate H by its verified dyadic
routine and the barrier with one signed quotient. Combining these
terms on the squared grid introduces no further rounding. -/

namespace Engine.FixedGrid.Residual
open Engine.FixedGrid.Storage

noncomputable def squaredValue (n : Nat) (p : Parts) : ℝ := value (n*n) p

theorem squared_scale {n : Nat} (hn : 0 < n) (p : Parts) :
    squaredValue n (scale n p) = value n p := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold squaredValue value
  rw [raw_scale,Nat.cast_mul]
  field_simp

theorem squared_product {n : Nat} (hn : 0 < n) (p q : Parts) :
    squaredValue n (rawMul p q) = value n p * value n q := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold squaredValue value
  rw [raw_rawMul,Nat.cast_mul]
  field_simp

/-- Grid, rounded μ, g, current price, dot numerator, residual threshold. -/
abbrev PriceInput := Nat × Parts × Parts × Parts × Parts × Nat

def priceWithH (x : PriceInput) (h : Parts) : Parts :=
  add (add (scale x.1 x.2.2.1) x.2.2.2.2.1) (rawMul x.2.1 h)

def priceRaw (x : PriceInput) : Parts := priceWithH x (Dyadic.forward x.1 x.2.2.2.1)

def priceAccept (x : PriceInput) : Bool := decide (absNumerator (priceRaw x) ≤ x.2.2.2.2.2)

theorem priceRaw_value {x : PriceInput} (hn : 0 < x.1) :
    squaredValue x.1 (priceRaw x) =
      value x.1 x.2.2.1 + squaredValue x.1 x.2.2.2.2.1 +
        value x.1 x.2.1 * value x.1 (Dyadic.forward x.1 x.2.2.2.1) := by
  unfold priceRaw priceWithH squaredValue
  rw [value_add,value_add]
  rw [show value (x.1*x.1) (scale x.1 x.2.2.1)=value x.1 x.2.2.1 from squared_scale hn _,
    show value (x.1*x.1) (rawMul x.2.1 (Dyadic.forward x.1 x.2.2.2.1)) = _ from
      squared_product hn _ _]

/-- Grid, rounded μ, h, F(0), B, current primal, row dot numerator,
lower denominator guard, residual threshold. Last two use squared grid. -/
abbrev PrimalInput := Nat × Parts × Parts × Parts × Parts × Parts × Parts × Nat × Nat

def denom (x : PrimalInput) : Parts := affineDenom x.1 x.2.2.1 x.2.2.2.2.2.1

def barrier (x : PrimalInput) : Parts :=
  barrierFraction x.1 (add x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.1 (x.1,0)
    x.2.2.1 x.2.2.2.2.2.1

def primalWithH (x : PrimalInput) (h : Parts) : Parts :=
  add (sub (scale x.1 (barrier x)) x.2.2.2.2.2.2.1) (rawMul x.2.1 h)

def primalRaw (x : PrimalInput) : Parts :=
  primalWithH x (Dyadic.forward x.1 x.2.2.2.2.2.1)

def denomAccept (x : PrimalInput) : Bool :=
  FixedGrid.le (x.2.2.2.2.2.2.2.1,0) (denom x)

def primalAccept (x : PrimalInput) : Bool :=
  denomAccept x && decide (absNumerator (primalRaw x) ≤ x.2.2.2.2.2.2.2.2)

theorem primalRaw_value {x : PrimalInput} (hn : 0 < x.1) :
    squaredValue x.1 (primalRaw x) =
      value x.1 (barrier x) - squaredValue x.1 x.2.2.2.2.2.2.1 +
        value x.1 x.2.1 * value x.1 (Dyadic.forward x.1 x.2.2.2.2.2.1) := by
  unfold primalRaw primalWithH squaredValue
  rw [value_add,value_sub]
  rw [show value (x.1*x.1) (scale x.1 (barrier x))=value x.1 (barrier x) from squared_scale hn _,
    show value (x.1*x.1) (rawMul x.2.1 (Dyadic.forward x.1 x.2.2.2.2.2.1)) = _ from
      squared_product hn _ _]

/-- The integer absolute comparator has exact squared-grid interpretation. -/
theorem numerator_le_iff {n c : Nat} (hn : 0 < n) (p : Parts) :
    absNumerator p ≤ c ↔ |squaredValue n p| ≤ (c : ℝ)/(n : ℝ)^2 := by
  have hs : (0 : ℝ)<(n : ℝ)^2 := by positivity
  have he := absNumerator_value (n*n) p
  rw [Nat.cast_mul,← pow_two] at he
  unfold squaredValue
  rw [← he,div_le_div_iff_of_pos_right hs]
  exact_mod_cast Iff.rfl

/-- The guarded affine denominator is exactly the one used in the quotient. -/
theorem denomAccept_iff {x : PrimalInput} (hn : 0 < x.1) :
    denomAccept x=true ↔ (x.2.2.2.2.2.2.2.1 : ℝ)/(x.1 : ℝ)^2 ≤
      1+value x.1 x.2.2.1 * value x.1 x.2.2.2.2.2.1 := by
  unfold denomAccept
  rw [le_value (x.1*x.1) (Nat.mul_pos hn hn)]
  have he : value (x.1*x.1) (denom x) =
      1+value x.1 x.2.2.1 * value x.1 x.2.2.2.2.2.1 := by
    unfold denom value
    rw [raw_affineDenom]
    push_cast
    have hnR : (x.1 : ℝ)≠0 := by exact_mod_cast hn.ne'
    field_simp
  rw [he]
  simp [value,raw,Nat.cast_mul,pow_two]

def pricePlan : Algorithm priceAccept :=
  ((Dyadic.forwardPlan.first PriceInput).prepare
    (fun x : PriceInput => ((x.1,x.2.2.2.1),x))).map
      (fun z => decide (absNumerator (priceWithH z.2 z.1) ≤ z.2.2.2.2.2.2))

def primalPlan : Algorithm primalAccept :=
  ((Dyadic.forwardPlan.first PrimalInput).prepare
    (fun x : PrimalInput => ((x.1,x.2.2.2.2.2.1),x))).map
      (fun z => denomAccept z.2 &&
        decide (absNumerator (primalWithH z.2 z.1) ≤ z.2.2.2.2.2.2.2.2.2))

def priceWork (x : PriceInput) : Nat := Price.hWork x.1 x.2.2.2.1+2

def primalWork (x : PrimalInput) : Nat := Price.hWork x.1 x.2.2.2.2.2.1+2

theorem pricePlan_cost_le (x : PriceInput) : pricePlan.cost x ≤ priceWork x := by
  have h := Price.hWork_bound x.1 x.2.2.2.1
  change 1+Dyadic.forwardPlan.cost (x.1,x.2.2.2.1)+1≤_
  unfold priceWork
  omega

theorem primalPlan_cost_le (x : PrimalInput) : primalPlan.cost x ≤ primalWork x := by
  have h := Price.hWork_bound x.1 x.2.2.2.2.2.1
  change 1+Dyadic.forwardPlan.cost (x.1,x.2.2.2.2.2.1)+1≤_
  unfold primalWork
  omega

end Engine.FixedGrid.Residual

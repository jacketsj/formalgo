import BlockFlow.Impl.Finite.OuterPoint
import BlockFlow.MaxFlow.GridDecisionPlan
import BlockFlow.Impl.GridExit.RoundVectors

/-! The exit blend and anchor-relative prices can be rounded by
exact integer division from the stored dyadic point. Common-scale
factors cancel in the blend ratio. The price ratio uses the exact
rational stage scale, with one last directed signed quotient. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.GridBracket Engine.Library
open BlockFlow.Impl.Settings BlockFlow.Impl.GridExit
open BlockFlow.Ipm.Exit BlockFlow.Ipm.CenterGap

/-- Signed integer interpretation of the numerator parts, with
no division or real-number operation. -/
def signedNum (a : Parts) : ℤ := (a.1:ℤ)-a.2

/-- Interpretation agrees exactly with the mathematical raw
signed numerator. -/
-- Sketch: Cast the two natural parts and their integer difference.
theorem signedNum_raw (a : Parts) : (signedNum a:ℝ)=raw a := by simp [signedNum,raw]

/-- A signed quotient by a positive natural denominator is the
mathematical downward integer floor, even for negative numerators. -/
-- Sketch: Apply the floor/cast division theorem to an integer numerator.
theorem floor_ratio (a : ℤ) (b : ℕ) : a/(b:ℤ)=⌊(a:ℝ)/(b:ℝ)⌋ := by
  rw [Int.floor_div_natCast,Int.floor_intCast]

/-- Numerator of the rounded blended flow; the old common grid
cancels. -/
def blendWord (μ : ℕ) (U : ℤ) (f s : ℕ) : ℤ :=
  ((μ:ℤ)*U*(f:ℤ))/(f+s:ℕ)

/-- Exact downward blend quotient at the chosen decision grid. -/
-- Sketch: Cancel S in the positive-coordinate ratio and apply
-- the signed natural-denominator floor identity.
theorem blendWord_value (μ S : ℕ) (hS : 0 < S) (U : ℤ) (f s : ℕ) :
    blendWord μ U f s = ⌊((U:ℝ)*point S f/(point S f+point S s))*(μ:ℝ)⌋ := by
  unfold blendWord
  rw [floor_ratio]
  congr 1
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_add,point]
  have hs : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  by_cases hp : (f:ℝ)+s=0
  · rw [hp,←add_div,hp,zero_div,div_zero,div_zero,zero_mul]
  · field_simp [hs,hp] <;> ring

/-- Numerator of the rounded anchor-relative price. The signed
price difference is formed before division, so a common price
shift cancels even at the word level. -/
def priceWord (μ S : ℕ) (tau : Fraction) (y root : Parts) : ℤ :=
  ((μ:ℤ)*(tau.den:ℤ)*(signedNum y-signedNum root))/(S*tau.num:ℕ)

/-- Exact downward anchored-price quotient, including the sign
of the price difference. -/
-- Sketch: Clear positive grid and scale denominators, then
-- apply the integer division floor identity.
theorem priceWord_value (μ S : ℕ) (hS : 0 < S) (tau : Fraction) (y root : Parts) :
    priceWord μ S tau y root =
      ⌊(value S y/tau.model-value S root/tau.model)*(μ:ℝ)⌋ := by
  unfold priceWord
  rw [floor_ratio]
  congr 1
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sub,signedNum_raw,Nat.cast_mul,
    value,Fraction.model]
  have hs : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hd : (tau.den:ℝ) ≠ 0 := by exact_mod_cast tau.den_pos.ne'
  by_cases hn : tau.num=0
  · simp [hn]
  · have hn' : (tau.num:ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp [hs,hd,hn'] <;> ring

/-- Materialize the two exact exit numerator families with one
constant-size signed quotient callback per coordinate. -/
def exitWordsPlan {n m J : ℕ} (p : PointData n m J) (μ S : ℕ) (tau : Fraction)
    (root : Fin n) (U : Vector ℤ m) : Charged (RoundWords n m) :=
  (Charged.pay 1 p.yBal[root.val]).thenDo fun anchor =>
  (tabulatePlan (fun e : Fin m => Charged.pay 10 (blendWord μ U[e.val] p.flow[e.val] p.slack[e.val]))).thenDo fun M =>
  (tabulatePlan (fun v : Fin n => Charged.pay 14 (priceWord μ S tau p.yBal[v.val] anchor))).thenDo fun Q =>
    Charged.pay 1 ⟨M,Q⟩

/-- The two actual tabulations have fixed indexed arithmetic work. -/
-- Sketch: Sum the constant local charges, one read of the anchor,
-- and the actual vector materializations.
theorem exitWordsPlan_cost {n m J : ℕ} (p : PointData n m J) (μ S : ℕ) (tau : Fraction)
    (root : Fin n) (U : Vector ℤ m) :
    (exitWordsPlan p μ S tau root U).cost = 14*m+18*n+6 := by
  simp only [exitWordsPlan,Charged.thenDo_cost,Charged.pay_cost,tabulatePlan_cost,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

variable {I : BlockInstance}

/-- At an actual represented point the computed blend numerator
is the exact floor used by the existing grid-exit theorem. -/
-- Sketch: Decode the two actual primal words and the supplied
-- exact capacity before applying the single-quotient identity.
theorem exitWordsPlan_blend (p : PointData I.n I.m I.J) (μ S : ℕ) (hS : 0 < S)
    (tau : Fraction) (root : Fin I.n) (U : Vector ℤ I.m)
    (hU : ∀ e : Fin I.m, ((U[e.val]:ℤ):ℝ)=I.cap e) (e : Fin I.m) :
    (exitWordsPlan p μ S tau root U).value.blend[e.val] =
      ⌊blend (p.primal S) e*(μ:ℝ)⌋ := by
  simp only [exitWordsPlan,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,
    Vector.getElem_ofFn]
  rw [blendWord_value μ S hS]
  rw [hU e]
  rfl

/-- At an actual represented point the computed anchor-relative
price numerator is exactly the existing downward exit floor. -/
-- Sketch: The represented balance row decodes on the same
-- common grid, and the stage objective scale is exact.
theorem exitWordsPlan_price (p : PointData I.n I.m I.J) (μ S : ℕ) (hS : 0 < S)
    (tau : Fraction) (root : Fin I.n) (U : Vector ℤ I.m) (v : Fin I.n) :
    (exitWordsPlan p μ S tau root U).value.price[v.val] =
      ⌊(vertexPrices I (p.prices S) tau.model v-vertexPrices I (p.prices S) tau.model root)*(μ:ℝ)⌋ := by
  simp only [exitWordsPlan,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,
    Vector.getElem_ofFn]
  rw [priceWord_value μ S hS]
  rfl

end BlockFlow.Impl.Finite.Outer

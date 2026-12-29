import Engine.Registers

namespace Engine.Registers

open Formalgo Formalgo.Lib.IR

instance scalarFirst : Scalar (fun x => x.1) where
  code := .var 0
  eval _ _ _ h₀ _ _ hx _ := by simp [evalExpr, h₀, hx]

instance scalarSecond : Scalar (fun x => x.2) where
  code := .var 1
  eval _ _ _ _ h₁ _ _ hy := by simp [evalExpr, h₁, hy]

instance scalarZero : Scalar (fun _ => 0) where
  code := .lit 0
  eval _ _ w _ _ hw _ _ := by simp [evalExpr, show w ≠ 0 by omega]

instance scalarOne : Scalar (fun _ => 1) where
  code := .lit 1
  eval _ _ _ _ _ hw _ _ := by simp [evalExpr, hw]

instance scalarDiv (f g : Pair → ℕ) [a : Scalar f] [b : Scalar g] :
    Scalar (fun x => f x / g x) where
  code := .bin .div a.code b.code
  eval x s w h₀ h₁ hw hx hy := by
    have ha := a.eval x s w h₀ h₁ hw hx hy
    have hb := b.eval x s w h₀ h₁ hw hx hy
    simp [evalExpr, evalBinOp, ha, hb, evalExpr_lt ha]

/-- The quotient times the divisor is bounded by the dividend, including
when the divisor is zero. Both intermediates therefore fit in the same word. -/
instance scalarMod (f g : Pair → ℕ) [a : Scalar f] [b : Scalar g] :
    Scalar (fun x => f x % g x) where
  code := .bin .sub a.code (.bin .mul (.bin .div a.code b.code) b.code)
  eval x s w h₀ h₁ hw hx hy := by
    have ha := a.eval x s w h₀ h₁ hw hx hy
    have hb := b.eval x s w h₀ h₁ hw hx hy
    have haf := evalExpr_lt ha
    have hprod := Nat.div_mul_le_self (f x) (g x)
    have hfit := lt_of_le_of_lt hprod haf
    have hmod := Nat.mod_add_div (f x) (g x)
    rw [Nat.mul_comm (g x)] at hmod
    have hrem : f x - f x / g x * g x = f x % g x := by omega
    simp [evalExpr, evalBinOp, ha, hb, haf, hfit, hprod, hrem]

instance scalarLess (f g : Pair → ℕ) [a : Scalar f] [b : Scalar g] :
    Scalar (fun x => if f x < g x then 1 else 0) where
  code := .bin .less a.code b.code
  eval x s w h₀ h₁ hw hx hy := by
    have ha := a.eval x s w h₀ h₁ hw hx hy
    have hb := b.eval x s w h₀ h₁ hw hx hy
    simp [evalExpr, evalBinOp, ha, hb, hw]

end Engine.Registers

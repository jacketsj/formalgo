import Engine.Scalars

namespace Engine.Registers

open Formalgo Formalgo.Lib.IR

private def choose (test yes no : Expr) : Expr :=
  .bin .add (.bin .mul test yes) (.bin .mul (.bin .sub (.lit 1) test) no)

/-- Both branches fit by their scalar contracts. Only the selected branch
contributes to the sum, so the products and the sum also fit. -/
private theorem evalChoose {w : ℕ} {s : Env} {test yes no : Expr}
    {p : Prop} [Decidable p] {y n : ℕ} (hw : 1 < w)
    (ht : evalExpr w s test = some (if p then 1 else 0))
    (hy : evalExpr w s yes = some y) (hn : evalExpr w s no = some n) :
    evalExpr w s (choose test yes no) = some (if p then y else n) := by
  have hyFit := evalExpr_lt hy
  have hnFit := evalExpr_lt hn
  have hzero : 0 < w := by omega
  by_cases hp : p <;> simp [choose, evalExpr, evalBinOp, ht, hy, hn, hw, hp,
    hyFit, hnFit, hzero]

instance (priority := low) scalarIteLt (f g y n : Pair → ℕ)
    [a : Scalar f] [b : Scalar g] [t : Scalar y] [e : Scalar n] :
    Scalar (fun x => if f x < g x then y x else n x) where
  code := choose (.bin .less a.code b.code) t.code e.code
  eval x s w h₀ h₁ hw hx hy := by
    apply evalChoose hw (hy := t.eval x s w h₀ h₁ hw hx hy)
      (hn := e.eval x s w h₀ h₁ hw hx hy)
    simp [evalExpr, evalBinOp, a.eval x s w h₀ h₁ hw hx hy,
      b.eval x s w h₀ h₁ hw hx hy, hw]

instance scalarIteEq (f g y n : Pair → ℕ)
    [a : Scalar f] [b : Scalar g] [t : Scalar y] [e : Scalar n] :
    Scalar (fun x => if f x = g x then y x else n x) where
  code := choose (.bin .eq a.code b.code) t.code e.code
  eval x s w h₀ h₁ hw hx hy := by
    apply evalChoose hw (hy := t.eval x s w h₀ h₁ hw hx hy)
      (hn := e.eval x s w h₀ h₁ hw hx hy)
    simp [evalExpr, evalBinOp, a.eval x s w h₀ h₁ hw hx hy,
      b.eval x s w h₀ h₁ hw hx hy, hw]

/-- Retain the expression chosen before a semantic transport. Inspecting
the emitted operations then requires no reduction through equality proofs. -/
private abbrev withCode {f : Pair → ℕ} (a : Scalar f) (code : Expr)
    (eq : a.code = code) : Scalar f where
  code := code
  eval x s w h₀ h₁ hw hx hy := eq ▸ a.eval x s w h₀ h₁ hw hx hy

private theorem cast_code {f g : Pair → ℕ} (a : Scalar f) (eq : g = f) :
    (Eq.mpr (congrArg Scalar eq) a).code = a.code := by
  cases eq
  rfl

-- Use the same elaboration of the transported instance as a direct instance
-- declaration. This also preserves its original congruence lemmas.
instance scalarMin (f g : Pair → ℕ) [Scalar f] [Scalar g] :
    Scalar (fun x => min (f x) (g x)) := by
  have h : (fun x => min (f x) (g x)) = (fun x => if f x < g x then f x else g x) := by
    funext x
    by_cases h : f x < g x
    · simp [h, min_eq_left (Nat.le_of_lt h)]
    · simp [h, min_eq_right (Nat.le_of_not_gt h)]
  let a : Scalar (fun x => min (f x) (g x)) := no_implicit_lambda% (by
    rw [h]
    exact scalarIteLt f g f g)
  exact withCode a _ (cast_code (scalarIteLt f g f g) h)

instance scalarMax (f g : Pair → ℕ) [Scalar f] [Scalar g] :
    Scalar (fun x => max (f x) (g x)) := by
  have h : (fun x => max (f x) (g x)) = (fun x => if f x < g x then g x else f x) := by
    funext x
    by_cases h : f x < g x
    · simp [h, max_eq_right (Nat.le_of_lt h)]
    · simp [h, max_eq_left (Nat.le_of_not_gt h)]
  let a : Scalar (fun x => max (f x) (g x)) := no_implicit_lambda% (by
    rw [h]
    exact scalarIteLt f g g f)
  exact withCode a _ (cast_code (scalarIteLt f g g f) h)

/-- Clamping the subtrahend makes the IR subtraction safe and gives
the same saturated result as natural-number subtraction. -/
instance scalarSub (f g : Pair → ℕ) [a : Scalar f] [Scalar g] :
    Scalar (fun x => f x - g x) where
  code := .bin .sub a.code (scalarMin f g).code
  eval x s w h₀ h₁ hw hx hy := by
    have ha := a.eval x s w h₀ h₁ hw hx hy
    have hm := (scalarMin f g).eval x s w h₀ h₁ hw hx hy
    have hsub : f x - min (f x) (g x) = f x - g x := by
      omega
    simp [evalExpr, evalBinOp, ha, hm, evalExpr_lt ha, hsub]

instance scalarPred (f : Pair → ℕ) [Scalar f] :
    Scalar (fun x => Nat.pred (f x)) := by
  exact scalarSub f (fun _ => 1)

end Engine.Registers

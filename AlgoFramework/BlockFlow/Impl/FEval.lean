import BlockFlow.Spec.FProvider

/-!
# L3c: evaluating the linear-cost block function from coefficients (task L3c)

`evalF a b κ h c t = a_c (b_c − κ_c / fac(t))`, `fac(t) = 1 + h t` if positive, else `1`
(Ipm/FClosed.lean gives this closed form for the saddle system). Eight scalar operations;
generic over the opaque scalar type (D12). Used as the `F` provider through `Spec.withF`.

Frozen (manager-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec

variable {V : Type} {N : ℕ}

private lemma method_bind_eq {Q A B : Type} {R : Q → Type} (p : Method R A)
    (f : A → Method R B) : (p >>= f) = Method.thenDo f p := rfl

private lemma method_pure_eq {Q A : Type} {R : Q → Type} (a : A) :
    (pure a : Method R A) = Method.done a := rfl

/-- The evaluator. -/
def evalF (a b κ : Fin N → V) (h : V) (c : Fin N) (t : V) : Method (OpRet V) V := do
  let ht ← Method.ask (R := OpRet V) (.mul h t)
  let one ← Method.ask (R := OpRet V) (.const 1)
  let s ← Method.ask (R := OpRet V) (.add one ht)
  let z ← Method.ask (R := OpRet V) (.const 0)
  let nonpos : Bool ← Method.ask (R := OpRet V) (.le s z)
  let f := if nonpos then one else s
  let qt ← Method.ask (R := OpRet V) (.div (κ c) f)
  let dd ← Method.ask (R := OpRet V) (.sub (b c) qt)
  Method.ask (R := OpRet V) (.mul (a c) dd)

-- Sketch: unfold; `Method.link`/`ensures_bind` through `exact` (each ask returns its defining
-- value); the comparison reply is `decide (1 + h t ≤ 0)`, so the chosen factor is
-- `if 0 < 1 + h t then 1 + h t else 1` (`not_le`).
theorem evalF_spec (a b κ : Fin N → ℝ) (h : ℝ) (c : Fin N) (t : ℝ) :
    ((evalF a b κ h c t).link exact).Ensures
      (fun z => z = a c * (b c - κ c / (if 0 < 1 + h * t then 1 + h * t else 1))) := by
  have hdef : evalF a b κ h c t = Method.call (OpQ.mul h t) (fun (ht : ℝ) =>
      Method.call (OpQ.const 1) (fun (one : ℝ) =>
        Method.call (OpQ.add one ht) (fun (s : ℝ) =>
          Method.call (OpQ.const 0) (fun (z : ℝ) =>
            Method.call (OpQ.le s z) (fun (nonpos : Bool) =>
              Method.call (OpQ.div (κ c) (if nonpos then one else s)) (fun (qt : ℝ) =>
                Method.call (OpQ.sub (b c) qt) (fun (dd : ℝ) =>
                  Method.call (OpQ.mul (a c) dd) Method.done))))))) := rfl
  rw [hdef]
  simp only [Method.link, Method.thenDo, exact, Method.ask, method_bind_eq,
    method_pure_eq, Method.Ensures]
  intro x x1 x2 x3 x4 x5 x6 x7
  rw [x7.property, x6.property, x5.property, x4.property, x3.property, x2.property,
    x1.property, x.property]
  by_cases hpos : 0 < 1 + h * t
  · have hnot : ¬ (1 + h * t ≤ 0) := by linarith
    simp [hpos, hnot]
  · have hle : 1 + h * t ≤ 0 := by linarith
    simp [hpos, hle]

theorem evalF_within (a b κ : Fin N → V) (h : V) (c : Fin N) (t : V) (hCost : ℕ) :
    (evalF a b κ h c t).Within (opFee hCost) 8 := by
  have hdef : evalF a b κ h c t = Method.call (OpQ.mul h t) (fun (ht : V) =>
      Method.call (OpQ.const 1) (fun (one : V) =>
        Method.call (OpQ.add one ht) (fun (s : V) =>
          Method.call (OpQ.const 0) (fun (z : V) =>
            Method.call (OpQ.le s z) (fun (nonpos : Bool) =>
              Method.call (OpQ.div (κ c) (if nonpos then one else s)) (fun (qt : V) =>
                Method.call (OpQ.sub (b c) qt) (fun (dd : V) =>
                  Method.call (OpQ.mul (a c) dd) Method.done))))))) := rfl
  rw [hdef]
  simp only [Method.Within, Method.Accounts, opFee]
  intro
  omega

end BlockFlow.Impl

import Engine.NativeRealActionRelations

/-! Small proof rules used by the bounded scalar controller frontend.
They keep Boolean tests and protected source parameters separate from
the source function's mathematical branch and iteration. -/

namespace Engine.NativeReal
open Formalgo

/-- Real RAM only needs strict less-than. A source weak inequality uses
the complementary strict comparison and the opposite branch. -/
theorem compare_if {Y : Type} (a b : ℝ) (yes no : Y) :
    (if (if b < a then (1 : ℝ) else 0) = 1 then no else yes) =
      (if decide (a ≤ b) = true then yes else no) := by
  by_cases h : a ≤ b
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

theorem eval_if {Y : Type} (condition : Prop) [Decidable condition] (yes no : Y) :
    (if decide condition = true then yes else no) = if condition then yes else no := by
  by_cases h : condition <;> simp [h]

theorem singleton_eq (f : Fin 1 → ℝ) : singletonOutput (f 0) = f :=
  singletonOutput.apply_symm_apply f

namespace Action
variable {l : FoldLayout}

/-- Observe the state after a conditional iteration, pushing the observation
through the branch without unfolding either branch's action. -/
theorem countdown_choose {S : Type} (pre : Action l) (test : RegisterExpr l)
    (yes no : Action l) (j : Fin l.params) (x : l.Input) (s : Registers l.params)
    (view : Registers l.params → S) :
    view (countdownStep (pre.thenDo (choose test yes no)) j x s) =
      if test.expr.eval (pre.run x s).read = 1 then
        view ((yes.run x (pre.run x s)).setParam j (s.paramsValue j - 1))
      else view ((no.run x (pre.run x s)).setParam j (s.paramsValue j - 1)) := by
  by_cases h : test.expr.eval (pre.run x s).read = 1
  · simp [countdownStep, thenDo, choose, h]
  · simp [countdownStep, thenDo, choose, h]

theorem countdown_preserves {body : Action l} {j k : Fin l.params}
    (h : k ≠ j) (hp : Preserves k body) (x : l.Input) (s : Registers l.params) :
    (countdownStep body j x s).paramsValue k = s.paramsValue k := by
  simp [countdownStep, Registers.setParam, Function.update, h, hp x s]

end Action
end Engine.NativeReal

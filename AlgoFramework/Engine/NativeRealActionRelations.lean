import Engine.NativeRealActionMachine

/-! Pointwise mathematical views of iterative register actions. The
invariant retains the source fields read by an iteration, while the
view contains only its changing mathematical state. -/

namespace Engine.NativeReal.Action
variable {l : FoldLayout}

theorem countdownEval_invariant (body : Action l) (j : Fin l.params) (x : l.Input)
    {S : Type} (view : Registers l.params → S) (f : S → S)
    (inv : Registers l.params → Prop)
    (stepInv : ∀ s, inv s → inv (countdownStep body j x s))
    (step : ∀ s, inv s → view (countdownStep body j x s) = f (view s))
    (n : Nat) (s : Registers l.params) (hs : inv s) :
    inv (countdownEval body j x n s).1 ∧
      view (countdownEval body j x n s).1 = f^[n] (view s) := by
  induction n generalizing s with
  | zero => exact ⟨hs, rfl⟩
  | succ n ih =>
    change inv (countdownEval body j x n (countdownStep body j x s)).1 ∧ _ = _
    obtain ⟨hi, hv⟩ := ih _ (stepInv s hs)
    refine ⟨hi, ?_⟩
    change view (countdownEval body j x n (countdownStep body j x s)).1 = _
    rw [hv, step s hs, Function.iterate_succ_apply]

/-- A common controller: compute an initial test, either return an early
result or initialize and run a bounded iterative action, and finally
report a scalar from its state. All components are independently
verified register actions. -/
noncomputable def conditionalIteration (pre : Action l) (test : RegisterExpr l)
    (yesInit body after early : Action l) (j : Fin l.params) (hp : Preserves j body) :
    Action l :=
  pre.thenDo (choose test (yesInit.thenDo ((iterate body j hp).thenDo after)) early)

/-- The controller can be reasoned about by a source-level iteration on
any mathematical state type. Its initialization, step, and final read are
separate proof obligations. -/
theorem conditionalIteration_result (pre : Action l) (test : RegisterExpr l)
    (init body after early : Action l) (j : Fin l.params) (hp : Preserves j body)
    (x : l.Input) (s : Registers l.params)
    {S : Type} (view : Registers l.params → S) (f : S → S) (result : S → ℝ)
    (inv : Registers l.params → Prop)
    (hinit : inv (init.run x (pre.run x s)))
    (hstepInv : ∀ t, inv t → inv (countdownStep body j x t))
    (hstep : ∀ t, inv t → view (countdownStep body j x t) = f (view t))
    (hresult : ∀ t, inv t → (after.run x t).acc = result (view t)) :
    let start := init.run x (pre.run x s)
    (conditionalIteration pre test init body after early j hp |>.run x s).acc =
      if test.expr.eval (pre.run x s).read = 1 then
        result (f^[⌊start.paramsValue j⌋₊] (view start))
      else (early.run x (pre.run x s)).acc := by
  let start := init.run x (pre.run x s)
  have hr := countdownEval_invariant body j x view f inv hstepInv hstep
    ⌊start.paramsValue j⌋₊ start hinit
  change (if test.expr.eval (pre.run x s).read = 1 then
      after.run x ((iterate body j hp).run x start) else early.run x (pre.run x s)).acc = _
  by_cases hc : test.expr.eval (pre.run x s).read = 1
  · simp only [if_pos hc]
    change (after.run x (countdownEval body j x ⌊start.paramsValue j⌋₊ start).1).acc = _
    rw [hresult _ hr.1, hr.2]
  · simp [hc]

end Engine.NativeReal.Action

import Engine.NativeRealAction

/-! Bounded iteration over a verified native-real action. A protected
parameter stores a countdown. The guard tests whether at least one
whole iteration remains. The mathematical count is the natural floor
of that parameter, so natural-valued source counters give exact counts. -/

namespace Engine.NativeReal.Action
open Formalgo

variable {l : FoldLayout}

private def counterTest (j : Fin l.params) : Code :=
  (binary .less l.flag (l.paramCell j) l.one).thenDo
    (binary .sub l.flag l.one l.flag)

private theorem flag_write (x : l.Input) (s : Registers l.params) (t : Memory)
    (h : l.Holds x t s) (v : ℝ) : l.Holds x (t.write l.flag v) s := by
  refine ⟨h.1.write _ _ (fun hf => l.not_fixed_flag (l.immutable_fixed hf)), ?_, ?_⟩
  · have hne : 0 ≠ l.flag := by unfold FoldLayout.flag; omega
    simpa [Tape.write, hne] using h.2.1
  · intro j
    have hne : l.paramCell j ≠ l.flag := by
      unfold FoldLayout.flag FoldLayout.paramCell FoldLayout.args; omega
    simpa [Tape.write, hne] using h.2.2 j

private theorem counterTest_runs (j : Fin l.params) (x : l.Input) (t : Memory)
    (s : Registers l.params) (h : l.Holds x t s) :
    ∃ u, (counterTest j).Runs sem t u 2 ∧ l.Holds x u s ∧
      u.read l.flag = (if ⌊s.paramsValue j⌋₊ = 0 then 0 else 1) := by
  let v : ℝ := if s.paramsValue j < 1 then 1 else 0
  let t₁ := t.write l.flag v
  have he : evalOp .less (t.read (l.paramCell j)) (t.read l.one) = v := by
    rw [h.2.2, h.1.one]
    rfl
  have hr₁ : (binary .less l.flag (l.paramCell j) l.one).Runs sem t t₁ 1 := by
    simpa only [t₁, he] using binary_runs t .less l.flag (l.paramCell j) l.one
  have hs₁ := flag_write x s t h v
  let z : ℝ := if ⌊s.paramsValue j⌋₊ = 0 then 0 else 1
  have he₂ : evalOp .sub (t₁.read l.one) (t₁.read l.flag) = z := by
    have hflag : t₁.read l.flag = v := by simp [t₁, Tape.write]
    rw [hs₁.1.one, hflag]
    by_cases hv : s.paramsValue j < 1 <;> simp [evalOp, z, v, Nat.floor_eq_zero, hv]
  let u := t₁.write l.flag z
  have hr₂ : (binary .sub l.flag l.one l.flag).Runs sem t₁ u 1 := by
    simpa only [u, he₂] using binary_runs t₁ .sub l.flag l.one l.flag
  exact ⟨u, hr₁.thenDo hr₂, flag_write x s t₁ hs₁ z, by simp [u, Tape.write, z]⟩

private def decrement (j : Fin l.params) : Code :=
  binary .sub (l.paramCell j) (l.paramCell j) l.one

private theorem decrement_runs (j : Fin l.params) (x : l.Input) (t : Memory)
    (s : Registers l.params) (h : l.Holds x t s) :
    ∃ u, (decrement j).Runs sem t u 1 ∧
      l.Holds x u (s.setParam j (s.paramsValue j - 1)) := by
  have he : evalOp .sub (t.read (l.paramCell j)) (t.read l.one) = s.paramsValue j - 1 := by
    rw [h.2.2, h.1.one]
    rfl
  exact ⟨_, by simpa only [decrement, he] using
    binary_runs t .sub (l.paramCell j) (l.paramCell j) l.one, h.setParam j _⟩

/-- One iteration runs the body then decreases the protected counter. -/
noncomputable def countdownStep (body : Action l) (j : Fin l.params) (x : l.Input)
    (s : Registers l.params) : Registers l.params :=
  (body.run x s).setParam j (s.paramsValue j - 1)

/-- The result and instruction count of a specified number of iterations.
The final failed loop test is included. -/
noncomputable def countdownEval (body : Action l) (j : Fin l.params) (x : l.Input) :
    Nat → Registers l.params → Registers l.params × Nat
  | 0, s => (s, 1)
  | n + 1, s =>
    let tail := countdownEval body j x n (countdownStep body j x s)
    (tail.1, body.work x s + 1 + 2 + tail.2 + 1)

theorem countdownEval_relation (body : Action l) (j : Fin l.params) (x : l.Input)
    {S : Type} (view : Registers l.params → S) (f : S → S)
    (step : ∀ s, view (countdownStep body j x s) = f (view s))
    (n : Nat) (s : Registers l.params) :
    view (countdownEval body j x n s).1 = f^[n] (view s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change view (countdownEval body j x n (countdownStep body j x s)).1 = _
    rw [ih, step, Function.iterate_succ_apply]

private def loopCode (body : Action l) (j : Fin l.params) : Code :=
  .loop (equal l.flag l.one) ((body.code.thenDo (decrement j)).thenDo (counterTest j))

private theorem loop_runs (body : Action l) (j : Fin l.params) (hp : Preserves j body)
    (x : l.Input) (s : Registers l.params) (t : Memory) (n : Nat)
    (h : l.Holds x t s) (hn : ⌊s.paramsValue j⌋₊ = n)
    (hf : t.read l.flag = (if n = 0 then 0 else 1)) :
    ∃ u, (loopCode body j).Runs sem t u (countdownEval body j x n s).2 ∧
      l.Holds x u (countdownEval body j x n s).1 := by
  induction n generalizing s t with
  | zero =>
    have he : sem.exec (equal l.flag l.one) t = (some false, t) := by
      apply equal_false
      rw [hf, h.1.one]
      simp
    exact ⟨t, CodeFragment.loop_stop he, h⟩
  | succ n ih =>
    have he : sem.exec (equal l.flag l.one) t = (some true, t) := by
      apply equal_true
      rw [hf, h.1.one]
      simp
    obtain ⟨t₁, hr₁, hs₁⟩ := body.correct x t s h
    obtain ⟨t₂, hr₂, hs₂⟩ := decrement_runs j x t₁ _ hs₁
    have hstep : l.Holds x t₂ (countdownStep body j x s) := by
      simpa only [countdownStep, hp x s] using hs₂
    obtain ⟨t₃, hr₃, hs₃, hf₃⟩ := counterTest_runs j x t₂ _ hstep
    have hn' : ⌊(countdownStep body j x s).paramsValue j⌋₊ = n := by
      simp [countdownStep, Registers.setParam, Nat.floor_sub_one, hn]
    obtain ⟨u, hu, hv⟩ := ih _ t₃ hs₃ hn' (by simpa only [hn'] using hf₃)
    refine ⟨u, ?_, hv⟩
    exact CodeFragment.loop_step he ((hr₁.thenDo hr₂).thenDo hr₃) hu

/-- The controller reuses the same body instruction graph for every
iteration. The protection proof rules out overwriting its countdown. -/
noncomputable def iterate (body : Action l) (j : Fin l.params) (hp : Preserves j body) :
    Action l where
  code := (counterTest j).thenDo (loopCode body j)
  run x s := (countdownEval body j x ⌊s.paramsValue j⌋₊ s).1
  work x s := 2 + (countdownEval body j x ⌊s.paramsValue j⌋₊ s).2
  correct x t s h := by
    obtain ⟨t₁, h₁, hs, hf⟩ := counterTest_runs j x t s h
    obtain ⟨u, hu, hv⟩ := loop_runs body j hp x s t₁ _ hs rfl hf
    exact ⟨u, h₁.thenDo hu, hv⟩

theorem iterate_relation (body : Action l) (j : Fin l.params) (hp : Preserves j body)
    (x : l.Input) {S : Type} (view : Registers l.params → S) (f : S → S)
    (step : ∀ s, view (countdownStep body j x s) = f (view s)) (s : Registers l.params) :
    view ((iterate body j hp).run x s) = f^[⌊s.paramsValue j⌋₊] (view s) :=
  countdownEval_relation body j x view f step _ s

end Engine.NativeReal.Action

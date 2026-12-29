import Engine.NativeRealControlScan

/-! Verified compositional actions over the scalar register state.
Every action has a finite instruction graph, mathematical state
transition and charged work, related by a machine execution proof.
The dataset is shared and cannot be modified by an action. -/

namespace Engine.NativeReal
open Formalgo

structure Action (l : FoldLayout) where
  code : Code
  run : l.Input → Registers l.params → Registers l.params
  work : l.Input → Registers l.params → Nat
  correct : ∀ x t s, l.Holds x t s →
    ∃ u, code.Runs sem t u (work x s) ∧ l.Holds x u (run x s)

namespace Action
variable {l : FoldLayout}

def skip : Action l where
  code := .skip Instruction
  run _ s := s
  work _ _ := 0
  correct _ t _ h := ⟨t, CodeFragment.runs_skip sem t, h⟩

noncomputable def acc (e : RegisterExpr l) : Action l where
  code := e.expr.compile 0 l.scratch
  run _ s := s.setAcc (e.expr.eval s.read)
  work _ _ := e.expr.work
  correct x t s h := l.acc_runs e x t s h

noncomputable def param (j : Fin l.params) (e : RegisterExpr l) : Action l where
  code := e.expr.compile (l.paramCell j) l.scratch
  run _ s := s.setParam j (e.expr.eval s.read)
  work _ _ := e.expr.work
  correct x t s h := l.param_runs e j x t s h

noncomputable def scan (e : ScanExpr l) : Action l where
  code := l.scanCall e
  run x s := s.setAcc (l.evaluate e.expr (l.withRegisters x s))
  work x _ := l.scanCallWork e x
  correct x t s h := l.scanCall_runs e x t s h

def thenDo (a b : Action l) : Action l where
  code := a.code.thenDo b.code
  run x s := b.run x (a.run x s)
  work x s := a.work x s + b.work x (a.run x s)
  correct x t s h := by
    obtain ⟨u, hu, hs⟩ := a.correct x t s h
    obtain ⟨v, hv, ht⟩ := b.correct x u _ hs
    exact ⟨v, hu.thenDo hv, ht⟩

/-- Evaluate a scalar test. Its value denotes true exactly when it equals
one. Only the selected branch is executed and charged. -/
noncomputable def choose (test : RegisterExpr l) (yes no : Action l) : Action l where
  code := (test.expr.compile l.flag l.scratch).thenDo
    (.choose (equal l.flag l.one) yes.code no.code)
  run x s := if test.expr.eval s.read = 1 then yes.run x s else no.run x s
  work x s := test.expr.work + (if test.expr.eval s.read = 1 then yes.work x s else no.work x s) + 1
  correct x t s h := by
    obtain ⟨u, hu, hs, hf⟩ := l.test_runs test x t s h
    by_cases hc : test.expr.eval s.read = 1
    · have he : sem.exec (equal l.flag l.one) u = (some true, u) :=
        equal_true _ _ _ (hf.trans (hc.trans hs.1.one.symm))
      obtain ⟨v, hv, hh⟩ := yes.correct x u s hs
      refine ⟨v, ?_, by simpa [hc] using hh⟩
      simpa [hc, Nat.add_assoc] using
        hu.thenDo (CodeFragment.Runs.choose_true (no := no.code) he hv)
    · have he : sem.exec (equal l.flag l.one) u = (some false, u) := by
        apply equal_false
        rw [hf, hs.1.one]
        exact hc
      obtain ⟨v, hv, hh⟩ := no.correct x u s hs
      refine ⟨v, ?_, by simpa [hc] using hh⟩
      simpa [hc, Nat.add_assoc] using
        hu.thenDo (CodeFragment.Runs.choose_false (yes := yes.code) he hv)

/-- A protected parameter is a register that an action leaves unchanged.
It can hold a countdown across arbitrarily complex branch and scan code. -/
def Preserves (j : Fin l.params) (a : Action l) : Prop :=
  ∀ x s, (a.run x s).paramsValue j = s.paramsValue j

theorem preserves_skip (j : Fin l.params) : Preserves j (skip : Action l) := fun _ _ => rfl
theorem preserves_acc (j : Fin l.params) (e : RegisterExpr l) :
    Preserves j (acc e) := fun _ _ => rfl
theorem preserves_param {j k : Fin l.params} (h : j ≠ k) (e : RegisterExpr l) :
    Preserves j (param k e) := by
  intro x s
  simp [param, Registers.setParam, Function.update, h]
theorem preserves_scan (j : Fin l.params) (e : ScanExpr l) :
    Preserves j (scan e) := fun _ _ => rfl
theorem Preserves.thenDo {j : Fin l.params} {a b : Action l}
    (ha : Preserves j a) (hb : Preserves j b) : Preserves j (a.thenDo b) := by
  intro x s
  exact (hb x (a.run x s)).trans (ha x s)
theorem Preserves.choose {j : Fin l.params} {a b : Action l} (e : RegisterExpr l)
    (ha : Preserves j a) (hb : Preserves j b) : Preserves j (choose e a b) := by
  intro x s
  change (if e.expr.eval s.read = 1 then a.run x s else b.run x s).paramsValue j = _
  split
  · exact ha x s
  · exact hb x s

end Action
end Engine.NativeReal

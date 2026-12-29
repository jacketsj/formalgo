import Engine.NativeRealControlState

/-! Compile scalar assignments and tests over the mutable native-real
register file. Expression scratch is separate from both the registers
and the immutable dataset. -/

namespace Engine.NativeReal
open Formalgo

structure CheckedExpr (l : FoldLayout) (limit : Nat) where
  expr : Expr
  readBound : expr.maxRead ≤ limit
  scratchBound : expr.scratchWords ≤ l.scratchWords

abbrev RegisterExpr (l : FoldLayout) := CheckedExpr l (1 + l.params)
abbrev ScanExpr (l : FoldLayout) := CheckedExpr l l.args

namespace FoldLayout
variable (l : FoldLayout)

private theorem regExpr_runs (e : RegisterExpr l) (x : l.Input) (t : Memory)
    (s : Registers l.params) (h : l.Holds x t s) (dst : Nat) (hdst : dst < l.scratch) :
    ∃ u, (e.expr.compile dst l.scratch).Runs sem t u e.expr.work ∧
      u.read dst = e.expr.eval s.read ∧
      ∀ a, a ≠ dst → a < l.scratch ∨ l.base ≤ a → u.read a = t.read a := by
  have hread : e.expr.maxRead ≤ l.scratch := by
    have h := e.readBound
    unfold scratch args
    omega
  obtain ⟨u, hu, hv, frame⟩ := e.expr.compile_runs t dst l.scratch hread hdst
  refine ⟨u, hu, ?_, ?_⟩
  · rw [hv]
    apply e.expr.eval_congr
    intro a ha
    exact h.read a (ha.trans_le e.readBound)
  · intro a hne hr
    exact frame a hne (hr.imp id (fun hb => by
      have := e.scratchBound
      unfold base at hb
      omega))

theorem acc_runs (e : RegisterExpr l) (x : l.Input) (t : Memory) (s : Registers l.params)
    (h : l.Holds x t s) :
    ∃ u, (e.expr.compile 0 l.scratch).Runs sem t u e.expr.work ∧
      l.Holds x u (s.setAcc (e.expr.eval s.read)) := by
  obtain ⟨u, hu, hv, frame⟩ := l.regExpr_runs e x t s h 0 (by unfold scratch args; omega)
  refine ⟨u, hu, ?_, hv, ?_⟩
  · apply h.1.frame
    intro a ha
    exact frame a (l.immutable_safe ha).1 (l.immutable_safe ha).2.2
  · intro j
    rw [frame _ (by unfold paramCell; omega) (.inl (by unfold paramCell scratch args; omega))]
    exact h.2.2 j

theorem param_runs (e : RegisterExpr l) (j : Fin l.params) (x : l.Input) (t : Memory)
    (s : Registers l.params) (h : l.Holds x t s) :
    ∃ u, (e.expr.compile (l.paramCell j) l.scratch).Runs sem t u e.expr.work ∧
      l.Holds x u (s.setParam j (e.expr.eval s.read)) := by
  obtain ⟨u, hu, hv, frame⟩ := l.regExpr_runs e x t s h (l.paramCell j)
    (by unfold paramCell scratch args; omega)
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · apply h.1.frame
    intro a ha
    exact frame a (l.immutable_param_ne ha j) (l.immutable_safe ha).2.2
  · rw [frame 0 (by unfold paramCell; omega) (.inl (by unfold scratch args; omega))]
    exact h.2.1
  · intro k
    by_cases hk : k = j
    · subst k
      simpa [Registers.setParam] using hv
    · have hne : l.paramCell k ≠ l.paramCell j := by simpa [paramCell, Fin.ext_iff] using hk
      rw [frame _ hne (.inl (by unfold paramCell scratch args; omega))]
      simp [Registers.setParam, Function.update, hk, h.2.2]

theorem test_runs (e : RegisterExpr l) (x : l.Input) (t : Memory)
    (s : Registers l.params) (h : l.Holds x t s) :
    ∃ u, (e.expr.compile l.flag l.scratch).Runs sem t u e.expr.work ∧
      l.Holds x u s ∧ u.read l.flag = e.expr.eval s.read := by
  obtain ⟨u, hu, hv, frame⟩ := l.regExpr_runs e x t s h l.flag (by unfold flag scratch; omega)
  refine ⟨u, hu, ⟨?_, ?_, ?_⟩, hv⟩
  · apply h.1.frame
    intro a ha
    have hne : a ≠ l.flag := fun h => l.not_fixed_flag (h ▸ l.immutable_fixed ha)
    exact frame a hne (l.immutable_safe ha).2.2
  · rw [frame 0 (by unfold flag; omega) (.inl (by unfold scratch args; omega))]
    exact h.2.1
  · intro j
    rw [frame _ (by unfold paramCell flag args; omega)
      (.inl (by unfold paramCell scratch args; omega))]
    exact h.2.2 j

end FoldLayout
end Engine.NativeReal

import Formalgo.Lib.IR.Semantics

/-! Widening the ambient integer cap preserves successful expression evaluation
and complete IR executions, including their exact work. -/
namespace MachineKit.Control
open Formalgo.Lib.IR

theorem widen_bin {W V : Nat} {op : BinOp} {a b v : Nat}
    (h : evalBinOp W op a b = some v) (le : W ≤ V) : evalBinOp V op a b = some v := by
  cases op <;> simp only [evalBinOp] at h ⊢ <;> split at h <;> rename_i hc <;>
    first
    | contradiction
    | split <;> first | exact h | omega

theorem widen_eval {W V : Nat} {env : Env} {e : Expr} {v : Nat}
    (h : evalExpr W env e = some v) (le : W ≤ V) : evalExpr V env e = some v := by
  induction e generalizing v with
  | lit n =>
    simp only [evalExpr] at h ⊢
    split at h
    · rename_i hc
      rw [if_pos (Nat.lt_of_lt_of_le hc le)]
      exact h
    · contradiction
  | var i =>
    simp only [evalExpr] at h ⊢
    split at h
    · rename_i hc
      rw [if_pos (Nat.lt_of_lt_of_le hc le)]
      exact h
    · contradiction
  | bin op a b ih₁ ih₂ =>
    simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx, y, hy, hb⟩ := h
    exact ⟨x, ih₁ hx, y, ih₂ hy, widen_bin hb le⟩

theorem widen_evals {W V : Nat} {env : Env} {es : List Expr} {vs : List Nat}
    (h : evalExprs W env es = some vs) (le : W ≤ V) : evalExprs V env es = some vs := by
  induction es generalizing vs with
  | nil => exact h
  | cons e es ih =>
    simp only [evalExprs, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨v, hv, rest, hr, rfl⟩ := h
    exact ⟨v, widen_eval hv le, rest, ih hr, rfl⟩

/-- Every successful big-step execution remains valid at any larger word cap. -/
theorem widen_exec {procs : List Proc} {W V : Nat} {s : Stmt} {st st' : State} {k : Nat}
    (h : Exec procs W s st st' k) (le : W ≤ V) : Exec procs V s st st' k := by
  induction h with
  | skip st => exact Exec.skip st
  | seq _ _ ih₁ ih₂ => exact Exec.seq ih₁ ih₂
  | setVar st he => exact Exec.setVar st (widen_eval he le)
  | alloc st hn hi hb =>
    exact Exec.alloc st (widen_eval hn le) (widen_eval hi le) (Nat.lt_of_lt_of_le hb le)
  | load st hb hi ha hj hv =>
    exact Exec.load st (widen_eval hb le) (widen_eval hi le) ha hj (Nat.lt_of_lt_of_le hv le)
  | store st hb hi hv ha hj =>
    exact Exec.store st (widen_eval hb le) (widen_eval hi le) (widen_eval hv le) ha hj
  | lenOf st hb ha hs => exact Exec.lenOf st (widen_eval hb le) ha (Nat.lt_of_lt_of_le hs le)
  | ifTrue he hv _ ih => exact Exec.ifTrue (widen_eval he le) hv ih
  | ifFalse he _ ih => exact Exec.ifFalse (widen_eval he le) ih
  | whileFalse he => exact Exec.whileFalse (widen_eval he le)
  | whileTrue he hv _ _ ih₁ ih₂ => exact Exec.whileTrue (widen_eval he le) hv ih₁ ih₂
  | call hp ha hargs hrets _ hbound ih =>
    exact Exec.call hp (widen_evals ha le) hargs hrets ih
      (fun r hr => Nat.lt_of_lt_of_le (hbound r hr) le)
  | withArena _ ih => exact Exec.withArena ih
  | readIn st hin hx => exact Exec.readIn st hin (Nat.lt_of_lt_of_le hx le)
  | writeOut st he => exact Exec.writeOut st (widen_eval he le)

end MachineKit.Control

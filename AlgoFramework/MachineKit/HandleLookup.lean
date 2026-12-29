import MachineKit.Handles

namespace MachineKit.Control.Handles
open Formalgo.Lib.IR

/-- Rename the variables of a source expression into the source register slots. -/
def liftExpr : Expr → Expr
  | .lit v => .lit v
  | .var x => .var (reg x)
  | .bin op lhs rhs => .bin op (liftExpr lhs) (liftExpr rhs)

/-- Translating an expression preserves its result under the register view. -/
theorem View.eval {n : Nat} {s t : State} (h : View n s t)
    {W v : Nat} {e : Expr} (ok : evalExpr W s.env e = some v) :
    evalExpr W t.env (liftExpr e) = some v := by
  have same : evalExpr W t.env (liftExpr e) = evalExpr W s.env e := by
    clear ok
    induction e with
    | lit c => rfl
    | var x => simp [liftExpr, evalExpr, h.vars]
    | bin op lhs rhs ihL ihR =>
      simp only [liftExpr, evalExpr, ihL, ihR]
  exact same.trans ok

/-- Resolve a logical block number into the scratch register by testing the
visible block indices in descending order and using the gap for the suffix. -/
def resolve : Nat → Expr → Stmt
  | 0, arg => .setVar scratch (.bin .add arg (.var gap))
  | n + 1, arg =>
      .ifThenElse (.bin .eq arg (.lit n)) (.setVar scratch (.var (ptr n))) (resolve n arg)

/-- Address resolution uses no procedure calls. -/
theorem resolve_formed (n : Nat) (arg : Expr) : (resolve n arg).wfCalls [] := by
  induction n with
  | zero => simp [resolve, Stmt.wfCalls]
  | succ n ih => simp [resolve, Stmt.wfCalls, ih]

/-- Address resolution updates only the scratch register and terminates within
one assignment and at most one test for each visible block. -/
theorem resolve_exec {n W b : Nat} {t : State} {arg : Expr}
    (one : 1 < W) (hn : n ≤ W) (he : evalExpr W t.env arg = some b)
    (ha : address n t.env b < W) :
    ∃ k, Exec [] W (resolve n arg) t {t with env := t.env.set scratch (address n t.env b)} k ∧
      k ≤ n+1 := by
  induction n with
  | zero =>
    have ha' : b + t.env gap < W := by
      simpa [address] using ha
    have hg : t.env gap < W := by omega
    refine ⟨1, Exec.setVar t ?_, by omega⟩
    simp [evalExpr, evalBinOp, address, he, hg, ha']
  | succ n ih =>
    have hlt : n < W := by omega
    by_cases hb : b = n
    · subst b
      have haddr : address (n+1) t.env n = t.env (ptr n) := by
        simp [address]
      have hp : t.env (ptr n) < W := haddr ▸ ha
      refine ⟨2, Exec.ifTrue (v := 1) ?_ (by decide) (Exec.setVar t ?_), by omega⟩
      · simp [evalExpr, evalBinOp, he, hlt, one]
      · simp [evalExpr, haddr, hp]
    · have haddr : address (n+1) t.env b = address n t.env b := by
        have hiff : b < n+1 ↔ b < n := by omega
        simp [address, hiff]
      obtain ⟨k, hk, hcost⟩ := ih (by omega) (haddr ▸ ha)
      rw [haddr]
      refine ⟨k+1, Exec.ifFalse ?_ hk, by omega⟩
      simp [evalExpr, evalBinOp, he, hlt, hb, one]

end MachineKit.Control.Handles

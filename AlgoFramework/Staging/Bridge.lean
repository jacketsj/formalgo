import Staging.Rules
import Formalgo.Lib.IR.Specification

/-!
# Connecting structured passes to AlgoIR

LLM-generated; not checked by a human.
-/

namespace Staging
open Formalgo Formalgo.Lib.IR

/-- Testing an invalid expression has no successful execution. -/
def ir (ps : List Proc) (W : ℕ) : Model Stmt Expr State where
  action := Exec ps W
  check := fun e s b => match b with
    | true => ∃ n, evalExpr W s.env e = some n ∧ n ≠ 0
    | false => evalExpr W s.env e = some 0

def emit : Program Stmt Expr → Stmt
  | .act a => a
  | .seq a b => .seq (emit a) (emit b)
  | .branch e a b => .ifThenElse e (emit a) (emit b)
  | .loop e a => .whileLoop e (emit a)

theorem exec_emit {ps : List Proc} {W : ℕ} {a s t n}
    (h : Run (ir ps W) a s t n) : Exec ps W (emit a) s t n := by
  induction h with
  | act h => exact h
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | yes h _ ih =>
    obtain ⟨_, he, hn⟩ := h
    exact .ifTrue he hn ih
  | no h _ ih => exact .ifFalse h ih
  | stop h => exact .whileFalse h
  | more h _ _ ih₁ ih₂ =>
    obtain ⟨_, he, hn⟩ := h
    exact .whileTrue he hn ih₁ ih₂

/-- Infer the entry frame size from emitted code. Calls must still link to valid procedures. -/
def assemble (ps : List Proc) (a : Program Stmt Expr) : Prog :=
  ⟨ps, (emit a).maxVar, emit a⟩

theorem assembly_wf (ps : List Proc) (a : Program Stmt Expr)
    (hc : (emit a).wfCalls ps) (hp : ∀ pr ∈ ps, pr.wfVars ∧ pr.body.wfCalls ps) :
    (assemble ps a).wf := ⟨le_rfl, hc, hp⟩

end Staging

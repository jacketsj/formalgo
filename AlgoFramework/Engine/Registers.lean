import Engine.Iteration
import Engine.Publish

/-! Local contracts for bounded scalar expressions. LLM-generated, unreviewed. -/
namespace Engine.Registers
open Formalgo Formalgo.Lib.IR
abbrev Pair := ℕ × ℕ

/-- The input state occupies slots zero and one. A local expression can
use any operation whose intermediates fit whenever its arguments fit. -/
class Scalar (f : Pair → ℕ) where
  code : Expr
  eval : ∀ (x : Pair) (s : Env) (w : ℕ), s 0 = x.1 → s 1 = x.2 →
    1 < w → x.1 < w → x.2 < w → evalExpr w s code = some (f x)

class Lower (a : Iteration Pair ℕ) where
  test : Scalar a.test
  first : Scalar (fun x => (a.next x).1)
  second : Scalar (fun x => (a.next x).2)
  result : Scalar a.result

class Small (budget : Pair → ℕ) : Prop where
  growth : ∃ C : ℕ, ∀ x, budget x ≤ C * (inputMetric x + 2)

def body (a : Iteration Pair ℕ) [h : Lower a] : Stmt :=
  .seq (.setVar 2 h.first.code) (.seq (.setVar 1 h.second.code) (.setVar 0 (.var 2)))

def loop (a : Iteration Pair ℕ) [h : Lower a] : Stmt :=
  .whileLoop h.test.code (body a)

def code (a : Iteration Pair ℕ) [h : Lower a] : Prog :=
  program (.seq (.readIn 0) (.seq (.readIn 1) (.seq (loop a) (.writeOut h.result.code))))

end Engine.Registers

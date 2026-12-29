import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

/-!
# AlgoIR: High-Level Typed Block-Heap Intermediate Representation (`Formalgo/Lib/IR/Syntax`)

LLM-generated; not checked by a human.

`AlgoIR` is a clean structured imperative language designed to be the **single** compilation
target for all Formalgo word-RAM algorithms:

- **Lexically scoped local variables** (`Var := ℕ`): each procedure executes in its own fresh
  call frame, so callers never save/restore scratch slots or worry about register clobbering.
- **CompCert-style block-structured heap** (`BlockId := ℕ`): `alloc` returns a fresh array block
  with O(1) `load`, `store`, and `lenOf`; distinct blocks are disjoint by construction.
- **O(1) arena regions** (`withArena`): bulk-frees all blocks allocated inside a scoped region.
- **Stream tape I/O** (`readIn`, `writeOut`): reads `ℕ`s from `Code.encode input` and appends
  `ℕ`s to `Code.encode output`, decoupling algorithms from raw `BitVec w` tape layout.
- **Unbounded `ℕ` arithmetic** guarded only by an ambient value cap `W` (discharged once by
  `TDAlgorithm.scale` during compilation to `tdWordRAM`).
-/

namespace Formalgo.Lib.IR

/-- Local variable index within the current procedure's call frame. -/
abbrev Var := ℕ

/-- Procedure index into `Prog.procs`. -/
abbrev ProcId := ℕ

/-- Abstract heap block identifier (distinct blocks never alias). -/
abbrev BlockId := ℕ

/-- Binary operations supported by `AlgoIR`. -/
inductive BinOp where
  | add
  | sub
  | mul
  | div
  | less
  | eq
  | ne
  | le
  | and
  | or
  deriving DecidableEq, Repr

/-- Pure side-effect-free expressions over local variables. -/
inductive Expr where
  | lit (n : ℕ)
  | var (x : Var)
  | bin (op : BinOp) (lhs rhs : Expr)
  deriving DecidableEq, Repr

/-- Structured imperative statements with block-structured heap, scoped calls, and tape I/O. -/
inductive Stmt where
  | skip
  | seq (s₁ s₂ : Stmt)
  | setVar (dst : Var) (e : Expr)
  | alloc (dst : Var) (len init : Expr)
  | load (dst : Var) (blk idx : Expr)
  | store (blk idx val : Expr)
  | lenOf (dst : Var) (blk : Expr)
  | ifThenElse (cond : Expr) (t f : Stmt)
  | whileLoop (cond : Expr) (body : Stmt)
  | call (rets : List Var) (fn : ProcId) (args : List Expr)
  | withArena (body : Stmt)
  | readIn (dst : Var)
  | writeOut (val : Expr)
  deriving DecidableEq, Repr

/-- A lexically scoped procedure with named parameter slots, return slots, and local frame size. -/
structure Proc where
  /-- Formal parameter variable indices in the callee frame. -/
  params : List Var
  /-- Return variable indices read from the callee frame upon return. -/
  returns : List Var
  /-- Number of local variable slots in this procedure's frame (all accessed vars `< numLocals`). -/
  numLocals : ℕ
  /-- Procedure body. -/
  body : Stmt
  deriving DecidableEq, Repr

/-- A complete `AlgoIR` program: procedure table plus entry statement `main`. -/
structure Prog where
  /-- Table of callable procedures (supports arbitrary mutual/self recursion). -/
  procs : List Proc := []
  /-- Number of local variable slots in `main`. -/
  mainLocals : ℕ
  /-- Entry statement. -/
  main : Stmt
  deriving DecidableEq, Repr

/-- Whether an expression uses `.mul` or `.div`. -/
def Expr.usesMulDiv : Expr → Bool
  | .lit _ | .var _ => false
  | .bin .mul e₁ e₂ | .bin .div e₁ e₂ => true || e₁.usesMulDiv || e₂.usesMulDiv
  | .bin _ e₁ e₂ => e₁.usesMulDiv || e₂.usesMulDiv

/-- Whether a statement uses `.mul` or `.div`
(programs without them run on `[.less, .add, .sub]`). -/
def Stmt.usesMulDiv : Stmt → Bool
  | .skip | .readIn _ => false
  | .seq s₁ s₂ => s₁.usesMulDiv || s₂.usesMulDiv
  | .setVar _ e | .lenOf _ e | .writeOut e => e.usesMulDiv
  | .alloc _ e₁ e₂ | .load _ e₁ e₂ => e₁.usesMulDiv || e₂.usesMulDiv
  | .store e₁ e₂ e₃ => e₁.usesMulDiv || e₂.usesMulDiv || e₃.usesMulDiv
  | .ifThenElse c t f => c.usesMulDiv || t.usesMulDiv || f.usesMulDiv
  | .whileLoop c b => c.usesMulDiv || b.usesMulDiv
  | .call _ _ args => args.any Expr.usesMulDiv
  | .withArena b => b.usesMulDiv

/-- Whether any expression in `prog` uses `.mul` or `.div`. -/
def Prog.usesMulDiv (p : Prog) : Bool :=
  p.main.usesMulDiv || p.procs.any fun pr => pr.body.usesMulDiv

/-- Maximum variable index + 1 referenced by an expression (for static frame checking). -/
def Expr.maxVar : Expr → ℕ
  | .lit _ => 0
  | .var x => x + 1
  | .bin _ e₁ e₂ => max e₁.maxVar e₂.maxVar

/-- Maximum variable index + 1 referenced by a statement. -/
def Stmt.maxVar : Stmt → ℕ
  | .skip => 0
  | .seq s₁ s₂ => max s₁.maxVar s₂.maxVar
  | .setVar x e => max (x + 1) e.maxVar
  | .alloc x e₁ e₂ => max (x + 1) (max e₁.maxVar e₂.maxVar)
  | .load x e₁ e₂ => max (x + 1) (max e₁.maxVar e₂.maxVar)
  | .store e₁ e₂ e₃ => max e₁.maxVar (max e₂.maxVar e₃.maxVar)
  | .lenOf x e => max (x + 1) e.maxVar
  | .ifThenElse c t f => max c.maxVar (max t.maxVar f.maxVar)
  | .whileLoop c b => max c.maxVar b.maxVar
  | .call rets _ args =>
      max (rets.foldl (fun acc v => max acc (v + 1)) 0)
          (args.foldl (fun acc e => max acc e.maxVar) 0)
  | .withArena b => b.maxVar
  | .readIn x => x + 1
  | .writeOut e => e.maxVar

/-- Static well-formedness check for a procedure: all local variable indices fit in `numLocals`. -/
def Proc.wfVars (pr : Proc) : Prop :=
  pr.body.maxVar ≤ pr.numLocals ∧
  (∀ v ∈ pr.params, v < pr.numLocals) ∧
  (∀ v ∈ pr.returns, v < pr.numLocals)

/-- Static well-formedness check for calls: every `call` targets a valid procedure with matching
argument and return arities. -/
def Stmt.wfCalls (procs : List Proc) : Stmt → Prop
  | .skip | .setVar _ _ | .alloc _ _ _ | .load _ _ _ | .store _ _ _
  | .lenOf _ _ | .readIn _ | .writeOut _ => True
  | .seq s₁ s₂ => s₁.wfCalls procs ∧ s₂.wfCalls procs
  | .ifThenElse _ t f => t.wfCalls procs ∧ f.wfCalls procs
  | .whileLoop _ b | .withArena b => b.wfCalls procs
  | .call rets fn args =>
      ∃ h : fn < procs.length,
        args.length = (procs[fn]).params.length ∧
        rets.length = (procs[fn]).returns.length

/-- Static well-formedness of an `AlgoIR` program. -/
def Prog.wf (p : Prog) : Prop :=
  p.main.maxVar ≤ p.mainLocals ∧
  p.main.wfCalls p.procs ∧
  ∀ pr ∈ p.procs, pr.wfVars ∧ pr.body.wfCalls p.procs

end Formalgo.Lib.IR

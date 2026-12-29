import Formalgo.Lib.IR.Pass2.Base

/-! Static operation checks on the source syntax, with preservation through
both compiler passes. Procedure bodies and argument expressions are checked
even when a call site is unreachable. -/

namespace MachineKit.Capabilities
open Formalgo Formalgo.Lib.IR

/-- Check each binary operation appearing in an expression. -/
def exprAllowed (allowed : BinOp → Bool) : Expr → Bool
  | .lit _ | .var _ => true
  | .bin op l r => exprAllowed allowed l && exprAllowed allowed r && allowed op

/-- Check each expression in a statement and its nested statements. -/
def stmtAllowed (allowed : BinOp → Bool) : Stmt → Bool
  | .skip | .readIn _ => true
  | .seq a b => stmtAllowed allowed a && stmtAllowed allowed b
  | .setVar _ e | .lenOf _ e | .writeOut e => exprAllowed allowed e
  | .alloc _ a b | .load _ a b => exprAllowed allowed a && exprAllowed allowed b
  | .store a b c => exprAllowed allowed a && exprAllowed allowed b && exprAllowed allowed c
  | .ifThenElse c t f => exprAllowed allowed c && stmtAllowed allowed t && stmtAllowed allowed f
  | .whileLoop c b => exprAllowed allowed c && stmtAllowed allowed b
  | .call _ _ args => args.all (exprAllowed allowed)
  | .withArena b => stmtAllowed allowed b

/-- Check the entire program, including all procedure bodies. -/
def progAllowed (allowed : BinOp → Bool) (prog : Prog) : Bool :=
  stmtAllowed allowed prog.main && prog.procs.all (fun pr => stmtAllowed allowed pr.body)

/-- Check whether a block instruction uses an allowed binary operation. -/
def blockAllowed (allowed : BinOp → Bool) : BlockInstr → Bool
  | .bin op _ _ _ => allowed op
  | _ => true

theorem compileExpr_allowed (allowed : BinOp → Bool) (e : Expr) (tmp : Nat) :
    (compileExpr e tmp).all (blockAllowed allowed) = exprAllowed allowed e := by
  induction e generalizing tmp with
  | lit _ | var _ => rfl
  | bin op l r ihl ihr =>
    simp [compileExpr, exprAllowed, blockAllowed, List.all_append, Bool.and_assoc, ihl, ihr]

theorem compileExprs_allowed (allowed : BinOp → Bool) (es : List Expr) (base : Nat) :
    (compileExprs es base).all (blockAllowed allowed) = es.all (exprAllowed allowed) := by
  induction es generalizing base with
  | nil => rfl
  | cons e rest ih =>
    simp [compileExprs, List.all_append, compileExpr_allowed, ih]

theorem compileStmt_allowed (allowed : BinOp → Bool) (env : CompileEnv)
    (s : Stmt) (pc : Nat) (rt : List Nat) :
    (compileStmt env s pc rt).1.all (blockAllowed allowed) = stmtAllowed allowed s := by
  induction s generalizing pc rt <;>
    simp [compileStmt, stmtAllowed, List.all_append, blockAllowed, compileExpr_allowed,
      compileExprs_allowed, Bool.and_assoc, *]

theorem compileProcs_allowed (allowed : BinOp → Bool) (env : CompileEnv)
    (procs : List Proc) (pc : Nat) (rt : List Nat) :
    (compileProcs env procs pc rt).1.all (blockAllowed allowed) =
      procs.all (fun pr => stmtAllowed allowed pr.body) := by
  induction procs generalizing pc rt with
  | nil => rfl
  | cons pr rest ih =>
    simp [compileProcs, List.all_append, compileStmt_allowed, blockAllowed, ih]

/-- The first compiler pass preserves the source-level operation check exactly. -/
theorem compileBlock_allowed (allowed : BinOp → Bool) (prog : Prog) :
    (compileBlock prog).code.all (blockAllowed allowed) = progAllowed allowed prog := by
  simp [compileBlock, List.all_append, compileStmt_allowed, compileProcs_allowed,
    blockAllowed, progAllowed]

local instance : DecidableEq WordRAM.Operation := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-- The arena lowering needs addition, subtraction and comparison for bookkeeping.
Given these operations, the only additional requirements are multiplication
and division, each independently required by its corresponding source operation. -/
def operationAllowed (ops : List WordRAM.Operation) : BinOp → Bool
  | .mul => decide (WordRAM.Operation.mul ∈ ops)
  | .div => decide (WordRAM.Operation.div ∈ ops)
  | _ => true

private theorem lowerInstr_allowed {ops : List WordRAM.Operation}
    (hL : .less ∈ ops) (hA : .add ∈ ops) (hS : .sub ∈ ops)
    (bp : BlockProg) (p : Nat) (bi : BlockInstr)
    (h : blockAllowed (operationAllowed ops) bi = true) :
    ∀ ins ∈ lowerInstr bp p bi, ins.supported ops := by
  cases bi <;>
    try (exact Arena.lowerInstr_supported hL hA hS bp p _ (.inl rfl))
  case bin op dst l r =>
    cases op <;> try (exact Arena.lowerInstr_supported hL hA hS bp p _ (.inl rfl))
    all_goals
      intro ins hins
      simp only [lowerInstr, List.mem_append] at hins
      rcases hins with ((hmem | hmem) | hmem) | hmem
      · exact Arena.emitLoadLocal_supported hA _ _ ins hmem
      · exact Arena.emitLoadLocal_supported hA _ _ ins hmem
      · simp_all [emitBinOp, NatInstr.supported, NatBinOp.toWordOp, blockAllowed,
          operationAllowed]
      · exact Arena.emitStoreLocal_supported hA _ _ ins hmem

/-- Independently check multiplication and division capabilities of the flat
arena machine, assuming the three operations needed for bookkeeping. -/
theorem compileNat_allowed (ops : List WordRAM.Operation) (bp : BlockProg)
    (hL : .less ∈ ops) (hA : .add ∈ ops) (hS : .sub ∈ ops)
    (h : bp.code.all (blockAllowed (operationAllowed ops)) = true) :
    (compileNat bp).supported ops := by
  refine ⟨hL, hA, hS, ?_⟩
  have hBody : ∀ (xs : List BlockInstr) (p : Nat),
      xs.all (blockAllowed (operationAllowed ops)) = true →
      ∀ ins ∈ compileBodyAux bp p xs, ins.supported ops := by
    intro xs p hxs
    induction xs generalizing p with
    | nil => simp [compileBodyAux]
    | cons bi rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hxs
      intro ins hins
      rw [compileBodyAux, List.mem_append] at hins
      rcases hins with hmem | hmem
      · exact lowerInstr_allowed hL hA hS bp p bi hxs.1 ins hmem
      · exact ih (p + lowerInstrLen bi) hxs.2 ins hmem
  intro ins hins
  simp only [compileNat, List.mem_append] at hins
  rcases hins with ((hmem | hmem) | hmem) | hmem
  · simp only [emitPrologue, List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> trivial
  · exact hBody bp.code 3 h ins hmem
  · exact Arena.emitRetDispatchAux_supported bp _ _ _ ins hmem
  · simp only [emitHaltEpilogue, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false] at hmem
    rcases hmem with ((rfl | rfl) | hmem) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · trivial
    · trivial
    · exact Arena.emitLoadLane_supported hA _ _ _ ins hmem
    all_goals first | exact hA | trivial

/-- A source-level operation check suffices for the supported-operation premise
of a portable or word RAM backend. -/
theorem compile_supported (ops : List WordRAM.Operation) (prog : Prog)
    (hL : .less ∈ ops) (hA : .add ∈ ops) (hS : .sub ∈ ops)
    (h : progAllowed (operationAllowed ops) prog = true) :
    (compileNat (compileBlock prog)).supported ops :=
  compileNat_allowed ops (compileBlock prog) hL hA hS (by
    rw [compileBlock_allowed]
    exact h)

/-- Check that the source program has no natural division. -/
def noDiv (prog : Prog) : Bool :=
  progAllowed (operationAllowed [.less, .add, .sub, .mul]) prog

/-- No natural division is introduced by either compiler pass. -/
theorem compile_noDiv (prog : Prog) (h : noDiv prog = true) :
    ∀ d l r, NatInstr.bin .div d l r ∉ compileNat (compileBlock prog) := by
  have hs := compile_supported [.less, .add, .sub, .mul] prog
    (by simp) (by simp) (by simp) h
  intro d l r hm
  have hi := hs.2.2.2 (.bin .div d l r) hm
  simp [NatInstr.supported, NatBinOp.toWordOp] at hi

end MachineKit.Capabilities

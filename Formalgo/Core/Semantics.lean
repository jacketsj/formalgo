import Mathlib.Tactic.TypeStar

/-!
# Semantics
-/

namespace Formalgo

/-- The effect of each instruction on memory. -/
structure Semantics (Instruction Outcome Memory : Type*) where
  /-- Execute an instruction: its outcome (`none` halts) and the new memory. -/
  exec : Instruction → Memory → Option Outcome × Memory

end Formalgo

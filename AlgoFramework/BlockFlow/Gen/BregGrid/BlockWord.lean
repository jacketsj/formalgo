import BlockFlow.Gen.BregGrid.ScalarWord
import Engine.FixedGridBlockSolve

/-! The composed sparse block machine constructs its entire coefficient
row, including nested cached predictions, before running the scalar
solver. The mathematical predicate is the original scalar finite
response contract for that internally constructed equation. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.BlockSolve Formalgo MachineKit

theorem block_word : ∃ C : Nat,
    (tdWordRAM Portable.wordArithmetic).SolvableWithin
      (⟨fun x y => ScalarValid (rootInput x) y⟩ : IOSpec Engine.FixedGrid.BlockSolve.Input Parts)
      (fun x => C * Control.total work x) := by
  obtain ⟨C, PC, hPC, width, prog, scale, hs, ht⟩ := compiled
  refine ⟨C, PC, hPC, width, prog, scale, ?_, ht⟩
  intro x
  obtain ⟨y, hy, he⟩ := hs x
  refine ⟨y, hy, ?_⟩
  change y = solve x at he
  rw [he]
  exact scalar_valid (rootInput x)

end BlockFlow.Gen.BregGrid

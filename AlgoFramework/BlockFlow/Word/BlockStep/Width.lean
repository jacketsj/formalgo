import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Facts
import BlockFlow.Word.BlockStep.Width.Solve

/-! Operand width of the local solve. -/

namespace BlockFlow.Word.BlockStep

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-- Canonical operand width of every rational query, on every input. The
exponent `e` and factor `A` are fixed before the evaluator and input. The
`2 ^ fuelH` term pays for the powers that `hM`'s exponent search may test. The
block size enters only through its logarithm (D78): sums run over common
denominators. -/
theorem solve_width :
    ∃ A e : ℕ, ∀ (S : Type) [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) (s : S)
      (x : Packet) (w : ℕ), x.Bounded w →
      RatWidthTrace (A * (w + x.B + 2 ^ x.fuelH + Nat.log2 (x.size + 2) + 1) ^ e)
        (solveQ E s x) :=
  ⟨10000, 1, fun _ _ _ E s x w hx =>
    (Width.solve_tr E s hx ((Width.solve_budget hx).trans (by rw [pow_one]; omega))).trace⟩

end BlockFlow.Word.BlockStep

import BlockFlow.Word.BlockStep.Region.State
import BlockFlow.Word.BlockStep.Region.Vectors.Start
import BlockFlow.Word.BlockStep.Region.Vectors.Gate
import BlockFlow.Word.BlockStep.Region.Vectors.Residual
import BlockFlow.Word.BlockStep.Region.Vectors.Prep
import BlockFlow.Word.BlockStep.Region.Vectors.Finish
import BlockFlow.Word.BlockStep.Region.Vectors.Readout

/-! Task (a): the vector kernels of the compiled block step. -/

namespace BlockFlow.Word.BlockStep.Region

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

/-- The six vector kernels exist. -/
theorem kernels : Nonempty Kernels :=
  ⟨⟨Vectors.startKernel, Vectors.gateKernel, Vectors.residualKernel,
    Vectors.prepKernel, Vectors.finishKernel, Vectors.readoutKernel⟩⟩

end BlockFlow.Word.BlockStep.Region

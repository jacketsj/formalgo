import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Facts
import BlockFlow.Word.BlockStep.Search
import BlockFlow.Word.BlockStep.Rhs
import BlockFlow.Word.BlockStep.Width
import BlockFlow.Word.BlockStep.Correct
import BlockFlow.Word.BlockStep.Region
import BlockFlow.Word.BlockStep.Sizes

/-! # The selected-block step on words (WP3, `C-BCCut`, `C-BCResponse`), interface

The local answer is `Regrid.tightSolveM` run at `ℚ` on a packet of
gathered local data. Three points differ from the reference solver:

* `Arithmetic.gradientM` asks the query `.H`, which `replyRat` does not
  answer. The gradient here evaluates `H` with the comparison-only kernel
  `Execution.Regularizer.hM`.
* The evaluator's cost gradient is a float with a stored exponent. As in paper
  §8, all entries are divided by the common power `2^E` of the largest
  exponent, rounded down to the grid `1/P`, and the residual is formed at that
  scale. Every entry of the residual is then rounded down to the grid `1/P`, so
  that the sums of the test and of the cut share a denominator. The probe then
  uses `tightRunM` with its own `ProbeSpec`.
* The block rate contains the cost gradient at the base point, so it need not
  be rational. The packet carries a positive approximation of it.
* The root exponent of the cuts is clamped to `log2 K` plus the dimension bits,
  so that the root's initial endpoint is polynomial on arbitrary input. The
  clamp is inactive on gathered packets.
* The projection clamps the cut frame to `[-K, K]` before regridding, so
  that all values stay polynomial on arbitrary input. The clamp is inactive
  on valid search states.

Every scale (`2^b`, the grids `G`, `P`, `N`, the exponent cap `M`, the clamp
`K`) is an input word of the packet. -/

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

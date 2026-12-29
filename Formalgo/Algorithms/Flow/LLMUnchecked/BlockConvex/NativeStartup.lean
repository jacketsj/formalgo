import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Circuits
import BlockFlow.Applications.Circuit.AggregateFlow
import BlockFlow.Ipm.Nonlinear.Native.StartupPacket

set_option linter.all false

/-! # Native real-RAM startup for circuit block costs

The original (possibly disconnected) network and combined local
cost circuit are serialized once. The width and joined vertex count
are supplied as ordinary runtime metadata. The code depends only
on the public risk exponent, and computes the original data scale
and the joined numerical schedule by field operations, indexed
memory accesses and comparisons.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Applications Circuit Ipm.Nonlinear Ipm.Nonlinear.Native
open Engine.NativeReal Formalgo Gen

noncomputable def startupProgram (a : ℕ) := Startup.PacketList.algorithm (Startup.checker a)

noncomputable def startupInput {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (C : ∀ B, BlockCost P.block B) :=
  Startup.packet (problem P N C) (aggregate C) x.start (2*(maxDegree C:ℝ)) ε δ

/-- One native machine computes the startup values for every
nonempty-edge graph with circuit costs and a strictly feasible start.
The result list consists of the objective, scale, ceiling binary
logarithm, dyadic power, ten derived schedule fields, trial count,
and regularizer fuel. The graph may have any number of components.
The time includes the actual doubling and squared integer search.
-/
theorem nativeCircuitStartup {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {ε δ : ℝ} (x : Request N ε δ) (C : ∀ B, BlockCost P.block B) (a : ℕ) (hm : 1 ≤ m) :
    let I := problem P N C
    let s := 1+K+∑ B, (C B).circuit.size
    let h := validCircuits x C
    let d := h.problem hm
    let xs := startupInput x C
    let result := Startup.answer I x.start d a
    xs.length ≤ 5*m+30*s+6*J+128 ∧
    Outputs (startupProgram a) RealRAM.withDivision.semantics xs result ∧
    HaltsWithin (startupProgram a) RealRAM.withDivision.semantics xs
      (421*m+30*J+189*s+4*scaleBits d.R+1129+
        54*Parameters.trialStepsFuel a (scaleBits d.R)) := by
  intro I s h d xs result
  have hs : (aggregate C).size = s := aggregate_size C
  rw [← hs]
  constructor
  · exact Startup.packet_bound I (aggregate C) x.start (2*(maxDegree C:ℝ)) ε δ
  · exact Startup.machine_startup I (aggregate C) x.start (2*(maxDegree C:ℝ)) ε δ a
      h.start h.smooth hm h.relative h.additive (aggregate_safe C) (aggregate_totalCost P N C)

end Formalgo.Algorithms.BlockConvexFlow

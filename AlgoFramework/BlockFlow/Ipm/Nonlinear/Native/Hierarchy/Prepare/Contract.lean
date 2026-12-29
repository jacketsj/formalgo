import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.WindowReplay
import BlockFlow.Gen.BinaryReplayWords

/-! # Preparing an integer hierarchy call from retained data -/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare
open Engine Engine.Library MachineKit.Control BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy BlockFlow.Impl.Services
open BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep BlockFlow.Impl.Level

abbrev Graph := NaturalIncidence.Endpoint.Input
abbrev Controls := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ
abbrev Input := Controls × Graph × List ℕ × List ℕ × ℕ

def endpoints (g : Graph) (i : ℕ) : ℕ × ℕ :=
  if i < g.2.1 then ((NaturalIncidence.Endpoint.edge g i).1, g.1+i)
  else
    let j := i-g.2.1
    ((NaturalIncidence.Endpoint.edge g j).2, g.1+j)

/-- Retain the caller's state and copy just the split rows and requested bits. -/
def output (x : Input) : Input × GraphPreambleWords.Input :=
  let g := x.2.1
  let rows := (List.range (2*g.2.1)).map (endpoints g)
  let nums := (List.range (2*g.2.1)).map (Coordinates.read x.2.2.1)
  let bits := BinaryReplay.TapeWords.output (x.2.2.2.1, x.2.2.2.2, x.1.2)
  (x, (x.1.1, ((g.1+g.2.1, 2*g.2.1, rows), nums), bits, 0))

structure Provider where
  region : VerifiedRegion output
  price : ∃ K : ℕ, ∀ x : Input, region.plan.cost x ≤ K*(1+x.2.1.2.1+x.1.2)

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy.Prepare

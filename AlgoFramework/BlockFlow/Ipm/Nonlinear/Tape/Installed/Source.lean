import BlockFlow.Ipm.Nonlinear.Tape.Draw
import BlockFlow.Ipm.Nonlinear.Tape.Remainder
import BlockFlow.Ipm.Nonlinear.Raw.Budget

/-! # Cut source interface for a shared binary controller

The raw controller can use any actual cut sampler with a uniform
bit allowance and the specified conditional quality theorem.
Its analysis-only marker yields the reference partial oracle
using precisely the same observations as that sampler.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open Engine BlockFlow.Gen BinaryReplay Driver PriceRep Raw
open scoped ENNReal

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

/-- The allowance counts every allocated digit on every reply
path. The quality event is a conditional probability theorem. -/
structure CutSource where
  draw : ∀ X : I.Coord → ℝ, InRange I d.R X → Method Ret (Cuts I)
  budget : ℕ
  work : ∀ X hX, (draw X hX).Within (fun _ => 1) budget
  reliable : ∀ X hX, Almost ((draw X hX).interpret fair)
    (fun cs => CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I X) cs
      (cutQuality d.R a) (cutOverlap d.R)) (cutRisk d.R a)

namespace CutSource

variable {d a} (src : CutSource d a)

noncomputable def oracle : BoundedOracle I d.R (cutQuality d.R a) (cutOverlap d.R) (cutRisk d.R a) :=
  BoundedOracle.ofSampler (qualityCert d a) (fun X hX => (src.draw X hX).interpret fair) src.reliable

end CutSource
end BlockFlow.Ipm.Nonlinear.Tape.Installed

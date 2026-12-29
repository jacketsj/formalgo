import BlockFlow.Impl.Hierarchy.DriverService
import BlockFlow.Impl.Finite.StageWords.Controller.GraphContractAt
import BlockFlow.Impl.Hierarchy.GraphRequestExact

/-! # Observable graph reply at the refinement boundary

The caller observes only the status, ordered segments and
next digit position. Erasing the two internal counters
before replay preserves all three observations.
-/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine

open Engine BlockFlow.Gen BlockFlow.MaxFlow.Input BlockFlow.Impl.Hierarchy
open BlockFlow.Ipm.Driver BlockFlow.Impl.Sampling

variable (P : BlockFlow.MaxFlow.Input)

theorem graph_answer (z : Option (Family (P.n+P.redEdges)) × ℕ) :
    graphWords P z = DriverWords.answer z := by
  rcases z with ⟨_|f,j⟩ <;> rfl

theorem graph_project (b : P.Setup) (q : PointData P.n P.redEdges P.redEdges)
    (S a : ℕ) (xs : List ℕ) (i : ℕ) :
    graphWords P (BinaryReplay.run xs ((fun z : FiniteMeter _ => z.value) <$>
      ((graphMethod P b q S a).link drawRandom)) i) =
    DriverWords.graphReplay (P.graphInput b)
      (Method.readVector (P.weightsPlan q S).value) b.ell a xs i := by
  rw [graph_answer,graphMethod,DriverWords.projected]
  rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine

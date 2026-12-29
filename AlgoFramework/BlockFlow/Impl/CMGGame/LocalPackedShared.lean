import BlockFlow.Impl.CMGGame.LocalPublicForm
import BlockFlow.Impl.CMGGame.LocalSetupExact
import BlockFlow.Impl.Fair.ProviderData
import Engine.Library.ArcRowsWords.Correct
import BlockFlow.Impl.Fair.ProgressExact

/-! Bridge the actual materialized compact parent to the fixed local
replay data. The natural numerator grid is recovered from the known
nonnegative rational capacity values. Both retained fair tables are
the source provider's original ordered rows and auxiliary endpoints. -/

namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Fair BlockFlow.Impl.PackedGraph WeightLoop
open BlockFlow.Impl.CMGPrep NaturalDegree LocalSetupWords

variable {n m a k l : Nat} (x : PackedGraph.Data ℚ n m a k l)
    (D B r q T depth L : Nat)

def sharedData : Shared :=
  (ArcRowsWords.sourceInput (packedAuxPlan x).value,
    Solve.segments (Buckets.row (packedRowData x).vertices),Solve.segments (Buckets.row (packedRowData x).edges))

-- Sketch: The auxiliary endpoint table and both edge/vertex row
-- tables were constructed in exactly the packed provider's order.
theorem shared_eq :
    shared (sourceInput (publicControl D B r q T depth L) x.geometry x.rows)=sharedData x := by
  rw [LocalSetupWords.shared_source]
  unfold sharedData packedRowData
  rw [packedAuxPlan_graph]
  congr 1
  unfold ArcRowsWords.sourceInput
  have hg := packedAuxPlan_graph x
  exact congrArg (fun G : Digraph (k+3) (l+(k+(k+k))) => NaturalIncidence.Endpoint.finiteInput G.tail G.head) hg.symm

end BlockFlow.Impl.CMGGame.LocalReplayData

import BlockFlow.Impl.CMGGame.LocalSetupRows
import BlockFlow.Impl.Fair.ProgressColumns

/-! Transfer the exact ordered row tables to the fair solver's
existing physical segment layout. -/
namespace BlockFlow.Impl.CMGGame.LocalSetupWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Gen.IncidentPack BlockFlow.Approx
open BlockFlow.Impl.CMGPrep NaturalDegree BlockFlow.Impl.Fair WeightLoop

variable {n₀ m₀ a k l L : Nat}
variable (c : Control) (d : BlockFlow.Gen.IncidentPack.Materialized ℚ n₀ m₀ a k l)
    (rs : Vector (List (Fin (k+3))) L)
local notation "I" => sourceInput c d rs

theorem shared_source :
    let G := auxGraph d.graph
    let rows := RowData.make G (Incidence.make G) rs
    shared I=(NaturalIncidence.Endpoint.finiteInput G.tail G.head,
      Solve.segments (Buckets.row rows.vertices),Solve.segments (Buckets.row rows.edges)) := by
  rw [shared_rows]
  simp only [ProgressWords.segments]

theorem output_source (u : Fin l → Nat) (hD : 0<D c)
    (hc : ∀ e, d.cap e=numValue (D c) (u e)) :
    let G := auxGraph d.graph
    let rows := RowData.make G (Incidence.make G) rs
    output I=(c,NaturalWeightsWords.source d.graph (D c) u d.labels (fun v => on v a),
      NaturalIncidence.Endpoint.finiteInput G.tail G.head,
      Solve.segments (Buckets.row rows.vertices),Solve.segments (Buckets.row rows.edges)) := by
  rw [output_rows c d rs u hD hc]
  simp only [ProgressWords.segments]

end BlockFlow.Impl.CMGGame.LocalSetupWords

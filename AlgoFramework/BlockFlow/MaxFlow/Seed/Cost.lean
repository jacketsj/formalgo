import BlockFlow.MaxFlow.Seed.Plan
import BlockFlow.MaxFlow.Pack.Cost
import BlockFlow.MaxFlow.Check.FlowCost

/-!
# Machine bounds for threshold initialization

Add the request length to the exact four-scan cost. For a legal
threshold use the verifier envelope by appending zero flow words.
This gives the same public word width as the packed verifier.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library

open Formalgo Formalgo.Lib.IR MachineKit.Control

-- Sketch: The additional scalar threshold occupies one word.
theorem raw_length (x : Raw) : (words x).length = 3 * Pack.count x.1 + 5 := by
  change (words x.1 ++ [x.2]).length = _
  rw [List.length_append, Pack.graph_length]
  simp

-- Sketch: Add input encoding and the standard terminal action.
theorem total_eq (x : Raw) :
    total work x = 14 * x.1.1 + 10 * Pack.count x.1 + 38 := by
  rw [total, work, raw_length]
  omega

-- Sketch: The threshold request is a prefix of a flow claim with
-- the same value. Appending the remaining words cannot shrink its metric.
theorem raw_metric (P : Input) {F : ℕ} (hF : F ≤ P.capSum) :
    inputMetric (Check.graph P, F) ≤ Check.limit P := by
  let y := (F, List.replicate P.m 0)
  have hy : Check.FlowBounded P y :=
    ⟨List.length_replicate, hF.trans P.capSum_le_mul_capMax, by simp [y]⟩
  have he : words (Check.graph P, y) = words (Check.graph P, F) ++ words y.2 := by
    change words (Check.graph P) ++ (words F ++ words y.2) =
      (words (Check.graph P) ++ words F) ++ words y.2
    rw [List.append_assoc]
  refine le_trans ?_ (Check.claim_metric P hy)
  apply WordMetric.metric_le
  · intro w hw
    apply le_inputMetric
    change w ∈ words (Check.graph P, y)
    rw [he]
    exact List.mem_append_left _ hw
  · refine le_trans ?_ (length_le_inputMetric _)
    change (words (Check.graph P, F)).length ≤ (words (Check.graph P, y)).length
    rw [he, List.length_append]
    omega

-- Sketch: Apply the compact vertex bound including both terminals.
theorem packed_total (P : Input) (F : ℕ) :
    total work (Check.graph P.normalized, F) ≤ 38 * P.m + 66 := by
  rw [total_eq]
  simp only [Pack.count_graph]
  change 14 * P.normalized.n + 10 * P.m + 38 ≤ _
  have := P.normalized_size
  omega

end BlockFlow.MaxFlow.Seed

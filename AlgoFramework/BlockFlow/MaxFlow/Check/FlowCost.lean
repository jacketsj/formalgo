import BlockFlow.MaxFlow.Check.Metric
import BlockFlow.MaxFlow.Check.Retain

/-!
# Word length, total time and magnitude of a flow request

Removing the mark suffix from a certificate reduces both its encoded
length and its maximum word. The graph is unchanged. Thus the two
verifiers share the same physical word envelope.
-/

namespace BlockFlow.MaxFlow.Check

open Engine Formalgo Formalgo.Lib.IR MachineKit.Control

-- Sketch: The last list was the last field of the nested product.
theorem suffix_marks (x : Claim) (ms : List Nat) :
    words (x.1, x.2.1, x.2.2, ms) = words x ++ words ms := by
  change words x.1 ++ (words x.2.1 ++ (words x.2.2 ++ words ms)) =
    (words x.1 ++ (words x.2.1 ++ words x.2.2)) ++ words ms
  simp [List.append_assoc]

-- Sketch: The empty mark table itself takes one length word.
theorem claim_length (x : Claim) :
    (words x).length = 3 * x.1.2.2.2.length + x.2.2.length + 6 := by
  have h := words_length (x.1, x.2.1, x.2.2, [])
  rw [suffix_marks x [], List.length_append] at h
  change (words x).length + 1 = 3 * x.1.2.2.2.length + x.2.2.length + 0 + 7 at h
  omega

-- Sketch: Add the public execution price and the actual request length.
theorem claim_total (x : Claim) :
    total verifyWork x =
      9 * x.1.1 + 17 * x.1.2.2.2.length + x.2.2.length + 37 := by
  rw [total, verifyWork, claim_length]
  omega

variable (P : Input)

/-- The candidate fits the public bounds even if infeasible. -/
def FlowBounded (y : Nat × List Nat) : Prop :=
  y.2.length = P.m ∧ y.1 ≤ P.m * P.capMax ∧ ∀ f ∈ y.2, f ≤ P.capMax

-- Sketch: Pad the request with a zero mark suffix. No acceptance
-- hypothesis is needed for the metric bound of the longer code.
theorem claim_metric {y : Nat × List Nat} (h : FlowBounded P y) :
    inputMetric (graph P, y) ≤ limit P := by
  let ms := List.replicate P.n 0
  have hb : Bounded P (y.1, y.2, ms) :=
    ⟨⟨h.1, List.length_replicate⟩, h.2.1, h.2.2, by simp [ms]⟩
  refine le_trans ?_ (metric_le P hb)
  apply WordMetric.metric_le
  · intro w hw
    apply le_inputMetric
    change w ∈ words (graph P, y.1, y.2, ms)
    rw [suffix_marks (graph P, y) ms]
    exact List.mem_append_left _ hw
  · refine le_trans ?_ (length_le_inputMetric _)
    change (words (graph P, y)).length ≤ (words (graph P, y.1, y.2, ms)).length
    rw [suffix_marks (graph P, y) ms, List.length_append]
    exact Nat.le_add_right _ _

-- Sketch: Right-sized requests have exactly m flow words.
theorem claim_normalized {y : Nat × List Nat} (h : y.2.length = P.m) :
    total verifyWork (graph P.normalized, y) ≤ 36 * P.m + 55 := by
  rw [claim_total]
  simp only [graph, List.length_ofFn, h]
  change 9 * P.normalized.n + 17 * P.m + P.m + 37 ≤ _
  have := P.normalized_size
  omega

end BlockFlow.MaxFlow.Check

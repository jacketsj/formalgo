import BlockFlow.MaxFlow.Front.Envelope
import BlockFlow.MaxFlow.Locate.Stored
import BlockFlow.MaxFlow.Locate.Cache

/-!
# Reading the driver schedule from a serialized graph

The two scan fields agree with the mathematical sum and maximum.
The binary logarithms give exactly the initial search fuel and the
scale bit count used at every threshold, including the zero-edge case.
-/

namespace BlockFlow.MaxFlow.Front

open Engine Engine.Library Check

open BlockFlow.Gen

variable (P : Input)

-- Sketch: The ith edge read retrieves its original capacity word.
theorem capacities_eq : capacities (graph P) = List.ofFn P.cap := by
  rw [capacities, Pack.count_graph]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact congrArg (fun e : Edge => e.2.2) (Pack.edge_graph P ⟨i, by simpa using hj⟩)

-- Sketch: Moving the initial maximum past the fold uses
-- associativity at each new word.
theorem peak_fold (xs : List Nat) (b : Nat) :
    xs.foldl max b = max b (Input.peak xs) := by
  induction xs generalizing b with
  | nil => simp [Input.peak]
  | cons x xs ih => simp [Input.peak, ih, max_assoc]

-- Sketch: The public capacity list has the indexed sum, and its
-- peak is the same peak read by the represented bit-length plan.
theorem totals_eq : totals (graph P) = (P.capSum, P.capMax) := by
  have h := P.peak_eq P.capacities P.capacities_eq
  rw [P.capacities_eq] at h
  rw [totals, scan_eq]
  change (0 + (capacities (graph P)).sum, (capacities (graph P)).foldl max 0) = _
  rw [capacities_eq, List.sum_ofFn, peak_fold, h, Nat.zero_add, Nat.zero_max]
  rfl

-- Sketch: In the threshold setup the same maximum is taken over a
-- vector instead of the serialized list.
theorem scale_eq : scale (graph P) P.capMax = (P.scalePlan P.capacities).value := by
  simp only [scale, Pack.count_graph, Input.scalePlan, Charged.pay_value,
    P.peak_eq _ P.capacities_eq, pow_succ, pow_zero, Nat.one_mul]
  rfl

/-- Expected eight fields for the compact driver. -/
noncomputable def expected :=
  let b := scaleBits P.decisionScale
  (P.capSum, P.capMax, P.searchBudget + 1, b, (Input.loopLimits b).halves,
    (Input.loopLimits b).doubles, (Input.loopLimits b).rounds, 100 * b)

-- Sketch: Use the two integer-logarithm identities at the actual
-- observed counts. The coefficients are the structural loop limits.
theorem header_eq : header (graph P) = expected P := by
  have he := P.bitsPlan_eq P.capacities P.capacities_eq
  simp only [Input.bitsPlan, Charged.thenDo_value, Charged.pay_value] at he
  simp only [header, totals_eq, scale_eq, fields, he]
  unfold expected
  rw [← show (Input.queryLimit P.capSum) = P.searchBudget + 1 from Input.queryLimit_eq _]
  rfl

end BlockFlow.MaxFlow.Front

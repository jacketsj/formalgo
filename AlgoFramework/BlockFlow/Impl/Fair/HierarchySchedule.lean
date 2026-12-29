import Engine.Library.CeilLogPlan
import BlockFlow.Impl.Fair.HierarchyCounts
import BlockFlow.Impl.Fair.PairWith

/-!
# Public fair-solver schedule for the auxiliary hierarchy

The common hierarchy envelope supplies positive capacities
above γ, total-capacity and quality bounds, and a sparse cut
row count. Materialize the outer iteration count and its two
multiplicative-weights depths once from the public B,r.
Both exact logarithms use the verified ceiling-log plan.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.CutCoords
open BlockFlow.Approx BlockFlow.Approx.Fair BlockFlow.Approx.Level Finset

/-- Fixed arithmetic for all numerical envelopes before the outer
iteration-count logarithm. The fields come from the shared log,
round and depth products rather than repeated capacity scans. -/
structure CountEnvelopes where
  logs : ℕ
  invEps : ℕ
  invGamma : ℕ
  quality : ℕ
  iterationRatio : ℕ

/-- Evaluate the common integer expressions using fixed powers
and a constant number of exact integer operations. -/
def countEnvelopesPlan (B r L : ℕ) : Charged CountEnvelopes :=
  let T := 829440 * (r + 8) * L ^ 2
  let D := 36 * T * L
  let K := 4 * T + 1
  let invPhi := 208 * (D + 1) * T
  let invEps := 18 * T ^ 2
  let invGamma := 2 * invEps * invPhi
  let auxβ := 2 * T + 2 * D * K + 2
  let α := max 1 (D * (6 * T * invPhi))
  let β := max 1 (2 * D * K)
  let Q := 16 * (1 + 3 * L) ^ 2 * α * β
  let q := 1 + (3 + 2 * auxβ) * (Q + 1) * invGamma
  let ratio := 48 * (B + 1) ^ 3 * invEps * invGamma
  Charged.pay 80 ⟨L, invEps, invGamma, q, ratio⟩

/-- With the public logarithm the fixed integer expressions
equal all previously proved auxiliary envelopes. -/
-- Sketch: Expand their definitions and shared products.
theorem countEnvelopesPlan_value (B r : ℕ) :
    (countEnvelopesPlan B r (logCount B)).value =
      ⟨logCount B, invEpsBound B r, invGammaBound B r, auxQualityBound B r,
        auxIterationRatio B r⟩ := rfl

/-- Finish the count construction from the retained integer envelopes. -/
def finishCountsPlan (e : CountEnvelopes) : Charged FairCounts :=
  (ceilLogPlan e.iterationRatio).thenDo fun j =>
    let N := 4 * j + 1
    let invη := 24 * N * e.quality * e.invEps
    let residual := 8 * e.logs * (36 * invη) ^ 2
    let correction := 8 * e.logs * (72 * e.quality) ^ 2
    Charged.pay 24 ⟨N, residual, correction⟩

/-- The count finisher evaluates its one ceiling-logarithm exactly. -/
-- Sketch: Substitute the verified integer logarithm value.
theorem finishCountsPlan_value (e : CountEnvelopes) :
    (finishCountsPlan e).value =
      let N := 4 * Nat.clog 2 e.iterationRatio + 1
      let invη := 24 * N * e.quality * e.invEps
      ⟨N, 8 * e.logs * (36 * invη) ^ 2, 8 * e.logs * (72 * e.quality) ^ 2⟩ := by
  simp only [finishCountsPlan, Charged.thenDo_value, Charged.pay_value, ceilLogPlan_value]

/-- Build the actual shared fair counts, paying both verified
logarithms and every fixed-size arithmetic block. -/
def hierarchyCountsPlan (B r : ℕ) : Charged FairCounts :=
  let bits := ceilLogPlan (B + 1)
  let env := countEnvelopesPlan B r (bits.value + 1)
  let out := finishCountsPlan env.value
  ⟨out.value, 2 + bits.cost + env.cost + out.cost⟩

set_option maxHeartbeats 1000000 in
-- The equality expands the shared hierarchy envelope expressions.
/-- The actual integer counts are the original mathematical
envelopes, including the extra outer budget unit. -/
-- Sketch: Substitute the two verified logarithms, the fixed
-- integer envelopes and the explicit count formulas.
theorem hierarchyCountsPlan_value (B r : ℕ) :
    (hierarchyCountsPlan B r).value =
      publicCounts B r := by
  have hl : (ceilLogPlan (B + 1)).value + 1 = logCount B := by rw [ceilLogPlan_value]; rfl
  let env : CountEnvelopes :=
    ⟨logCount B, invEpsBound B r, invGammaBound B r, auxQualityBound B r,
      auxIterationRatio B r⟩
  calc
    _ = (finishCountsPlan
      (countEnvelopesPlan B r ((ceilLogPlan (B + 1)).value + 1)).value).value := by
      unfold hierarchyCountsPlan
      rfl
    _ = (finishCountsPlan (countEnvelopesPlan B r (logCount B)).value).value :=
      congrArg (fun l => (finishCountsPlan (countEnvelopesPlan B r l).value).value) hl
    _ = (finishCountsPlan env).value :=
      congrArg (fun e => (finishCountsPlan e).value) (countEnvelopesPlan_value B r)
    _ = _ := by
      rw [finishCountsPlan_value]
      dsimp only [env]
      simp only [publicCounts, fairCallsBound, auxIterationBound, residualMWUBound, invFairAccuracyBound,
        correctionMWUBound]

/-- The shared count preparation uses logarithmic integer work
in B and in the proved outer-iteration ratio. -/
-- Sketch: Combine the two ceiling-log meters and the fixed
-- arithmetic charges.
theorem hierarchyCountsPlan_cost (B r : ℕ) :
    (hierarchyCountsPlan B r).cost ≤
      116 + 2 * Nat.clog 2 (B + 1) + 2 * Nat.clog 2 (auxIterationRatio B r) := by
  have h1 := ceilLogPlan_cost (B + 1)
  have h2 := ceilLogPlan_cost (auxIterationRatio B r)
  have hl : (ceilLogPlan (B + 1)).value + 1 = logCount B := by rw [ceilLogPlan_value]; rfl
  have he := countEnvelopesPlan_value B r
  change 2 + (ceilLogPlan (B + 1)).cost +
    (countEnvelopesPlan B r ((ceilLogPlan (B + 1)).value + 1)).cost +
    (finishCountsPlan (countEnvelopesPlan B r ((ceilLogPlan (B + 1)).value + 1)).value).cost ≤ _
  rw [hl, he]
  change 2 + (ceilLogPlan (B + 1)).cost + 80 +
    ((ceilLogPlan (auxIterationRatio B r)).cost + 24) ≤ _
  omega

/-- Setup cost is logarithmic in the public size and risk
exponent, using the ratio envelope's previous logarithm bound. -/
-- Sketch: The outer iteration count is four times its ceiling
-- logarithm; substitute the established bound on that count.
theorem hierarchyCountsPlan_work (B r : ℕ) :
    (hierarchyCountsPlan B r).cost ≤
      436 + 34 * logCount B + 12 * Nat.clog 2 (r + 8) := by
  have h := auxIterationBound_polylog B r
  unfold auxIterationBound at h
  have h' := hierarchyCountsPlan_cost B r
  unfold logCount at h ⊢
  omega

end BlockFlow.Impl.Fair

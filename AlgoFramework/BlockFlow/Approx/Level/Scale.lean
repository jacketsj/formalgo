import BlockFlow.Approx.Level.Choices

/-!
# I1: cut lists for positive capacities after uniform scaling

Apply the hierarchy to scaled capacities in [1,B+1] and transfer
its guarantees to the original weighted graph. A uniform scale
does not change the cut list or the quality factor.
-/

namespace BlockFlow.Approx.Level

open Engine BlockFlow.Gen.CutCoords Finset
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Numerical hypotheses needed by the cut provider. -/
structure Envelope (c : Fin m → ℝ) (n B : ℕ) (r : ℝ) : Prop where
  scale_pos : 0 < r
  base : 1 ≤ B
  vertices : n ≤ B
  edges : m ≤ B
  lower : ∀ e, 1 ≤ r * c e
  upper : ∀ e, r * c e ≤ (B : ℝ) + 1

variable {r q : ℝ} {B L : ℕ}

-- Sketch: Scale the tested demand by r. Both the boundary and the
-- cut demand scale linearly, so the same quality suffices.
theorem unscale (hr : 0 < r) {cuts : List (Finset (Fin n))}
    (h : SparseGuarantee G (r • c) cuts q L) : SparseGuarantee G c cuts q L := by
  refine ⟨?_, h.cover, h.overlap, h.nonempty⟩
  intro b hb htest S
  have hz : ZeroSum (fun v => r * b v) := by
    unfold ZeroSum at hb ⊢
    rw [← mul_sum, hb, mul_zero]
  have he (C : Finset (Fin n)) :
      |cutDemand (fun v => r * b v) C| = r * |cutDemand b C| := by
    rw [cutDemand, ← mul_sum, abs_mul, abs_of_pos hr, cutDemand]
  have ht : ∀ C ∈ cuts, |cutDemand (fun v => r * b v) C| ≤ G.boundary (r • c) C := by
    intro C hC
    rw [he, Fair.boundary_scale]
    exact mul_le_mul_of_nonneg_left (htest C hC) hr.le
  have hs := h.quality _ hz ht S
  rw [he, Fair.boundary_scale, mul_left_comm q r] at hs
  exact le_of_mul_le_mul_left hs hr

variable (G) (h : Envelope c n B r) (a : ℕ)

/-- The initial labels are singletons. Every later call overwrites
the top partition with the actual prefix top. -/
noncomputable def scaledParams : Params G (r • c) where
  top v := v.val
  W := (B : ℝ) + 1
  W_nonneg := by positivity
  lower := h.lower
  upper := h.upper
  δ := 1 / ((B : ℝ) + 1) ^ gameExponent a
  δ_pos := by positivity

/-- Sampler for positive capacities meeting the envelope. -/
noncomputable def oracleLaw := sampleCuts (scaledParams G h a)

-- Sketch: The parameter bundle meets all tuned size and accuracy
-- hypotheses. Transfer the good event without changing probabilities.
theorem oracleLaw_almost :
    Almost (oracleLaw G h a)
      (fun cuts => SparseGuarantee G c cuts (qualityBound B (gameExponent a)) (levelCountBound B))
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a)) := by
  have ht : Tuned (scaledParams G h a) B a :=
    ⟨h.base, h.vertices, h.edges, le_rfl, rfl⟩
  exact (sampleCuts_almost _ ht).monoOn (fun _ _ hc => unscale h.scale_pos hc)

end BlockFlow.Approx.Level

import BlockFlow.Ipm.Driver.LinearActions
import BlockFlow.Ipm.Driver.PointSize

/-!
# L6: an oracle for the weight range of reachable calls

Paper §§4–6. The full CutOracle interface works at every positive
point. The chosen schedule provides a stronger input invariant at
the actual calls, so the uniform cut quality and overlap need only
hold for points inside that range.
-/

namespace BlockFlow.Ipm.Driver

open Engine BlockFlow.Gen BlockFlow.Ipm.PriceRep
open scoped ENNReal

variable {I : BlockInstance} {R q : ℝ} {L : ℕ} {δ : ℝ≥0∞}

/-- The coordinate range proved by trimmed_point_bounds. -/
def InRange (I : BlockInstance) (R : ℝ) (X : I.Coord → ℝ) : Prop :=
  ∀ i, 1 / dyadicScale R ^ 25 ≤ X i ∧ X i ≤ dyadicScale R ^ 10

-- Sketch: The lower endpoint is strictly positive for every scale.
theorem InRange.pos {X : I.Coord → ℝ} (h : InRange I R X) : I.Pos X := by
  intro i
  have hb : 0 < dyadicScale R := by unfold dyadicScale; positivity
  exact lt_of_lt_of_le (by positivity) (h i).1

/-- A conditional sampler on bounded points, with a common quality
and overlap across the entire schedule. -/
structure BoundedOracle (I : BlockInstance) (R q : ℝ) (L : ℕ) (δ : ℝ≥0∞) where
  quality_nonneg : 0 ≤ q
  draw : ∀ X, InRange I R X → PMF (Option (SparseCutReply I X q L))
  almost : ∀ X hX, Almost (draw X hX) (fun out => out ≠ none) δ

/-- Every provider for the unrestricted interface is usable here. -/
noncomputable def CutOracle.bounded (o : CutOracle I q L δ) (R : ℝ) :
    BoundedOracle I R q L δ where
  quality_nonneg := o.quality_nonneg
  draw X hX := o.draw X hX.pos
  almost X hX := o.almost X hX.pos

namespace BoundedOracle

/-- Analysis-only marking of bad draws. Successful outcomes retain
the original cut list. No test of universal cut quality is charged
or assumed to be available to the sampler. -/
noncomputable def mark (I : BlockInstance) (X : I.Coord → ℝ) (q : ℝ) (L : ℕ)
    (cuts : List (Finset (Fin (I.n + I.m)))) : Option (SparseCutReply I X q L) := by
  classical
  exact if h : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I X) cuts q L then
    some ⟨cuts, h⟩ else none

/-- Transfer a raw sampler to the driver's partial law by marking
the bad event. Callers can use the unmarked sampler on a machine. -/
noncomputable def ofSampler (hq : 0 ≤ q)
    (sample : ∀ X, InRange I R X → PMF (List (Finset (Fin (I.n + I.m)))))
    (h : ∀ X hX, Almost (sample X hX)
      (fun cuts => CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I X) cuts q L) δ) :
    BoundedOracle I R q L δ where
  quality_nonneg := hq
  draw X hX := (sample X hX).map (mark I X q L)
  almost X hX := by
    apply Almost.map
    exact (h X hX).monoOn (fun cuts _ hc => by simp [mark, hc])

end BoundedOracle
end BlockFlow.Ipm.Driver

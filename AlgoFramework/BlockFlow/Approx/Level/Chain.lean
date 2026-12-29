import BlockFlow.Approx.Level.Output

/-!
# L10: hierarchy under deterministic fair-pair choices

D26. A valid prefix supplies fair pairs for the next game and
repair. These choices need no extra probability budget. Extend
the model to invalid prefixes by an arbitrary law, since reaching
one is already part of the charged failure event.
-/

namespace BlockFlow.Approx.Level

open Engine BlockFlow.Gen.CutCoords
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

/-- A mathematical fair-pair service at every valid prefix. -/
abbrev Chain := ∀ s : Prefix n, Prefix.Valid G c p.α p.β s → FairChoices (p.atPrefix s)

variable (o : Chain p)

/-- Model extension off the successful prefix event. A machine
realization may continue arbitrarily on those same paths. -/
noncomputable def chainService (s : Prefix n) : Service n := by
  classical
  exact if h : Prefix.Valid G c p.α p.β s then fairService _ (o s h)
    else ⟨fun _ => PMF.pure ∅, fun _ _ => PMF.pure ∅⟩

-- Sketch: The valid branch is precisely the admissible game
-- and deterministic repair law from the one-level construction.
theorem chain_available : Available p (chainService p o) (ENNReal.ofReal p.δ) 0 := by
  intro s hs _
  simp only [chainService, dif_pos hs]
  exact fairService_reliable _ _

/-- Reference enumeration of the hierarchy sampled with this service. -/
noncomputable def chainLaw : PMF (List (Finset (Fin n))) :=
  cutLaw p (chainService p o) (fun P => canonicalCutLayers P p.levels)

-- Sketch: Only one of the four reserved error units is needed
-- for the game. The other service calls are deterministic.
theorem chainLaw_almost {B a : ℕ} (ht : Tuned p B a) :
    Almost (chainLaw p o)
      (fun cuts => SparseGuarantee G c cuts (qualityBound B (gameExponent a)) (levelCountBound B))
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a)) := by
  apply cutLaw_almost _ ht (chain_available p o)
  rw [add_zero]
  exact le_mul_of_one_le_left bot_le (by norm_num)

end BlockFlow.Approx.Level

import BlockFlow.Approx.Level.Queries
import BlockFlow.Approx.Level.Chain

/-!
# L10: closing the hierarchy's fair-pair dependencies

D26. On every valid prefix, answer both types of requests from the
already constructed layers. A game reply carries the cut and flow.
Repair needs only the cut, with the computed flow as its witness.
-/

namespace BlockFlow.Approx.Level

open Engine BlockFlow.Gen.CutCoords Finset
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
    (p : Params G c) (s : Prefix n)

/-- Choices for a single level using any enumeration of the prefix. -/
noncomputable def prefixChoices (hs : Prefix.Valid G c p.α p.β s)
    (layers : CutLayers s.labels s.length) : FairChoices (p.atPrefix s) where
  rounds := by
    intro A hd R Ar hr
    let r := p.atPrefix s
    let Ap := (r.game A).active R
    let x := roundQuery p s A Ap Ar
    let o := x.answer G c s p.α p.β r.ε layers
    have hx := roundQuery_valid p s hs.pos_L A Ap Ar hd
    have hfair := hx.fair p.pos hs layers r.ε_pos (r.ε_le.trans (by norm_num))
    have hsub : Ap ⊆ A := ((r.game A).active_subset (R := R)).trans sdiff_subset
    exact ⟨o.1, o.2, p.pos, hsub, hr, r.ε_pos, r.ε_le, r.φ_pos, hfair⟩
  cut A R := ((repairQuery p s A R).answer G c s p.α p.β (p.atPrefix s).ε layers).1
  valid := by
    intro A hd R hr _
    let r := p.atPrefix s
    let x := repairQuery p s A R
    let o := x.answer G c s p.α p.β r.ε layers
    have hx := repairQuery_valid p s hs.pos_L A R hd hr
    have he : r.ε ≤ 1 := r.ε_le.trans (by norm_num)
    exact ⟨o.2, p.pos, hr.subset, r.ε_pos, he, r.φ_pos, hx.fair p.pos hs layers r.ε_pos he⟩

/-- Reference enumeration at each prefix, without any supplied oracle. -/
noncomputable def hierarchyChoices : Chain p :=
  fun s hs => prefixChoices p s hs (canonicalCutLayers s.labels s.length)

/-- The full hierarchy model from the singleton level to a cut list. -/
noncomputable def sampleCuts : PMF (List (Finset (Fin n))) :=
  chainLaw p (hierarchyChoices p)

-- Sketch: The prefix construction supplies all service contracts
-- without additional failure. Apply the adaptive hierarchy theorem.
theorem sampleCuts_almost {B a : ℕ} (ht : Tuned p B a) :
    Almost (sampleCuts p)
      (fun cuts => SparseGuarantee G c cuts (qualityBound B (gameExponent a)) (levelCountBound B))
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a)) :=
  chainLaw_almost p (hierarchyChoices p) ht

end BlockFlow.Approx.Level

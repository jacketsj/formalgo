import BlockFlow.Impl.Hierarchy.RunCorrect
import BlockFlow.Impl.Services.Builder

/-!
# Complete hierarchy builder guarantee

At the end of the materialized public schedule, the successful
prefix has exactly the hierarchy conditions proved from the level
certificates. Unit-or-larger weights imply a crossing-free top,
even when the input graph is disconnected. Its actual grouped row
layout is therefore a sparse congestion approximator. The explicit
per-game risk exponent pays for every possible level and node.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Gen.CutCoords BlockFlow.Approx.Level
open BlockFlow.Impl.Sampling BlockFlow.Impl.Services
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

-- Sketch: Rewriting only the dependent count casts the row vector
-- without changing any of its entries.
theorem family_cast (f : Family n) {k : ℕ} (h : f.count = k) :
    f = ⟨k, f.rows.cast h⟩ := by
  cases f
  cases h
  rfl

-- Sketch: The final prefix has no crossing edges at its top.
-- Its represented refinement family thus meets the quality theorem.
-- Bound the quality and overlap by their public polynomial envelopes,
-- and retain the actual row array via the count cast.
theorem final_family (B a : ℕ) (h : Tuned p B a)
    (s : PrefixData n) (hv : Prefix.Valid G c p.α p.β s.model)
    (hl : s.length = p.levels) :
    Constructed G c B a (some (refinementDataPlan s).value.family) := by
  let d := (refinementDataPlan s).value
  have hL : s.length ≤ levelCountBound B := hl ▸ p.levelBudget_le B h.vertices h.edges h.capacity
  have hv' : BlockFlow.Approx.Hyp G c s.model.labels p.levels p.α p.β := by
    rw [← hl]
    exact hv
  have htop := p.no_cross hv'
  change ∀ e, ¬ BlockFlow.Approx.CrossP G (s.model.labels (p.levels - 1)) e at htop
  rw [← hl] at htop
  have hs := d.cutLayers.sparseGuarantee_bound p.pos hv htop hL
    (p.alpha_le_bound B (gameExponent a) h.vertices h.edges h.capacity h.accuracy)
    (p.beta_le_bound B (gameExponent a) h.vertices h.edges h.capacity h.accuracy)
  exact ⟨d.cutLayers.cuts, d.family.rows.cast d.family_count,
    congrArg some (family_cast d.family d.family_count), d.family_rep, hs⟩

-- Sketch: Compose the prefix error bound with deterministic final
-- family assembly. The tuned risk budget dominates the accumulated
-- per-game risk across every recursive parent and every level.
theorem builderM_almost (B a : ℕ) (h : Tuned p B a)
    (hW : p.W = (B : ℝ) + 1) :
    Almost ((builderM G c B a).interpret Level.provide) (Constructed G c B a)
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a)) := by
  unfold builderM
  rw [Method.interpret_bind]
  have hp := prefixM_almost p B (gameExponent a) h.vertices h.edges hW h.accuracy
  apply Level.risk_mono (hp.bind (ε := 0) ?_) ?_
  · intro s _ hs
    exact Almost.pure_of (final_family p B a h s hs.1 hs.2) _
  · rw [add_zero]
    apply h.risk
    have hd : ENNReal.ofReal p.δ ≤ 4 * ENNReal.ofReal p.δ := by
      simpa only [one_mul] using
        (mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 4 by norm_num) (ENNReal.ofReal p.δ))
    exact hd

-- Sketch: Construct the semantic parameters from the public
-- integer capacity envelope and risk exponent. They satisfy the
-- tuning hypotheses, and the executable builder uses exactly these
-- numerical counts and constants.
theorem builderM_reliable : Reliable (builderM (V := ℝ)) := by
  intro n m G c B a hB hn hm hc hupper
  let p : Params G c :=
    ⟨Fin.val, (B : ℝ) + 1, by positivity, hc, hupper,
      1 / ((B : ℝ) + 1) ^ gameExponent a, by positivity⟩
  exact builderM_almost p B a ⟨hB, hn, hm, le_rfl, rfl⟩ rfl

end BlockFlow.Impl.Hierarchy

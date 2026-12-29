import BlockFlow.Impl.Hierarchy.Run

/-!
# Exact-linked hierarchy prefix correctness

Conditional correctness of the represented level applies at each
valid hierarchy prefix to the actual family built from its labels.
A successful level appends a valid partition. The induction charges
one level risk per remaining slot, with no assumption on what an
unsuccessful prefix might return.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

/-- Uniform risk allowance for one represented clustering level. -/
noncomputable def levelRisk : ℝ≥0∞ := ↑(p.depth * n) * ENNReal.ofReal p.δ

-- Sketch: The public mass ratio is the natural integer depth ratio;
-- its verified logarithm is exactly the required halving count.
theorem hierarchyStepsPlan_exact (B : ℕ) (hW : p.W = (B : ℝ) + 1) :
    (hierarchyStepsPlan n m B).value + 1 = p.levels := by
  unfold hierarchyStepsPlan Params.levels levelBudget halvingsFor
  rw [Level.depthRatio_exact p B hW, Nat.ceil_natCast, ceilLogPlan_value]
  omega

-- Sketch: The actual reconstructed layout supplies singleton
-- coverage and sparse overlap from the retained prefix. Apply the
-- opaque level theorem and transport its success through array push.
theorem advanceM_almost (inc : Incidence G) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W = (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) (s : PrefixData n)
    (hs : Prefix.Valid G c p.α p.β s.model) (hL : s.length ≤ levelCountBound B) :
    Almost ((advanceM inc c B r s).interpret Level.provide)
      (fun t => Prefix.Valid G c p.α p.β t.model ∧ t.length = s.length + 1)
      (levelRisk p) := by
  let d := (refinementDataPlan s).value
  have h := Level.publicLevelM_almost p B r d.cutLayers (d.input inc c)
    hn hm hW hδ hs hL (d.input_top inc c) (d.input_capacity inc c)
  unfold advanceM
  rw [Method.interpret_bind]
  apply Level.risk_mono (h.bind (ε := 0) ?_) (by rw [add_zero]; rfl)
  intro Q _ hQ
  have hp : Prefix.Valid G c p.α p.β (s.push Q).model := by
    rw [PrefixData.push_model]
    exact hs.push hQ
  exact Almost.pure_of ⟨hp, s.push_length Q⟩ _

-- Sketch: Induct on the number of remaining slots. A successful
-- level preserves prefix validity and consumes one slot; only on
-- those prefixes invoke the continuation's conditional guarantee.
theorem runM_almost (inc : Incidence G) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W = (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) (k : ℕ) (s : PrefixData n)
    (hs : Prefix.Valid G c p.α p.β s.model) (hk : s.length + k ≤ p.levels) :
    Almost ((runM inc c B r k s).interpret Level.provide)
      (fun t => Prefix.Valid G c p.α p.β t.model ∧ t.length = s.length + k)
      ((k : ℝ≥0∞) * levelRisk p) := by
  induction k generalizing s with
  | zero => exact Almost.pure_of ⟨hs, by omega⟩ _
  | succ k ih =>
    have hL : s.length ≤ levelCountBound B :=
      (show s.length ≤ p.levels by omega).trans (p.levelBudget_le B hn hm hW.le)
    have h := advanceM_almost p inc B r hn hm hW hδ s hs hL
    unfold runM
    rw [Method.interpret_bind]
    apply Level.risk_mono (h.bind (ε := (k : ℝ≥0∞) * levelRisk p) ?_) ?_
    · intro t _ ht
      have ht' : t.length + k ≤ p.levels := by omega
      exact (ih t ht.1 ht').monoOn (fun u _ hu => ⟨hu.1, by omega⟩)
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]

-- Sketch: Begin with the valid singleton vector. The public
-- hierarchy-step count is exactly one less than the prescribed
-- total of levels, including the edgeless case.
theorem prefixM_almost (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W = (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    Almost ((prefixM G c B r).interpret Level.provide)
      (fun t => Prefix.Valid G c p.α p.β t.model ∧ t.length = p.levels)
      (↑(p.levels - 1) * levelRisk p) := by
  let s := PrefixData.start n
  have hs : Prefix.Valid G c p.α p.β s.model := by
    rw [show s.model = Prefix.start n from PrefixData.start_model]
    exact Prefix.valid_start (le_max_left ..) (le_max_left ..)
  have hsteps := hierarchyStepsPlan_exact p B hW
  have hlen : s.length = 1 := rfl
  have hk : s.length + (hierarchyStepsPlan n m B).value ≤ p.levels := by omega
  have h := runM_almost p (Incidence.make G) B r hn hm hW hδ _ s hs hk
  unfold prefixM
  have he : (hierarchyStepsPlan n m B).value = p.levels - 1 := by omega
  refine Level.risk_mono (h.monoOn ?_) ?_
  · intro t _ ht
    exact ⟨ht.1, by omega⟩
  · rw [he]

end BlockFlow.Impl.Hierarchy

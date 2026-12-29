import BlockFlow.Impl.Hierarchy.BuilderCorrect
import BlockFlow.Impl.Level.RoundedPublicLevel

/-!
# Rounded hierarchy driver with the original prefix schedule

Reuse the exact represented prefix family, original incidence index
and public hierarchy-step count. Each level uses its public grid
for the rounded local games. Their unchanged success law yields
the same final sparse congestion-approximator quality and risk.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level
open BlockFlow.Spec BlockFlow.Approx BlockFlow.Impl.Sampling BlockFlow.Impl.Services
open scoped ENNReal

section Run

variable {V : Type} [Inhabited V] {n m : ℕ} {G : Digraph n m}

/-- One actual level, with its complete prefix row and membership
layout prepared before making the new numerical method. -/
def roundedAdvanceM (round : ℕ → V → Method (OpRet V) V) (inc : Incidence G) (c : Fin m → V) (B r : ℕ) (s : PrefixData n) :
    Method (Level.Ret V) (PrefixData n) := do
  let data := (refinementDataPlan s).value
  let Q ← Level.roundedPublicLevelM round (data.input inc c) B r
  pure (s.push Q)

/-- Bounded sequence of represented levels with a shared incidence
index and original capacity accessor. -/
def roundedHierarchyRunM (round : ℕ → V → Method (OpRet V) V) (inc : Incidence G) (c : Fin m → V) (B r : ℕ) :
    ℕ → PrefixData n → Method (Level.Ret V) (PrefixData n)
  | 0, s => pure s
  | k + 1, s => do
    let next ← roundedAdvanceM round inc c B r s
    roundedHierarchyRunM round inc c B r k next

/-- Actual final prefix, starting from singleton cells. -/
def roundedPrefixM (round : ℕ → V → Method (OpRet V) V) (G : Digraph n m) (c : Fin m → V) (B r : ℕ) :
    Method (Level.Ret V) (PrefixData n) :=
  let inc := Incidence.make G
  let k := (hierarchyStepsPlan n m B).value
  roundedHierarchyRunM round inc c B r k (PrefixData.start n)

/-- The graph-builder entry point. The requested risk exponent a
selects the internal per-game exponent from the proved risk budget. -/
def roundedBuilderM (round : ℕ → V → Method (OpRet V) V) (G : Digraph n m) (c : Fin m → V) (B a : ℕ) :
    Method (Level.Ret V) (Option (Family n)) := do
  let s ← roundedPrefixM round G c B (gameExponent a)
  let data := (refinementDataPlan s).value
  pure (some data.family)


end Run

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} (p : Params G c)

-- Sketch: The actual reconstructed layout supplies singleton
-- coverage and sparse overlap from the retained prefix. Apply the
-- opaque level theorem and transport its success through array push.
theorem roundedAdvanceM_almost (round : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (hround : ∀ D z, evalExact (round D z) = gridFloorReal D z) (inc : Incidence G) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W = (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) (s : PrefixData n)
    (hs : Prefix.Valid G c p.α p.β s.model) (hL : s.length ≤ levelCountBound B) :
    Almost ((roundedAdvanceM round inc c B r s).interpret Level.provide)
      (fun t => Prefix.Valid G c p.α p.β t.model ∧ t.length = s.length + 1)
      (levelRisk p) := by
  let d := (refinementDataPlan s).value
  have h := Level.roundedPublicLevel_almost p B r d.cutLayers (d.input inc c) round hround
    hn hm hW hδ hs hL (d.input_top inc c) (d.input_capacity inc c)
  unfold roundedAdvanceM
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
theorem roundedHierarchyRunM_almost (round : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (hround : ∀ D z, evalExact (round D z) = gridFloorReal D z) (inc : Incidence G) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W = (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) (k : ℕ) (s : PrefixData n)
    (hs : Prefix.Valid G c p.α p.β s.model) (hk : s.length + k ≤ p.levels) :
    Almost ((roundedHierarchyRunM round inc c B r k s).interpret Level.provide)
      (fun t => Prefix.Valid G c p.α p.β t.model ∧ t.length = s.length + k)
      ((k : ℝ≥0∞) * levelRisk p) := by
  induction k generalizing s with
  | zero => exact Almost.pure_of ⟨hs, by omega⟩ _
  | succ k ih =>
    have hL : s.length ≤ levelCountBound B :=
      (show s.length ≤ p.levels by omega).trans (p.levelBudget_le B hn hm hW.le)
    have h := roundedAdvanceM_almost p round hround inc B r hn hm hW hδ s hs hL
    unfold roundedHierarchyRunM
    rw [Method.interpret_bind]
    apply Level.risk_mono (h.bind (ε := (k : ℝ≥0∞) * levelRisk p) ?_) ?_
    · intro t _ ht
      have ht' : t.length + k ≤ p.levels := by omega
      exact (ih t ht.1 ht').monoOn (fun u _ hu => ⟨hu.1, by omega⟩)
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]

-- Sketch: Begin with the valid singleton vector. The public
-- hierarchy-step count is exactly one less than the prescribed
-- total of levels, including the edgeless case.
theorem roundedPrefixM_almost (round : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (hround : ∀ D z, evalExact (round D z) = gridFloorReal D z) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W = (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    Almost ((roundedPrefixM round G c B r).interpret Level.provide)
      (fun t => Prefix.Valid G c p.α p.β t.model ∧ t.length = p.levels)
      (↑(p.levels - 1) * levelRisk p) := by
  let s := PrefixData.start n
  have hs : Prefix.Valid G c p.α p.β s.model := by
    rw [show s.model = Prefix.start n from PrefixData.start_model]
    exact Prefix.valid_start (le_max_left ..) (le_max_left ..)
  have hsteps := hierarchyStepsPlan_exact p B hW
  have hlen : s.length = 1 := rfl
  have hk : s.length + (hierarchyStepsPlan n m B).value ≤ p.levels := by omega
  have h := roundedHierarchyRunM_almost p round hround (Incidence.make G) B r hn hm hW hδ _ s hs hk
  unfold roundedPrefixM
  have he : (hierarchyStepsPlan n m B).value = p.levels - 1 := by omega
  refine Level.risk_mono (h.monoOn ?_) ?_
  · intro t _ ht
    exact ⟨ht.1, by omega⟩
  · rw [he]


-- Sketch: Compose the prefix error bound with deterministic final
-- family assembly. The tuned risk budget dominates the accumulated
-- per-game risk across every recursive parent and every level.
theorem roundedBuilderM_almost (round : ℕ → ℝ → Method (OpRet ℝ) ℝ)
    (hround : ∀ D z, evalExact (round D z) = gridFloorReal D z) (B a : ℕ) (h : Tuned p B a)
    (hW : p.W = (B : ℝ) + 1) :
    Almost ((roundedBuilderM round G c B a).interpret Level.provide) (Constructed G c B a)
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a)) := by
  unfold roundedBuilderM
  rw [Method.interpret_bind]
  have hp := roundedPrefixM_almost p round hround B (gameExponent a) h.vertices h.edges hW h.accuracy
  apply Level.risk_mono (hp.bind (ε := 0) ?_) ?_
  · intro s _ hs
    exact Almost.pure_of (final_family p B a h s hs.1 hs.2) _
  · rw [add_zero]
    apply h.risk
    have hd : ENNReal.ofReal p.δ ≤ 4 * ENNReal.ofReal p.δ := by
      simpa only [one_mul] using
        (mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 4 by norm_num) (ENNReal.ofReal p.δ))
    exact hd


-- Sketch: The exact real rounding operation is pure; the tuned
-- public parameters come from the supplied capacity envelope.
noncomputable def roundedBuilderReal : Builder ℝ :=
  roundedBuilderM (fun D z => pure (gridFloorReal D z))

-- Sketch: The exact real grid interpreter satisfies the proved rounded
-- hierarchy builder theorem for every permitted input envelope.
theorem roundedBuilderReal_reliable : Reliable roundedBuilderReal := by
  intro n m G c B a hB hn hm hc hupper
  let p : Params G c :=
    ⟨Fin.val, (B : ℝ) + 1, by positivity, hc, hupper,
      1 / ((B : ℝ) + 1) ^ gameExponent a, by positivity⟩
  exact roundedBuilderM_almost p _ (fun _ _ => rfl) B a ⟨hB, hn, hm, le_rfl, rfl⟩ rfl

end BlockFlow.Impl.Hierarchy

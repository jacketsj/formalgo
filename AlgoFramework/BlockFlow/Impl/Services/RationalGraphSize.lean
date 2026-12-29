import BlockFlow.Impl.Services.RationalGraphMeasured
import BlockFlow.Impl.Hierarchy.RoundedSize

/-!
# Uniform sparse size of finite graph replies

Exact finite scalar replies are admissible opaque answers. Every
emitted row array therefore satisfies the rounded builder's all-reply
size and weighted-volume bounds, regardless of the random signs.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Sampling BlockFlow.Gen.IncidentPack

variable {n m : ℕ}

-- Sketch: Erasing the measured builder charge preserves the
-- actual family's size and weighted-volume guarantees.
theorem finiteGraphMeasuredM_size_weight (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ)
    (weight : Fin n → ℕ) :
    (finiteGraphMeasuredM G w ell a).Ensures (fun y => ∀ f, y.1 = some f →
      f.count ≤ levelCountBound (Online.bound ell) * n ∧
      Buckets.size f.rows ≤ levelCountBound (Online.bound ell) * n ∧
      familyWeight weight f ≤ levelCountBound (Online.bound ell) * ∑ u, weight u) := by
  unfold finiteGraphMeasuredM
  simp only [(dyadicPlan_spec _).1]
  by_cases h : n ≤ 2 ^ (35 * ell) ∧ m ≤ 2 ^ (35 * ell)
  · rw [if_pos h, Method.ensures_bind]
    let B := Online.bound ell
    let c := Method.readVector (rationalScalePlan w ell).value
    let round := fun D z => (pure (gridFloorRat D z) : Method (OpRet ℚ) ℚ)
    let p := roundedFullMeasuredBuilderM round G c B (a + 1)
    have hw := roundedBuilderM_size_weight round G c B (a + 1) h.1 h.2 weight
    rw [← roundedFullMeasuredBuilderM_value, Method.ensures_map] at hw
    have he := Level.rationalSignsMeasured_ensures p _ hw
    refine he.weaken ?_
    intro out hout
    cases out with
    | none => exact (Method.ensures_pure _ _).mpr (by intro f hf; cases hf)
    | some out =>
      obtain ⟨⟨fam,fee⟩,q⟩ := out
      apply (Method.ensures_pure _ _).mpr
      exact hout (fam,fee) q rfl
  · rw [if_neg h]
    exact (Method.ensures_pure _ _).mpr (by intro f hf; cases hf)

-- Sketch: The eager result is the first component of the measured
-- calculation and inherits the row count and storage bounds.
theorem finiteGraphEager_size (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    (finiteGraphEagerM G w ell a).Ensures (fun y => ∀ f, y = some f →
      f.count ≤ levelCountBound (Online.bound ell) * n ∧
      Buckets.size f.rows ≤ levelCountBound (Online.bound ell) * n) := by
  unfold finiteGraphEagerM
  rw [Method.ensures_map]
  exact (finiteGraphMeasuredM_size_weight G w ell a (fun _ => 1)).weaken
    fun _ hp f hf => ⟨(hp f hf).1, (hp f hf).2.1⟩

-- Sketch: The erased result retains every row membership.
theorem finiteGraphEager_weight (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ)
    (weight : Fin n → ℕ) :
    (finiteGraphEagerM G w ell a).Ensures (fun y => ∀ f, y = some f →
      familyWeight weight f ≤ levelCountBound (Online.bound ell) * ∑ u, weight u) := by
  unfold finiteGraphEagerM
  rw [Method.ensures_map]
  exact (finiteGraphMeasuredM_size_weight G w ell a weight).weaken
    fun _ hp f hf => (hp f hf).2.2

end BlockFlow.Impl.Services

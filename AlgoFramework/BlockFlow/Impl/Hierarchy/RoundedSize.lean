import BlockFlow.Impl.Hierarchy.WeightedVolume
import BlockFlow.Impl.Hierarchy.RoundedWork

/-!
# All-path sizes of rounded hierarchy families

The deterministic public number of retained partitions is unchanged.
Every layer contains each vertex exactly once, also on unsuccessful
randomized paths.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Spec BlockFlow.Approx.Level BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.Sampling

variable {V : Type} [Inhabited V] {n m : ℕ}

-- Sketch: The singleton partition and fixed number of transitions
-- imply the required public length bound.
theorem roundedPrefixM_size (round : ℕ → V → Method (OpRet V) V)
    (G : Digraph n m) (c : Fin m → V) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    (roundedPrefixM round G c B r).Ensures (fun s => s.length ≤ levelCountBound B) := by
  have hk := hierarchyStepsPlan_le B n m hn hm
  unfold roundedPrefixM
  refine (roundedHierarchyRunM_length round (Incidence.make G) c B r
    (hierarchyStepsPlan n m B).value (PrefixData.start n)).weaken ?_
  intro s hs
  change s.length = 1 + (hierarchyStepsPlan n m B).value at hs
  unfold levelCountBound
  omega

-- Sketch: Final row assembly copies the exact represented
-- partitions. Size and weighted sum depend only on prefix length.
theorem roundedBuilderM_size_weight (round : ℕ → V → Method (OpRet V) V)
    (G : Digraph n m) (c : Fin m → V) (B a : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (w : Fin n → ℕ) :
    (roundedBuilderM round G c B a).Ensures (fun y => ∀ f, y = some f →
      f.count ≤ levelCountBound B * n ∧ Buckets.size f.rows ≤ levelCountBound B * n ∧
      familyWeight w f ≤ levelCountBound B * ∑ u, w u) := by
  unfold roundedBuilderM
  rw [Method.ensures_bind]
  refine (roundedPrefixM_size round G c B (gameExponent a) hn hm).weaken ?_
  intro s hs
  apply (Method.ensures_pure _ _).mpr
  intro f hf
  obtain rfl := Option.some.inj hf
  let d := (refinementDataPlan s).value
  refine ⟨d.rows_length_le.trans (Nat.mul_le_mul_right _ hs), ?_, ?_⟩
  · rw [d.family_size]; exact Nat.mul_le_mul_right _ hs
  · rw [d.family_weight]; exact Nat.mul_le_mul_right _ hs

end BlockFlow.Impl.Hierarchy

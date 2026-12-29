import BlockFlow.Impl.Hierarchy.LayoutWork
import BlockFlow.Impl.Hierarchy.Work

/-!
# All-path hierarchy output storage

The final prefix length is determined solely by public dimensions,
regardless of the opaque or random replies. Every refinement layer
is a vertex partition. Therefore the actual row count and total
member storage of the returned family obey a uniform sparse bound
on every reply sequence, including unsuccessful randomized paths.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level

variable {n : ℕ} {s : PrefixData n}

-- Sketch: The actual indexed family is a vector copy of the
-- concatenated member lists, so summing indexed row lengths
-- counts exactly the total vertices in the retained layers.
theorem RefinementData.family_size (x : RefinementData s) :
    Buckets.size x.family.rows = s.length * n := by
  have he : List.ofFn (Buckets.row x.family.rows) = x.rows := by
    change List.ofFn (fun i : Fin x.rows.length => x.rows[i.val]) = x.rows
    exact List.ofFn_getElem
  unfold Buckets.size
  rw [← Buckets.sum_finRange]
  have hl : (List.finRange x.family.count).map
      (fun i => (Buckets.row x.family.rows i).length) = x.rows.map List.length := by
    rw [← he, List.ofFn_eq_map, List.map_map]
    rfl
  rw [hl, x.rows_total]

variable {V : Type} [Inhabited V] {m : ℕ}

-- Sketch: The singleton frame plus the fixed public number of
-- emitted partitions gives at most levelCountBound B frames.
theorem prefixM_size (G : Digraph n m) (c : Fin m → V) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) :
    (prefixM G c B r).Ensures (fun s => s.length ≤ levelCountBound B) := by
  have hk := hierarchyStepsPlan_le B n m hn hm
  unfold prefixM
  refine (runM_length (Incidence.make G) c B r (hierarchyStepsPlan n m B).value
    (PrefixData.start n)).weaken ?_
  intro s hs
  change s.length = 1 + (hierarchyStepsPlan n m B).value at hs
  unfold levelCountBound
  omega

-- Sketch: Each actual final refinement family has at most one row
-- per vertex per layer and exactly one member record per vertex per
-- layer. Apply the all-reply bound on its prefix length.
theorem builderM_size (G : Digraph n m) (c : Fin m → V) (B a : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) :
    (builderM G c B a).Ensures (fun y => ∀ f, y = some f →
      f.count ≤ levelCountBound B * n ∧ Buckets.size f.rows ≤ levelCountBound B * n) := by
  unfold builderM
  rw [Method.ensures_bind]
  refine (prefixM_size G c B (gameExponent a) hn hm).weaken ?_
  intro s hs
  apply (Method.ensures_pure _ _).mpr
  intro f hf
  have he := Option.some.inj hf
  subst f
  let d := (refinementDataPlan s).value
  refine ⟨d.rows_length_le.trans (Nat.mul_le_mul_right _ hs), ?_⟩
  rw [d.family_size]
  exact Nat.mul_le_mul_right _ hs

-- Sketch: Project the row-count part of the joint storage theorem.
theorem builderM_count (G : Digraph n m) (c : Fin m → V) (B a : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) :
    (builderM G c B a).Ensures (fun y => ∀ f, y = some f →
      f.count ≤ levelCountBound B * n) :=
  (builderM_size G c B a hn hm).weaken fun _ h f hf => (h f hf).1

end BlockFlow.Impl.Hierarchy

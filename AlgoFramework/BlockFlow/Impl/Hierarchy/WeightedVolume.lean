import BlockFlow.Impl.Hierarchy.Size

/-!
# Weighted all-path size of represented hierarchy cuts

Every retained layer is a partition on every reply path. Counting
records with arbitrary nonnegative vertex weights therefore charges
each vertex exactly once per layer, even when the randomized family
quality guarantee fails. In particular degree-weighted cut scans
have the same sparse all-path bound.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level

variable {n : ℕ} {s : PrefixData n}

/-- Weighted scan volume of the actual row lists. -/
def familyWeight (w : Fin n → ℕ) (f : Sampling.Family n) : ℕ :=
  ∑ k, ((Buckets.row f.rows k).map w).sum

/-- Every represented layer contributes the full vertex weight
once, by its flattened partition permutation. -/
-- Sketch: Sum the flattened rows after mapping the weight.
theorem PartitionData.weighted_rows (d : PartitionData n) (w : Fin n → ℕ) :
    (d.rows.map fun r => (r.map w).sum).sum = ∑ u, w u := by
  have h := (d.perm.map w).sum_eq
  rw [List.map_flatten, List.sum_flatten, List.map_map, Buckets.sum_finRange] at h
  exact h

/-- Count-concatenation extends to any vertex-weighted traversal. -/
-- Sketch: Each retained partition contributes the same weighted
-- sum and each list concatenation adds that contribution.
theorem RefinementData.rows_weight (x : RefinementData s) (w : Fin n → ℕ) :
    (x.rows.map fun r => (r.map w).sum).sum = s.length * ∑ u, w u := by
  have hsum (ds : List (LayerData n)) :
      ((ds.flatMap fun d => d.partition.rows).map fun r => (r.map w).sum).sum =
        ds.length * ∑ u, w u := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append,
        d.partition.weighted_rows w, ih, List.length_cons]
      ring
  exact (hsum x.layers).trans (by rw [x.length])

/-- The actual materialized row vector has exactly the same
weighted volume as the concatenated partition rows. -/
-- Sketch: Convert the indexed row sum into its list view.
theorem RefinementData.family_weight (x : RefinementData s) (w : Fin n → ℕ) :
    familyWeight w x.family = s.length * ∑ u, w u := by
  have he : List.ofFn (Buckets.row x.family.rows) = x.rows := by
    change List.ofFn (fun i : Fin x.rows.length => x.rows[i.val]) = x.rows
    exact List.ofFn_getElem
  unfold familyWeight
  rw [← Buckets.sum_finRange]
  have hl : (List.finRange x.family.count).map
      (fun i => ((Buckets.row x.family.rows i).map w).sum) =
      x.rows.map (fun r => (r.map w).sum) := by
    rw [← he, List.ofFn_eq_map, List.map_map]
    rfl
  rw [hl, x.rows_weight]

variable {V : Type} [Inhabited V] {m : ℕ}

/-- The weighted volume of every actual returned hierarchy family
is bounded by the public level count and the total vertex weight. -/
-- Sketch: Transfer the unconditional prefix-length bound through
-- the exact partition-weight equation.
theorem builderM_weight (G : Digraph n m) (c : Fin m → V) (B a : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (w : Fin n → ℕ) :
    (builderM G c B a).Ensures (fun y => ∀ f, y = some f →
      familyWeight w f ≤ levelCountBound B * ∑ u, w u) := by
  unfold builderM
  rw [Method.ensures_bind]
  refine (prefixM_size G c B (gameExponent a) hn hm).weaken ?_
  intro s hs
  apply (Method.ensures_pure _ _).mpr
  intro f hf
  obtain rfl := Option.some.inj hf
  rw [RefinementData.family_weight]
  exact Nat.mul_le_mul_right _ hs

end BlockFlow.Impl.Hierarchy

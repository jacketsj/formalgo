import BlockFlow.Impl.Hierarchy.Sort
import BlockFlow.Impl.Hierarchy.Prefix

/-!
# Group the vertices by a public integer key

One record is emitted per original vertex. Grouping uses the charged
comparison plan and discards the key field only after sorting. Every
stored row is a nonempty duplicate-free list. The flattened lists form
a permutation of the original vertex enumeration.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library GroupRuns BlockFlow.Approx.Level Finset

variable {n : ℕ}

/-- A finite type for the integer keys. This bound occurs only in the
types and proof of each record; the comparison plan reads its value,
and never allocates or enumerates this key universe. -/
def keyBound (key : Fin n → ℕ) : ℕ :=
  1 + ((List.finRange n).map key).foldl max 0

-- Sketch: A fold of maxima is at least every encountered element.
theorem le_foldMax {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) (b : ℕ) :
    a ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simpa only [List.foldl_cons] using
        (show a ≤ xs.foldl max (max b a) from by
          have hbase (ys : List ℕ) (z : ℕ) : z ≤ ys.foldl max z := by
            induction ys generalizing z with
            | nil => rfl
            | cons w ws hw => exact (le_max_left z w).trans (hw (max z w))
          exact (le_max_right _ _).trans (hbase xs _))
    · exact ih ha (max b x)

-- Sketch: Every vertex occurs in the enumeration used by the logical
-- maximum. Hence its integer key fits the finite key type.
theorem key_lt (key : Fin n → ℕ) (v : Fin n) : key v < keyBound key := by
  have h := le_foldMax (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩ :
    key v ∈ (List.finRange n).map key) 0
  unfold keyBound
  omega

/-- Integer key paired with its original vertex ID. -/
def keyed (key : Fin n → ℕ) (v : Fin n) : Fin (keyBound key) × Fin n :=
  (⟨key v, key_lt key v⟩, v)

/-- Record list of all vertices, with each key read exactly once. -/
def keyRecords (key : Fin n → ℕ) : List (Fin (keyBound key) × Fin n) :=
  (List.finRange n).map (keyed key)

-- Sketch: Original vertex positions make record extraction injective.
theorem keyRecords_nodup (key : Fin n → ℕ) : (keyRecords key).Nodup :=
  (List.nodup_finRange _).map (fun _ _ h => congrArg Prod.snd h)

-- Sketch: A record's key equals the key at its vertex.
theorem mem_keyRecords (key : Fin n → ℕ) (k : Fin (keyBound key)) (v : Fin n) :
    (k, v) ∈ keyRecords key ↔ k.val = key v := by
  simp only [keyRecords, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, he⟩
    have hv : i = v := congrArg Prod.snd he
    subst i
    exact (congrArg (fun a : Fin (keyBound key) × Fin n => a.1.val) he).symm
  · intro he
    exact ⟨v, Prod.ext (Fin.ext he.symm) rfl⟩

/-- Actual charged grouping before discarding the common key labels. -/
def keyedGroups (key : Fin n → ℕ) := groupPlan (keyRecords key)

/-- The represented row lists, one per encountered key. -/
def rowPlan (key : Fin n → ℕ) : Charged (List (List (Fin n))) :=
  (keyedGroups key).thenDo fun gs => Charged.pay (3 * n + gs.length + 2) (gs.map Prod.snd)

-- Sketch: Record expansion and projection recover every original
-- vertex exactly once.
theorem rowPlan_perm (key : Fin n → ℕ) :
    (rowPlan key).value.flatten.Perm (List.finRange n) := by
  have h := (groupPlan_perm (keyRecords key)).map Prod.snd
  simp only [keyRecords, List.map_map, Function.comp_def, keyed, List.map_id'] at h
  change ((keyedGroups key).value.flatMap expand).map Prod.snd |>.Perm _ at h
  simpa only [rowPlan, Charged.thenDo_value, Charged.pay_value, List.flatten_eq_flatMap, List.flatMap_map,
    List.map_flatMap, expand, List.map_map, Function.comp_def, List.map_id', id_eq] using h

-- Sketch: A run is a nonempty row, and every emitted row comes
-- from one run of the actual sorted stream.
theorem rowPlan_nonempty (key : Fin n → ℕ) :
    ∀ row ∈ (rowPlan key).value, row ≠ [] := by
  intro row hr
  obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hr
  exact groupPlan_nonempty _ _ hm

-- Sketch: Flattening is a permutation of a duplicate-free enumeration.
theorem rowPlan_nodup (key : Fin n → ℕ) :
    ∀ row ∈ (rowPlan key).value, row.Nodup :=
  (List.nodup_flatten.mp ((rowPlan_perm key).nodup_iff.mpr (List.nodup_finRange n))).1

-- Sketch: The total member list has exactly n entries.
theorem rowPlan_total (key : Fin n → ℕ) :
    (((rowPlan key).value.map List.length).sum) = n := by
  simpa [List.length_flatten] using (rowPlan_perm key).length_eq

-- Sketch: Each nonempty row consumes at least one member.
theorem rowPlan_length (key : Fin n → ℕ) : (rowPlan key).value.length ≤ n := by
  have hlen (rows : List (List (Fin n))) (hn : ∀ row ∈ rows, row ≠ []) :
      rows.length ≤ (rows.map List.length).sum := by
    induction rows with
    | nil => simp
    | cons row rows ih =>
      have hpos := List.length_pos_iff.mpr (hn row (by simp))
      have h := ih (fun r hr => hn r (List.mem_cons_of_mem _ hr))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact (hlen _ (rowPlan_nonempty key)).trans_eq (rowPlan_total key)

-- Sketch: The common key of a run equals that of every one of
-- its members, and the row contains every vertex with that key.
theorem rowPlan_class (key : Fin n → ℕ) {row : List (Fin n)}
    (hr : row ∈ (rowPlan key).value) (v : Fin n) (hv : v ∈ row) :
    row.toFinset = keyClass key v := by
  obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hr
  have he := (mem_keyRecords key r.1 v).mp ((groupPlan_row hm v).mp hv)
  ext w
  simp only [List.mem_toFinset, keyClass, mem_filter, mem_univ, true_and]
  rw [groupPlan_row hm w, mem_keyRecords, he, eq_comm]

-- Sketch: Every vertex appears once in the expanded grouping. Its
-- containing run is exactly its key class.
theorem rowPlan_covers (key : Fin n → ℕ) (v : Fin n) :
    ∃ row ∈ (rowPlan key).value, v ∈ row := by
  have h := (rowPlan_perm key).mem_iff.mpr (List.mem_finRange v)
  exact List.mem_flatten.mp h

-- Sketch: Distinct nonempty rows of a duplicate-free flatten are
-- disjoint. Equal semantic cells would have a common member.
theorem rowPlan_cells_nodup (key : Fin n → ℕ) :
    ((rowPlan key).value.map List.toFinset).Nodup := by
  have h := List.nodup_flatten.mp ((rowPlan_perm key).nodup_iff.mpr (List.nodup_finRange n))
  apply List.pairwise_map.mpr
  apply h.2.imp_of_mem
  intro a b ha hb hab he
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (rowPlan_nonempty key a ha)
  exact List.disjoint_left.mp hab hv (List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hv))

-- Sketch: A nonempty row has a representative vertex. Conversely
-- the unique row containing each vertex is that vertex's key class.
theorem rowPlan_grouped (key : Fin n → ℕ) :
    Grouped key ((rowPlan key).value.map List.toFinset) := by
  refine ⟨rowPlan_cells_nodup key, ?_⟩
  intro C
  constructor
  · rintro h
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (rowPlan_nonempty key row hr)
    exact ⟨v, rowPlan_class key hr v hv⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨row, hr, hv⟩ := rowPlan_covers key v
    exact List.mem_map.mpr ⟨row, hr, rowPlan_class key hr v hv⟩

end BlockFlow.Impl.Hierarchy

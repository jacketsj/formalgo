import BlockFlow.Impl.Hierarchy.Group
import Engine.Library.BucketTranspose

/-!
# Dense row labels from an indexed vertex partition

The grouping output is a partition into explicit nonempty vertex
lists. A sparse transpose gives the unique row position of each
vertex. The resulting dense rank vector is used as the second key
coordinate while constructing the next common-refinement layer.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Approx.Level Finset

/-- A partition written as explicit vertex rows. -/
structure PartitionData (n : ℕ) where
  rows : List (List (Fin n))
  perm : rows.flatten.Perm (List.finRange n)
  nonempty : ∀ row ∈ rows, row ≠ []

namespace PartitionData

variable {n : ℕ} (x : PartitionData n)

/-- Copy the list of row heads into an indexed vector. -/
def table : Vector (List (Fin n)) x.rows.length :=
  ⟨x.rows.toArray, by simp⟩

-- Sketch: The indexed representation retains exactly its list row.
theorem row (i : Fin x.rows.length) : Buckets.row x.table i = x.rows.get i := by
  simp [Buckets.row, table]

-- Sketch: The flattened permutation is duplicate-free.
theorem flat_nodup : x.rows.flatten.Nodup :=
  x.perm.nodup_iff.mpr (List.nodup_finRange n)

-- Sketch: The nonempty rows cover disjoint pieces of n vertices;
-- each row therefore contributes at least one vertex.
theorem length_le : x.rows.length ≤ n := by
  have hlen (rows : List (List (Fin n))) (hne : ∀ row ∈ rows, row ≠ []) :
      rows.length ≤ rows.flatten.length := by
    induction rows with
    | nil => simp
    | cons row rs ih =>
      have h := ih (fun r hr => hne r (List.mem_cons_of_mem _ hr))
      have hp := List.length_pos_iff.mpr (hne row (by simp))
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega
  exact (hlen x.rows x.nonempty).trans_eq (by simpa using x.perm.length_eq)

-- Sketch: The explicit flattened enumeration contains every vertex.
theorem covers (v : Fin n) : ∃ i : Fin x.rows.length, v ∈ Buckets.row x.table i := by
  obtain ⟨r, hr, hv⟩ := List.mem_flatten.mp (x.perm.mem_iff.mpr (List.mem_finRange v))
  obtain ⟨i, hi⟩ := List.get_of_mem hr
  exact ⟨i, by rw [row, hi]; exact hv⟩

-- Sketch: Distinct row positions have disjoint member lists by the
-- duplicate-free flattened representation.
theorem unique (v : Fin n) {i j : Fin x.rows.length}
    (hi : v ∈ Buckets.row x.table i) (hj : v ∈ Buckets.row x.table j) : i = j := by
  rw [row] at hi hj
  have hd := List.pairwise_iff_get.mp (List.nodup_flatten.mp x.flat_nodup).2
  rcases lt_trichotomy i j with h | h | h
  · exact (List.disjoint_left.mp (hd i j h) hi hj).elim
  · exact h
  · exact (List.disjoint_left.mp (hd j i h) hj hi).elim

/-- Invert the partition by one stable sparse transpose. -/
def index := Buckets.transpose (Buckets.row x.table)

-- Sketch: Each inverse row contains precisely the row positions
-- carrying its vertex.
theorem mem_index (v : Fin n) (i : Fin x.rows.length) :
    i ∈ Buckets.row x.index v ↔ v ∈ Buckets.row x.table i := by
  simp [index, Buckets.row_transpose]

-- Sketch: The original partition covers each vertex.
theorem index_nonempty (v : Fin n) : Buckets.row x.index v ≠ [] := by
  obtain ⟨i, hi⟩ := x.covers v
  exact List.ne_nil_of_mem ((x.mem_index v i).mpr hi)

/-- Dense row labels stored by original vertex. The actual inverse
table is built once, then the head of each inverse row is read. -/
def ranks : Vector (Fin n) n :=
  let ix := x.index
  Vector.ofFn fun v => Fin.castLE x.length_le ((Buckets.row ix v).head (x.index_nonempty v))

-- Sketch: The inverse row's head belongs to it. Uniqueness identifies
-- its original row position with any row containing v.
theorem rank_eq (v : Fin n) (i : Fin x.rows.length) (hv : v ∈ Buckets.row x.table i) :
    Method.readVector x.ranks v = Fin.castLE x.length_le i := by
  let j := (Buckets.row x.index v).head (x.index_nonempty v)
  have hj := (x.mem_index v j).mp (List.head_mem _)
  have he := x.unique v hj hv
  simp only [ranks, Method.readVector, Vector.getElem_ofFn, Fin.eta]
  change Fin.castLE x.length_le j = _
  rw [he]

-- Sketch: Equality of stored row ranks means membership in one
-- common row, using the injective finite embedding.
theorem ranks_eq (u v : Fin n) :
    Method.readVector x.ranks u = Method.readVector x.ranks v ↔
      ∃ i : Fin x.rows.length, u ∈ Buckets.row x.table i ∧ v ∈ Buckets.row x.table i := by
  constructor
  · intro he
    obtain ⟨i, hi⟩ := x.covers u
    obtain ⟨j, hj⟩ := x.covers v
    rw [x.rank_eq u i hi, x.rank_eq v j hj] at he
    have eq := Fin.castLE_injective _ he
    subst j
    exact ⟨i, hi, hj⟩
  · rintro ⟨i, hu, hv⟩
    rw [x.rank_eq u i hu, x.rank_eq v i hv]

end PartitionData

variable {n : ℕ}

/-- Build the actual partition from one integer key per vertex. -/
def groupedPartitionPlan (key : Fin n → ℕ) : Charged (PartitionData n) :=
  let out := rowPlan key
  ⟨⟨out.value, rowPlan_perm key, rowPlan_nonempty key⟩, out.cost⟩

-- Sketch: The common row of two vertices is their common key class.
-- Conversely equal keys put both vertices in the same represented row.
theorem groupedPartition_ranks (key : Fin n → ℕ) (u v : Fin n) :
    let x := (groupedPartitionPlan key).value
    Method.readVector x.ranks u = Method.readVector x.ranks v ↔ key u = key v := by
  let x := (groupedPartitionPlan key).value
  change Method.readVector x.ranks u = Method.readVector x.ranks v ↔ _
  rw [x.ranks_eq]
  constructor
  · rintro ⟨i, hu, hv⟩
    let row := Buckets.row x.table i
    have hr : row ∈ (rowPlan key).value := by
      change row ∈ x.rows
      rw [show row = x.rows.get i from x.row i]
      exact List.get_mem _ _
    have hclass := rowPlan_class key hr v hv
    have hmem := List.mem_toFinset.mpr hu
    change u ∈ row.toFinset at hmem
    rw [hclass] at hmem
    exact (mem_filter.mp hmem).2
  · intro he
    obtain ⟨i, hv⟩ := x.covers v
    let row := Buckets.row x.table i
    have hr : row ∈ (rowPlan key).value := by
      change row ∈ x.rows
      rw [show row = x.rows.get i from x.row i]
      exact List.get_mem _ _
    have hclass := rowPlan_class key hr v hv
    have hu : u ∈ row.toFinset := by
      rw [hclass]
      simp [keyClass, he]
    exact ⟨i, List.mem_toFinset.mp hu, hv⟩

end BlockFlow.Impl.Hierarchy

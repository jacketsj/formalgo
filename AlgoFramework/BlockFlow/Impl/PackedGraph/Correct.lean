import BlockFlow.Impl.PackedGraph.Prepare

/-!
# Representation of a prepared packed parent

The materialized local solver input has precisely the graph, capacities,
top labels and family required by the transport theorems. Its inverse
vertex and edge arrays identify the original indices, used to distribute
the local answer to the next recursive parents.
-/

namespace BlockFlow.Impl.PackedGraph

open BlockFlow.Gen.IncidentPack BlockFlow.Gen BlockFlow.Gen.CutCoords
open Engine BlockFlow.Approx.PackedCuts Finset

variable {n m a k l L : ℕ} {G : Digraph n m} {A : Finset (Fin n)}
variable {V : Type}

/-- The row-array interpretation, without constructing a new array. -/
def Data.rowTable (d : Data V n m a k l) :
    Vector (List (Fin (k + 3))) d.cuts.length :=
  d.rows.cast d.cuts_length.symm

-- Sketch: Casting changes only the vector's type. Its semantic row
-- is the finset corresponding to the same stored list.
theorem Data.rowTable_get (d : Data V n m a k l) (i : Fin d.cuts.length) :
    (Buckets.row d.rowTable i).toFinset = d.cuts.get i := by
  simp [Buckets.row, Data.rowTable, Data.cuts]

/-- Mathematical correspondence of all prepared local fields. -/
structure Rep (p : IncidentPack G A k l) (d : Data V n m a k l)
    (P : Fin n → ℕ) (c : Fin m → V) (cuts : List (Finset (Fin n))) (L : ℕ) : Prop where
  graph : d.geometry.graph = p.graph
  cap : d.geometry.cap = p.cap c
  top : d.geometry.labels = p.restrict P
  local_slots : ∀ w, w ∈ p.localA ↔ w.val < a
  vertices : ∀ i : Fin a, d.geometry.vertices[i.val] ∈ A ∧
    (p.pack d.geometry.vertices[i.val]).val = i.val
  edges : ∀ i : Fin l, d.geometry.edges[i.val] = p.edge i
  family : BlockFlow.Approx.PackedCuts.Valid cuts A p.pack p.localA L d.cuts
  rowRep : BlockFlow.Impl.Layout.Rows d.cuts d.rowTable

variable {vs : List (Fin n)} (x : Incidence G) (r : RankedParent vs) (hn : vs.Nodup)
variable {cuts : List (Finset (Fin n))} {members : Fin n → List (Fin cuts.length)}

/-- The restricted-family builder has the exact numbering of build. -/
theorem ready (hi : Indexed cuts members) (ho : Overlap cuts L)
    (hc : ∀ v, {v} ∈ cuts) :
    Ready cuts vs.toFinset (build x r hn).localA L (localFamily r hn members) :=
  ⟨hn, rfl, (build x r hn).inside, (build x r hn).injective_inside,
    (build x r hn).covers, (build x r hn).vertex_local, hi, ho, hc⟩

-- Sketch: Combine the materialized graph correspondence with the
-- already verified packed-family builder. Row reads and inverse
-- indices are literal vector reads of the original list position.
theorem prepareRanked_rep (P : Fin n → ℕ) (c : Fin m → V)
    (hi : Indexed cuts members) (ho : Overlap cuts L) (hc : ∀ v, {v} ∈ cuts) :
    Rep (build x r hn) (prepareRanked x r hn P c members) P c cuts L := by
  let d := prepareRanked x r hn P c members
  let p := build x r hn
  have hr := ready x r hn hi ho hc
  refine ⟨materialize_graph x r hn P c, materialize_cap x r hn P c,
    materialize_labels x r hn P c, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    simp [build, RankedParent.slots]
  · intro i
    change (vertexVector vs)[i.val] ∈ vs.toFinset ∧ (r.index hn (vertexVector vs)[i.val]).val = i.val
    have he : (vertexVector vs)[i.val] = vs.get i := by simp [vertexVector]
    rw [he]
    exact ⟨List.mem_toFinset.mpr (List.get_mem _ _), r.index_get hn i⟩
  · intro i
    exact edgeVector_read x r i
  · change BlockFlow.Approx.PackedCuts.Valid cuts vs.toFinset p.pack p.localA L d.cuts
    rw [prepareRanked_cuts]
    exact hr.valid
  · intro i
    refine ⟨d.rowTable_get i, ?_⟩
    have hidx : i.val < d.rowCount := by
      rw [← d.cuts_length]
      exact i.isLt
    have hrows : i.val < (localFamily r hn members).rows.length := hidx
    have hmem : Buckets.row d.rowTable i ∈ (localFamily r hn members).rows := by
      change d.rows[i.val] ∈ _
      change ((localFamily r hn members).rows.toArray)[i.val]'(by simpa using hrows) ∈ _
      simp only [List.getElem_toArray]
      exact List.getElem_mem _
    exact hr.rows_nodup _ hmem

-- Sketch: Preparation uses the supplied scratch to compute r, invokes
-- its local materialization, and only then clears its marks. The
-- resulting local arrays retain the representation of the same pack.
theorem prepare_rep (scratch : Scratch n) (P : Fin n → ℕ) (c : Fin m → V)
    (hi : Indexed cuts members) (ho : Overlap cuts L) (hc : ∀ v, {v} ∈ cuts) :
    let d := (prepare x scratch vs hn P c members).1
    ∃ p : IncidentPack G vs.toFinset (packedSize vs) d.1, Rep p d.2 P c cuts L :=
  ⟨build x (RankedParent.prepare vs hn scratch.marks scratch.clear scratch.ranks) hn,
    prepareRanked_rep x _ hn P c hi ho hc⟩

end BlockFlow.Impl.PackedGraph

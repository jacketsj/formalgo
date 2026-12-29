import BlockFlow.Gen.IncidentPack.Edges
import BlockFlow.Impl.Layout.Frame
import BlockFlow.Approx.Level.FamilySize

/-!
# Sparse represented cut rows for the directed solver

Precompute each fixed row's crossing-edge list from its vertex list
and the global incidence buckets. A shared boolean scratch is painted
and cleared only on the current row. Each crossing edge is emitted
once at its inside endpoint. Both the vertex and edge storage bounds
follow from overlap of the fixed cut family.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Gen.CutCoords Finset

variable {n m L : ℕ} (G : Digraph n m)

/-- Edges crossing a marked row at its inside endpoint v. -/
def crossingChunk (inc : Incidence G) (marked : Fin n → Bool) (v : Fin n) : List (Fin m) :=
  (inc.outgoing v).filter (fun e => !marked (G.head e)) ++
  (inc.incoming v).filter (fun e => !marked (G.tail e))

/-- Scan only the supplied vertex row and its incidence buckets. -/
def crossingRow (inc : Incidence G) (vs : List (Fin n)) (marked : Fin n → Bool) : List (Fin m) :=
  vs.flatMap (crossingChunk G inc marked)

-- Sketch: A crossing record is either outgoing with an outside head
-- or incoming with an outside tail.
theorem mem_crossingChunk (inc : Incidence G) (C : Finset (Fin n))
    (marked : Fin n → Bool) (hm : ∀ v, marked v = decide (v ∈ C)) (v : Fin n) (e : Fin m) :
    e ∈ crossingChunk G inc marked v ↔
      (G.tail e = v ∧ G.head e ∉ C) ∨ (G.head e = v ∧ G.tail e ∉ C) := by
  simp [crossingChunk, inc.mem_outgoing, inc.mem_incoming, hm]

-- Sketch: Each emitted edge crosses C. Conversely the unique inside
-- endpoint of a crossing edge is listed and emits that edge.
theorem crossingRow_mem (inc : Incidence G) (vs : List (Fin n)) (marked : Fin n → Bool)
    (hm : ∀ v, marked v = decide (v ∈ vs.toFinset)) (e : Fin m) :
    e ∈ crossingRow G inc vs marked ↔ G.Crosses vs.toFinset e := by
  simp only [crossingRow, List.mem_flatMap, mem_crossingChunk G inc vs.toFinset marked hm,
    Digraph.Crosses, List.mem_toFinset]
  constructor
  · rintro ⟨v, hv, ⟨rfl, hn⟩ | ⟨rfl, hn⟩⟩
    · exact Or.inl ⟨hv, hn⟩
    · exact Or.inr ⟨hn, hv⟩
  · rintro (⟨ht, hh⟩ | ⟨ht, hh⟩)
    · exact ⟨G.tail e, ht, Or.inl ⟨rfl, hh⟩⟩
    · exact ⟨G.head e, hh, Or.inr ⟨rfl, ht⟩⟩

-- Sketch: Incoming and outgoing parts cannot repeat an edge at an
-- inside endpoint. Distinct inside endpoints' chunks are disjoint,
-- because a crossing edge has precisely one inside endpoint.
theorem crossingRow_nodup (inc : Incidence G) (vs : List (Fin n)) (hn : vs.Nodup)
    (marked : Fin n → Bool) (hm : ∀ v, marked v = decide (v ∈ vs.toFinset)) :
    (crossingRow G inc vs marked).Nodup := by
  rw [crossingRow, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [crossingChunk, List.nodup_append]
    refine ⟨(inc.outgoing_nodup v).filter _, (inc.incoming_nodup v).filter _, ?_⟩
    intro e he f hf heq
    subst f
    have ht := (inc.mem_outgoing v e).mp (List.mem_filter.mp he).1
    simp [hm, ht, hv] at hf
  · apply hn.imp_of_mem
    intro v w hv hw hne e he hf
    rw [mem_crossingChunk G inc vs.toFinset marked hm] at he hf
    rcases he with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rcases hf with ⟨ht', hh'⟩ | ⟨hh', ht'⟩
    · exact hne (ht.symm.trans ht')
    · exact hh (hh'.symm ▸ List.mem_toFinset.mpr hw)
    · exact ht (ht'.symm ▸ List.mem_toFinset.mpr hw)
    · exact hne (hh.symm.trans hh')

/-- The fixed sparse row table and its crossing-edge index. -/
structure RowData (n m L : ℕ) where
  vertices : Vector (List (Fin n)) L
  edges : Vector (List (Fin m)) L

/-- Preprocess fixed rows with one shared scratch. -/
def RowData.make (inc : Incidence G) (rs : Vector (List (Fin n)) L) : RowData n m L :=
  ⟨rs, RowMarks.tabulate (Buckets.row rs)
    (fun i flags => crossingRow G inc (Buckets.row rs i) flags) []⟩

/-- Both row tables represent the same semantic family. -/
structure RowData.Rep (d : RowData n m L) (cuts : List (Finset (Fin n))) (hL : cuts.length = L) : Prop where
  vertices : ∀ i : Fin cuts.length, (Buckets.row d.vertices (Fin.cast hL i)).toFinset = cuts.get i ∧
    (Buckets.row d.vertices (Fin.cast hL i)).Nodup
  edges : ∀ i : Fin cuts.length,
    ∀ e, e ∈ Buckets.row d.edges (Fin.cast hL i) ↔ G.Crosses (cuts.get i) e
  edge_nodup : ∀ i : Fin cuts.length, (Buckets.row d.edges (Fin.cast hL i)).Nodup

-- Sketch: The scratch callback sees exactly the row membership bits.
-- Apply the per-row crossing enumeration and uniqueness properties.
theorem RowData.make_rep (inc : Incidence G) {cuts : List (Finset (Fin n))}
    (rs : Vector (List (Fin n)) cuts.length) (h : BlockFlow.Impl.Layout.Rows cuts rs) :
    (RowData.make G inc rs).Rep G cuts rfl := by
  refine ⟨h, ?_, ?_⟩
  · intro i e
    change e ∈ (RowMarks.tabulate _ _ _)[i.val] ↔ _
    rw [RowMarks.get_tabulate]
    rw [← (h i).1]
    exact crossingRow_mem G inc _ _ (fun v => by simp) e
  · intro i
    change ((RowMarks.tabulate (Buckets.row rs)
      (fun j flags => crossingRow G inc (Buckets.row rs j) flags) [])[i.val]).Nodup
    rw [RowMarks.get_tabulate]
    exact crossingRow_nodup G inc _ (h i).2 _ (fun v => by simp)

end BlockFlow.Impl.Fair

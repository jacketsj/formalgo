import BlockFlow.Gen.IncidentPack.Rank
import Engine.Library.Fibers

/-!
# Enumerating all retained parent edges

The global incoming and outgoing incidence buckets are constructed once.
A packed parent lists every outgoing edge of its vertices, and lists an
incoming edge only when its tail is outside the marked parent. Thus every
incident edge is emitted once, including loops and parallel edges.
-/

namespace BlockFlow.Gen.IncidentPack

open Finset Engine

variable {n m : ℕ} (G : Digraph n m)

/-- Global incidence index. Its arrays are shared by all parent calls. -/
structure Incidence where
  out : Vector (List (Fin m)) n
  inc : Vector (List (Fin m)) n
  out_eq : out = Fibers.rows G.tail
  inc_eq : inc = Fibers.rows G.head

/-- Precompute both incidence indices in two stable scatters. -/
def Incidence.make : Incidence G :=
  ⟨Fibers.rows G.tail, Fibers.rows G.head, rfl, rfl⟩

namespace Incidence

variable {G} (x : Incidence G)

/-- The outgoing list at a vertex. -/
def outgoing (v : Fin n) : List (Fin m) := Buckets.row x.out v

/-- The incoming list at a vertex. -/
def incoming (v : Fin n) : List (Fin m) := Buckets.row x.inc v

-- Sketch: The outgoing bucket is exactly the tail preimage.
theorem mem_outgoing (v : Fin n) (e : Fin m) : e ∈ x.outgoing v ↔ G.tail e = v := by
  rw [outgoing, x.out_eq]
  exact Fibers.mem G.tail v e

-- Sketch: The incoming bucket is exactly the head preimage.
theorem mem_incoming (v : Fin n) (e : Fin m) : e ∈ x.incoming v ↔ G.head e = v := by
  rw [incoming, x.inc_eq]
  exact Fibers.mem G.head v e

-- Sketch: Each bucket enumerates distinct original indices.
theorem outgoing_nodup (v : Fin n) : (x.outgoing v).Nodup := by
  rw [outgoing, x.out_eq]
  exact Fibers.nodup G.tail v

-- Sketch: Incoming buckets also have no repeated indices.
theorem incoming_nodup (v : Fin n) : (x.incoming v).Nodup := by
  rw [incoming, x.inc_eq]
  exact Fibers.nodup G.head v

-- Sketch: The stored lengths count the corresponding endpoint fibers.
theorem outgoing_length (v : Fin n) : (x.outgoing v).length = #{e | G.tail e = v} := by
  rw [outgoing, x.out_eq]
  exact Fibers.length G.tail v

-- Sketch: Incoming length similarly counts all head incidences.
theorem incoming_length (v : Fin n) : (x.incoming v).length = #{e | G.head e = v} := by
  rw [incoming, x.inc_eq]
  exact Fibers.length G.head v

variable {vs : List (Fin n)} (r : RankedParent vs)

/-- Edges emitted by one parent vertex: all outgoing edges and incoming
ones whose tail has no parent mark. -/
def chunk (v : Fin n) : List (Fin m) :=
  x.outgoing v ++ (x.incoming v).filter (fun e => !r.marks[(G.tail e).val])

/-- Scan only incidence lists of marked parent vertices. -/
def retained : List (Fin m) := vs.flatMap (x.chunk r)

-- Sketch: Filter membership uses exactly the prepared mark of the tail.
theorem mem_chunk (v : Fin n) (e : Fin m) :
    e ∈ x.chunk r v ↔ G.tail e = v ∨ (G.head e = v ∧ G.tail e ∉ vs) := by
  simp [chunk, x.mem_outgoing, x.mem_incoming, r.marked]

-- Sketch: A tail in the parent gives emission at its tail; otherwise
-- a head in the parent gives emission at its head.
theorem mem_retained (e : Fin m) :
    e ∈ x.retained r ↔ e ∈ incidentEdges G vs.toFinset := by
  simp only [retained, List.mem_flatMap, mem_chunk, incidentEdges, mem_filter,
    mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨v, hv, he | ⟨he, _⟩⟩
    · exact Or.inl (he.symm ▸ hv)
    · exact Or.inr (he.symm ▸ hv)
  · rintro (ht | hh)
    · exact ⟨G.tail e, ht, Or.inl rfl⟩
    · by_cases ht : G.tail e ∈ vs
      · exact ⟨G.tail e, ht, Or.inl rfl⟩
      · exact ⟨G.head e, hh, Or.inr ⟨rfl, ht⟩⟩

-- Sketch: Neither bucket contains duplicates, and the incoming part
-- excludes any edge having this parent vertex as tail.
theorem chunk_nodup (v : Fin n) (hv : v ∈ vs) : (x.chunk r v).Nodup := by
  rw [chunk, List.nodup_append]
  refine ⟨x.outgoing_nodup v, (x.incoming_nodup v).filter _, ?_⟩
  intro e ho e' hi he
  subst e'
  have ht := (x.mem_outgoing v e).mp ho
  simp [ht, r.marked, hv] at hi

-- Sketch: For any emitted edge with tail in the parent, only the
-- tail vertex can emit it. Otherwise only the head vertex can emit it.
theorem chunk_unique {v w : Fin n} (hv : v ∈ vs) (hw : w ∈ vs)
    {e : Fin m} (he : e ∈ x.chunk r v) (he' : e ∈ x.chunk r w) : v = w := by
  rw [x.mem_chunk] at he he'
  rcases he with ht | ⟨hh, hn⟩ <;> rcases he' with ht' | ⟨hh', hn'⟩
  · exact ht.symm.trans ht'
  · exact (hn' (ht.symm ▸ hv)).elim
  · exact (hn (ht'.symm ▸ hw)).elim
  · exact hh.symm.trans hh'

-- Sketch: Duplicate-free parent vertices give disjoint duplicate-free
-- incidence chunks, by the unique-emitter property.
theorem retained_nodup (hn : vs.Nodup) : (x.retained r).Nodup := by
  rw [retained, List.nodup_flatMap]
  refine ⟨fun v hv => x.chunk_nodup r v hv, ?_⟩
  apply List.Pairwise.imp_of_mem _ hn
  intro v w hv hw hne
  intro e he he'
  exact hne (x.chunk_unique r hv hw he he')

/-- Number of incidence entries read in the enumeration. -/
def visits : ℕ := (vs.map fun v => (x.outgoing v).length + (x.incoming v).length).sum

-- Sketch: The incoming filter only deletes entries.
theorem chunk_length_le (v : Fin n) :
    (x.chunk r v).length ≤ (x.outgoing v).length + (x.incoming v).length := by
  unfold chunk
  rw [List.length_append]
  exact Nat.add_le_add_left (List.length_filter_le ..) _

-- Sketch: Sum each local chunk's bound along the parent list.
theorem retained_length_le : (x.retained r).length ≤ x.visits (vs := vs) := by
  unfold retained visits
  rw [List.length_flatMap]
  exact List.sum_le_sum (fun v _ => x.chunk_length_le r v)

end Incidence
end BlockFlow.Gen.IncidentPack

import Engine.IncidenceWalk
import Engine.Library.Buckets

/-!
# Euler orientation: represented incidence rows

Each edge has two directed incidence records, including a loop.
Build the rows by one indexed scatter of those records. A
traversal stores the remaining suffix of each row as a list,
so consuming an incidence needs a head/tail operation and one
indexed replacement. There is no indexed access into a list.
-/

namespace Engine.Library.Euler

open Engine

variable {n m : ℕ}

/-- The finite graph and enabled-edge mask are stored as vectors. -/
structure Input (n m : ℕ) where
  source : Vector (Fin n) m
  target : Vector (Fin n) m
  enabled : Vector Bool m

/-- Interpret the stored endpoints as an incidence relation. -/
def Input.graph (x : Input n m) : Incidence (Fin n) (Fin m) :=
  ⟨fun e => x.source[e.val], fun e => x.target[e.val]⟩

/-- Exact lookup of the enabled-edge mask. -/
def Input.use (x : Input n m) (e : Fin m) : Bool := x.enabled[e.val]

abbrev Arc (m : ℕ) := Incidence.Direction (Fin m)
abbrev Rows (n m : ℕ) := Vector (List (Arc m)) n

/-- Two endpoint-tagged records for each stored edge. -/
def Input.entries (x : Input n m) : List (Fin n × Arc m) :=
  (List.finRange m).flatMap fun e =>
    [(x.graph.tail (e, true), (e, true)), (x.graph.tail (e, false), (e, false))]

/-- Indexed scatter produces rows of all incidence records. -/
def Input.rows (x : Input n m) : Rows n m := Buckets.build x.entries

/-- Exactly the two directed incidence records are generated per edge. -/
-- Sketch: Expand the flatMap over the edge enumeration.
theorem Input.entries_length (x : Input n m) : x.entries.length = 2 * m := by
  unfold entries
  simp [List.length_flatMap, Nat.mul_comm]

/-- A generated record has the tail vertex as its row key. -/
-- Sketch: Split on the Boolean orientation and use membership of finRange.
theorem Input.mem_entries (x : Input n m) (v : Fin n) (a : Arc m) :
    (v, a) ∈ x.entries ↔ v = x.graph.tail a := by
  rcases a with ⟨e, dir⟩
  cases dir <;>
    simp [entries, List.mem_flatMap, Incidence.tail, Prod.ext_iff, and_comm, eq_comm]

/-- Each row contains all directed incidence records from that vertex. -/
-- Sketch: Stable scatter groups records by their tail key.
theorem Input.row_mem (x : Input n m) (v : Fin n) (a : Arc m) :
    a ∈ Buckets.row x.rows v ↔ x.graph.tail a = v := by
  have hh := Buckets.row_build_map x.entries id v
  simp only [List.map_id] at hh
  rw [Input.rows, hh]
  constructor
  · intro h
    obtain ⟨p, hp, hpa⟩ := List.mem_filterMap.mp h
    rcases p with ⟨w, b⟩
    by_cases hv : w = v
    · simp [hv] at hpa
      subst w
      subst b
      exact (x.mem_entries v a).mp hp |>.symm
    · simp [hv] at hpa
  · intro h
    apply List.mem_filterMap.mpr
    exact ⟨(v, a), (x.mem_entries v a).mpr h.symm, by simp⟩

/-- The actual row volume is exactly twice the edge count. -/
-- Sketch: Buckets.build creates one cell per input record.
theorem Input.rows_size (x : Input n m) : Buckets.size x.rows = 2 * m := by
  rw [Input.rows, Buckets.size_build, entries_length]

end Engine.Library.Euler

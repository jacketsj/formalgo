import BlockFlow.Gen.IncidentPack.Materialize
import BlockFlow.Impl.PackedFamily

/-!
# Reusable scratch and local graph preparation

Prepare one parent by scanning its vertices, their incidence buckets,
and their memberships in the previous hierarchy's cut list. Materialize
all endpoints, capacities, labels, and cut rows before clearing the
marks. The returned local data retains no original-index scratch closure.
-/

namespace BlockFlow.Impl.PackedGraph

open BlockFlow.Gen.IncidentPack BlockFlow.Gen Engine BlockFlow.Approx.PackedCuts

variable {n m : ℕ} {V : Type}

/-- Shared scratch, initialized once and reused across all parents. -/
structure Scratch (n : ℕ) where
  marks : Vector Bool n
  ranks : Vector ℕ n
  clear : ∀ v : Fin n, marks[v.val] = false

/-- Initial empty scratch arrays. Stale ranks will be overwritten. -/
def Scratch.empty (n : ℕ) : Scratch n :=
  ⟨Vector.replicate n false, Vector.replicate n 0, by simp⟩

/-- The local graph and indexed rows consumed by its fair calls. -/
structure Data (V : Type) (n m a k l : ℕ) where
  geometry : Materialized V n m a k l
  rowCount : ℕ
  rows : Vector (List (Fin (k + 3))) rowCount

namespace Data

variable {a k l : ℕ} (d : Data V n m a k l)

/-- Semantic family for correctness only; the method reads the row array. -/
def cuts : List (Finset (Fin (k + 3))) := d.rows.toList.map List.toFinset

-- Sketch: Both representations preserve the indexed row count.
theorem cuts_length : d.cuts.length = d.rowCount := by
  simp [cuts]

end Data

variable {G : Digraph n m} {vs : List (Fin n)} {u : ℕ}

/-- Input to the packed-family builder using the current rank table. -/
def localFamily (r : RankedParent vs) (hn : vs.Nodup)
    (members : Fin n → List (Fin u)) : Input n (packedSize vs) u :=
  ⟨vs, r.index hn, members⟩

/-- Materialize the graph and rows while the rank table is available. -/
def prepareRanked (x : Incidence G) (r : RankedParent vs) (hn : vs.Nodup)
    (P : Fin n → ℕ) (c : Fin m → V) (members : Fin n → List (Fin u)) :
    Data V n m vs.length (packedSize vs) (x.retained r).length :=
  let rs := (localFamily r hn members).rows
  ⟨materialize x r hn P c, rs.length, ⟨rs.toArray, by simp⟩⟩

-- Sketch: The actual local row array is formed directly from the
-- sparse family's vertex lists without a finset conversion.
theorem prepareRanked_cuts (x : Incidence G) (r : RankedParent vs) (hn : vs.Nodup)
    (P : Fin n → ℕ) (c : Fin m → V) (members : Fin n → List (Fin u)) :
    (prepareRanked x r hn P c members).cuts = (localFamily r hn members).out := by
  simp [Data.cuts, prepareRanked, Input.out]

/-- Execute preparation and clear exactly the marked vertices.
The output dimensions are local and the scratch remains global. -/
def prepare (x : Incidence G) (scratch : Scratch n) (vs : List (Fin n))
    (hn : vs.Nodup) (P : Fin n → ℕ) (c : Fin m → V) (members : Fin n → List (Fin u)) :
    (Σ l, Data V n m vs.length (packedSize vs) l) × Scratch n :=
  let r := RankedParent.prepare vs hn scratch.marks scratch.clear scratch.ranks
  let d := prepareRanked x r hn P c members
  (⟨(x.retained r).length, d⟩,
    ⟨RowMarks.paint false vs r.marks, r.ranks, r.clear⟩)

end BlockFlow.Impl.PackedGraph

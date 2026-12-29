import BlockFlow.Gen.IncidentPack.Build
import Engine.MethodGather

/-!
# Materialized packed graph arrays

Gather endpoints and capacities through a retained-edge vector in one
local pass. Gather top labels through the active-vertex vector; the
dummy exterior receives label zero. The resulting data contains no
closure over the scratch ranks or marks, so those tables may be reused.
-/

namespace BlockFlow.Gen.IncidentPack

open Engine Finset

variable {n m a k l : ℕ} {V : Type}

/-- Local graph and its two indexed maps back to the original graph.
The first a local positions correspond to the active parent vertices. -/
structure Materialized (V : Type) (n m a k l : ℕ) where
  vertices : Vector (Fin n) a
  edges : Vector (Fin m) l
  tails : Vector (Fin k) l
  heads : Vector (Fin k) l
  top : Vector ℕ k
  capacities : Vector V l

namespace Materialized

variable (d : Materialized V n m a k l)

/-- The solver reads its own compact graph by indexed lookup. -/
def graph : Digraph k l := ⟨Method.readVector d.tails, Method.readVector d.heads⟩

/-- Capacity reads likewise address only the compact edge array. -/
def cap : Fin l → V := Method.readVector d.capacities

/-- The local top weighting has no dependency on original labels. -/
def labels : Fin k → ℕ := Method.readVector d.top

end Materialized

variable {G : Digraph n m} {vs : List (Fin n)}
variable (x : Incidence G) (r : RankedParent vs) (hn : vs.Nodup)

/-- Cache the retained edge enumeration as a random-access table. -/
def edgeVector : Vector (Fin m) (x.retained r).length :=
  ⟨(x.retained r).toArray, by simp⟩

/-- Cache the parent vertex list in the assigned rank order. -/
def vertexVector (vs : List (Fin n)) : Vector (Fin n) vs.length :=
  ⟨vs.toArray, by simp⟩

/-- Gather all fields before releasing the scratch. The edge and vertex
vectors make each subsequent gather a constant-time index lookup. -/
def materialize (P : Fin n → ℕ) (c : Fin m → V) :
    Materialized V n m vs.length (packedSize vs) (x.retained r).length :=
  let ev := edgeVector x r
  let vv := vertexVector vs
  ⟨vv, ev,
    Vector.ofFn (fun i => r.index hn (G.tail ev[i.val])),
    Vector.ofFn (fun i => r.index hn (G.head ev[i.val])),
    Vector.ofFn (fun w => if h : w.val < vs.length then P vv[w.val] else 0),
    Vector.ofFn (fun i => c ev[i.val])⟩

-- Sketch: Vector construction preserves the original list's index order.
theorem edgeVector_read (i : Fin (x.retained r).length) :
    (edgeVector x r)[i.val] = (x.retained r).get i := by
  simp [edgeVector]

-- Sketch: The two endpoint gathers use the same retained edge and
-- packed rank as the mathematical IncidentPack graph.
theorem materialize_graph (P : Fin n → ℕ) (c : Fin m → V) :
    (materialize x r hn P c).graph = (build x r hn).graph := by
  unfold Materialized.graph IncidentPack.graph
  congr 1 <;> funext i <;>
    simp [Method.readVector, materialize, build, edgeVector_read]

-- Sketch: Capacity gathers use exactly the retained original edge IDs.
theorem materialize_cap (P : Fin n → ℕ) (c : Fin m → V) :
    (materialize x r hn P c).cap = (build x r hn).cap c := by
  funext i
  simp [Materialized.cap, Method.readVector, materialize, build, IncidentPack.cap, edgeVector_read]

-- Sketch: Each original parent vertex's stored rank identifies its
-- position in the gather. Outside the packed parent the slot range
-- excludes the dummy, so both label functions return zero.
theorem materialize_labels (P : Fin n → ℕ) (c : Fin m → V) :
    (materialize x r hn P c).labels = (build x r hn).restrict P := by
  let p := build x r hn
  funext w
  by_cases hw : w.val < vs.length
  · let i : Fin vs.length := ⟨w.val, hw⟩
    let v := vs.get i
    have hv : v ∈ vs.toFinset := List.mem_toFinset.mpr (List.get_mem _ _)
    have hi : p.pack v = w := Fin.ext (r.index_get hn i)
    rw [← hi, p.restrict_pack P v hv]
    change Method.readVector (materialize x r hn P c).top (r.index hn v) = P v
    unfold Method.readVector materialize
    rw [Vector.getElem_ofFn]
    have he : (r.index hn v).val = i.val := r.index_get hn i
    simp only [he, i]
    simp [hw, vertexVector, v, i]
  · have hz : w ∉ p.localA := by simpa [p, build, RankedParent.slots] using hw
    rw [IncidentPack.restrict, dif_neg hz]
    simp [Materialized.labels, Method.readVector, materialize, hw]

end BlockFlow.Gen.IncidentPack

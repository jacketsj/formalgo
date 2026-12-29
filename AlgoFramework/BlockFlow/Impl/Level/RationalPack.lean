import BlockFlow.Impl.Level.Driver
import BlockFlow.Spec.RationalData

/-!
# Rational linkage of compact parent preparation

All parent membership, vertices, edges, endpoints, labels, and sparse
row indices are discrete data. Casting only the materialized capacity
array commutes with the actual packed-node preparation. Thus the same
scratch arrays, dependent local dimensions and child lists are used in
both finite and mathematical level programs.
-/

namespace BlockFlow.Gen.IncidentPack

open Engine BlockFlow.Spec

variable {n m a k l : ℕ}

/-- Change only the scalar capacity array of a prepared local graph. -/
def Materialized.toReal (x : Materialized ℚ n m a k l) : Materialized ℝ n m a k l :=
  ⟨x.vertices, x.edges, x.tails, x.heads, x.top, Vector.ofFn fun i => (x.cap i : ℝ)⟩

-- Sketch: The capacity read is the cast of the original indexed read.
theorem Materialized.cap_toReal (x : Materialized ℚ n m a k l) : IndexedRep ScalarRep x.cap x.toReal.cap := by
  intro i; simp [Materialized.toReal, Materialized.cap, Method.readVector, ScalarRep]

-- Sketch: Both graph endpoints and labels are the same arrays.
theorem Materialized.graph_toReal (x : Materialized ℚ n m a k l) : x.toReal.graph = x.graph := rfl

theorem Materialized.labels_toReal (x : Materialized ℚ n m a k l) : x.toReal.labels = x.labels := rfl

-- Sketch: The same retained-edge gather supplies the cast capacities.
theorem materialize_toReal {G : Digraph n m} {vs : List (Fin n)}
    (x : Incidence G) (r : RankedParent vs) (hn : vs.Nodup) (P : Fin n → ℕ) (c : Fin m → ℚ) :
    (materialize x r hn P c).toReal = materialize x r hn P (fun e => (c e : ℝ)) := by
  unfold materialize Materialized.toReal
  congr 1
  ext i hi
  simp [Materialized.cap, Method.readVector]

end BlockFlow.Gen.IncidentPack

namespace BlockFlow.Impl.PackedGraph

open Engine BlockFlow.Spec BlockFlow.Gen.IncidentPack

variable {n m a k l : ℕ}

/-- Pure cast of the local capacities; rows and their dimensions agree. -/
def Data.toReal (d : Data ℚ n m a k l) : Data ℝ n m a k l := ⟨d.geometry.toReal, d.rowCount, d.rows⟩

-- Sketch: Rank preparation uses only discrete data and the scalar
-- cast commutes with the materialized graph gather.
theorem prepareRanked_toReal {G : Digraph n m} {vs : List (Fin n)} {u : ℕ}
    (x : Incidence G) (r : RankedParent vs) (hn : vs.Nodup) (P : Fin n → ℕ)
    (c : Fin m → ℚ) (members : Fin n → List (Fin u)) :
    (prepareRanked x r hn P c members).toReal =
      prepareRanked x r hn P (fun e => (c e : ℝ)) members := by
  unfold prepareRanked Data.toReal
  rw [materialize_toReal]

-- Sketch: Child list computation uses just the original vertex
-- IDs and the identical local split mask.
theorem Data.childLists_toReal (d : Data ℚ n m a k l) (ha : a ≤ k) (left : Fin k → Bool) :
    d.toReal.childLists ha left = d.childLists ha left := rfl

end BlockFlow.Impl.PackedGraph

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph

variable {n m L : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}

/-- The real-valued level input has the same sparse inverse row table. -/
def Input.toReal (x : Input ℚ G cuts L) : Input ℝ G cuts L :=
  ⟨x.inc, x.top, fun e => (x.capacity e : ℝ), x.members, x.indexed, x.overlap, x.cover⟩

-- Sketch: The rank/clear pass depends only on the structural parent.
-- The gathered local capacity vector commutes with casting.
theorem Input.prepare_toReal (x : Input ℚ G cuts L) (vs : List (Fin n))
    (hn : vs.Nodup) (scratch : Scratch n) :
    x.toReal.prepare vs hn scratch =
      (⟨(x.prepare vs hn scratch).1.1, (x.prepare vs hn scratch).1.2.toReal⟩,
        (x.prepare vs hn scratch).2) := by
  unfold Input.toReal Input.prepare PackedGraph.prepare
  rw [prepareRanked_toReal]

end BlockFlow.Impl.Level

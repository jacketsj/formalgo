import BlockFlow.Impl.BuildData
import Engine.Library.Fibers

/-!
# Preparing the static refinement indices

Transpose two records per edge into incidence lists, suppressing
duplicate loop endpoints. Group preimages supply both the member
tables and their stored lengths. The inverse block lookup follows
from a second grouping, including when there are no load coordinates.
-/

namespace BlockFlow.Impl.Layout

open Engine

variable {n m J K : ℕ}

/-- A layout can be shared by every state and every cut response. -/
structure Index (n m J K : ℕ) where
  inc : Vector (List (Fin m)) n
  members : Vector (List (Fin m)) J
  sizes : Vector Nat J
  inverse : Vector (Fin J) K

/-- Three sparse scatters and one group-size pass. -/
def build (tail head : Fin m → Fin n) (group : Fin m → Fin J)
    (block : Fin J → Fin K) (hb : Function.Surjective block) : Index n m J K :=
  let gs := Fibers.rows group
  ⟨Buckets.transpose (fun e => [tail e, head e]), gs, gs.map List.length, Fibers.inverse block hb⟩

variable (tail head : Fin m → Fin n) (group : Fin m → Fin J)
    (block : Fin J → Fin K) (hb : Function.Surjective block)

-- Sketch: Each vertex occurs at most once in a transposed row per edge,
-- because both endpoints were in the same source row.
theorem incidence (v : Fin n) (e : Fin m) :
    e ∈ Buckets.row (build tail head group block hb).inc v ↔ tail e = v ∨ head e = v := by
  simp only [build, Buckets.row_transpose, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  exact or_congr eq_comm eq_comm

-- Sketch: Transposition selects from a duplicate-free range.
theorem incidence_nodup (v : Fin n) :
    (Buckets.row (build tail head group block hb).inc v).Nodup := by
  rw [build]
  simp only [Buckets.row_transpose]
  exact (List.nodup_finRange _).filter _

-- Sketch: Row lengths count the original group fibers.
theorem sizes (j : Fin J) :
    Method.readVector (build tail head group block hb).sizes j =
      (Finset.univ.filter fun e => group e = j).card := by
  simp only [build, Method.readVector, Vector.getElem_map]
  exact Fibers.length group j

-- Sketch: The incidence, membership and inverse scatters receive
-- two, one and one keys per source position, respectively.
theorem payload :
    let t := build tail head group block hb
    Buckets.size t.inc ≤ 2 * m ∧ Buckets.size t.members ≤ m ∧
      Buckets.size (Fibers.rows block) ≤ J := by
  refine ⟨?_, Fibers.size_le group, Fibers.size_le block⟩
  apply (Buckets.size_transpose_le (fun e => [tail e, head e])).trans
  simp [Nat.mul_comm]

end BlockFlow.Impl.Layout

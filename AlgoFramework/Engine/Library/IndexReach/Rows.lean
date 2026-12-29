import Engine.Library.IndexReach.Basic
import Engine.Library.Frontier

/-!
# Abstract adjacency underlying the pointer representation

For a vertex u, its outgoing edge identifiers appear in decreasing
index order. The abstract rows serve only to invoke the verified
frontier traversal. The implementation builds no filtered copies.
-/

namespace Engine.Library.IndexReach.Network

open Engine.Library.Frontier Finset

variable (g : Network)

/-- Conceptual adjacency row after k input positions. -/
def outgoing (k u : Nat) : List Nat :=
  (List.range k).reverse.filter fun i => decide (g.tail i = u)

/-- All outgoing rows in vertex order. -/
def rows : Rows Nat := List.ofFn fun u : Fin g.n => g.outgoing g.m u.val

-- Sketch: Remove the final edge before reversing the prefix.
theorem outgoing_succ (k u : Nat) :
    g.outgoing (k+1) u =
      if g.tail k = u then k :: g.outgoing k u else g.outgoing k u := by
  simp [outgoing, List.range_succ, List.filter_cons]

-- Sketch: Reversal preserves membership of the filtered prefix.
theorem mem_outgoing (k u i : Nat) :
    i ∈ g.outgoing k u ↔ i < k ∧ g.tail i = u := by
  simp [outgoing]

-- Sketch: There is one row at each vertex.
theorem rows_length : g.rows.length = g.n := by simp [rows]

-- Sketch: Lookup of a bounded vertex reduces to evaluation at that vertex.
theorem row_eq (u : Nat) (h : u < g.n) :
    row g.rows u = g.outgoing g.m u := by
  simp [row, rows, h]

-- Sketch: Every member is an original edge. Use the endpoint bound.
theorem bounded (h : g.Valid) : Bounded g.rows g.dest := by
  intro u hu i hi
  rw [g.rows_length] at hu ⊢
  rw [g.row_eq u hu, g.mem_outgoing] at hi
  exact h.dest i hi.1

-- Sketch: A new edge extends precisely the row indexed by its tail.
theorem outgoing_total (h : g.Valid) (k : Nat) (hk : k ≤ g.m) :
    (∑ u : Fin g.n, (g.outgoing k u.val).length) = k := by
  induction k with
  | zero => simp [outgoing]
  | succ k ih =>
    let v : Fin g.n := ⟨g.tail k, h.tail k hk⟩
    have he (u : Fin g.n) : (g.outgoing (k+1) u.val).length =
        (g.outgoing k u.val).length + if v = u then 1 else 0 := by
      rw [outgoing_succ]
      have heq : g.tail k = u.val ↔ v = u :=
        ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
      by_cases hv : v = u <;> simp [heq, hv]
    simp_rw [he]
    rw [sum_add_distrib, ih (by omega)]
    simp

-- Sketch: The schedule charges one pop per vertex and one step
-- per record. Reindex the list sum by its bounded positions.
theorem time_eq (h : g.Valid) : time g.rows = g.ticks := by
  rw [time, rows_length, ticks, List.length_flatten, rows, List.ofFn_eq_map, List.map_map,
    ← List.sum_toFinset _ (List.nodup_finRange g.n)]
  simp only [Function.comp_apply]
  rw [show (List.finRange g.n).toFinset = univ by ext; simp]
  rw [g.outgoing_total h _ le_rfl]

end Engine.Library.IndexReach.Network

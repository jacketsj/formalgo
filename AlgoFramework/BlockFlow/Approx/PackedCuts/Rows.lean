import BlockFlow.Approx.PackedCuts.Overlap
import BlockFlow.Approx.PackedCuts.Singles

/-!
# Output rows and exact storage of the packed family

The executable result is the list of vertex lists. Finsets are a
logical projection. Their cardinalities agree with represented lengths
because each row is duplicate-free.
-/

namespace BlockFlow.Approx.PackedCuts

open BlockFlow.Gen.CutCoords Engine.Library

variable {n k u L : ℕ}

def Input.rows (x : Input n k u) := x.base ++ x.singles

def Input.out (x : Input n k u) := x.rows.map List.toFinset

-- Sketch: Split the sum at index zero and renumber the suffix.
theorem cards_eq_lengths {rs : List (List (Fin u))} (hd : ∀ r ∈ rs, r.Nodup) :
    (∑ i, ((rs.map List.toFinset).get i).card) = (rs.map List.length).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons]
    erw [Fin.sum_univ_succ (n := (rs.map List.toFinset).length)
      (fun i => ((r.toFinset :: rs.map List.toFinset).get i).card),
      List.get_cons_zero, List.toFinset_card_of_nodup (hd r List.mem_cons_self)]
    congr 1
    exact ih (fun q hq => hd q (List.mem_cons_of_mem _ hq))

-- Sketch: Every nonempty row contributes at least one entry.
theorem length_le_cards {cs : List (Finset (Fin u))} (hn : ∀ c ∈ cs, c.Nonempty) :
    cs.length ≤ ∑ i, (cs.get i).card := by
  calc
    cs.length = ∑ _ : Fin cs.length, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (Finset.card_pos.mpr (hn _ (cs.get_mem i)))

variable {cuts : List (Finset (Fin n))} {A : Finset (Fin n)} {localA : Finset (Fin k)}
    {x : Input n k cuts.length}

namespace Ready

variable (h : Ready cuts A localA L x)
include h

-- Sketch: Base rows are unique by input records, supplementary rows by construction.
theorem rows_nodup (r) (hr : r ∈ x.rows) : r.Nodup := by
  rcases List.mem_append.mp hr with hb | hs
  · exact h.base_nodup hb
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
    simp

-- Sketch: One cell per restricted membership plus one per extra label.
theorem storage : (x.rows.map List.length).sum ≤ L * A.card + 4 := by
  rw [Input.rows, List.map_append, List.sum_append, Input.base_size, Input.singles_size]
  exact Nat.add_le_add h.entries_length h.extra_length

-- Sketch: The vertex count of the semantic family equals its storage.
theorem total : (∑ i, (x.out.get i).card) ≤ L * A.card + 4 :=
  (cards_eq_lengths h.rows_nodup).trans_le h.storage

end Ready


end BlockFlow.Approx.PackedCuts

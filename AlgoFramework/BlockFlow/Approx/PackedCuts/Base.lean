import BlockFlow.Approx.PackedCuts.Events

/-!
# Restricted base rows

Only original cut IDs that touch the parent produce a row. The
membership correspondence operates on positions, allowing equal
cuts to have distinct source IDs.
-/

namespace BlockFlow.Approx.PackedCuts

open BlockFlow.Gen.CutCoords Engine.Library

variable {n k u L : ℕ}

def Input.base (x : Input n k u) := (GroupRuns.group x.entries).map Prod.snd

variable {cuts : List (Finset (Fin n))} {A : Finset (Fin n)} {localA : Finset (Fin k)}
    {x : Input n k cuts.length}

namespace Ready

variable (h : Ready cuts A localA L x)
include h

-- Sketch: Lookup expands exactly the records bearing this key.
theorem row {r} (hr : r ∈ GroupRuns.group x.entries) :
    r.2.toFinset = lift A x.pack (cuts.get r.1) := by
  ext w
  rw [List.mem_toFinset, GroupRuns.row_iff hr, h.entry]

-- Sketch: Unpack the indexed group and use uniqueness of input pairs.
theorem base_nodup {vs} (hv : vs ∈ x.base) : vs.Nodup := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
  exact GroupRuns.nodup h.entries_nodup hr

-- Sketch: Every group is nonempty. Conversely any witness of a
-- nonempty restriction occurs in a grouped record.
theorem base_mem (D : Finset (Fin (k + 3))) :
    D ∈ x.base.map List.toFinset ↔ D.Nonempty ∧ ∃ C ∈ cuts, lift A x.pack C = D := by
  rw [Input.base, List.map_map, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (GroupRuns.runs_nonempty _ r hr)
    exact ⟨⟨w, List.mem_toFinset.mpr hw⟩, _, cuts.get_mem r.1, (h.row hr).symm⟩
  · rintro ⟨⟨w, hw⟩, C, hc, rfl⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    obtain ⟨r, hr, he, _⟩ := GroupRuns.mem_iff.mp ((h.entry i w).mpr hw)
    exact ⟨r, hr, (h.row hr).trans (by rw [he])⟩

end Ready

-- Sketch: Grouping preserves the total row length.
theorem Input.base_size (y : Input n k u) : (y.base.map List.length).sum = y.entries.length := by
  rw [Input.base, List.map_map]
  exact GroupRuns.total _


end BlockFlow.Approx.PackedCuts

import BlockFlow.Approx.PackedCuts.Extra

/-!
# Local enumeration of the supplementary rows

Relate the three terminals and the exterior label to the abstract
auxiliary family, including the case when there is no exterior.
-/

namespace BlockFlow.Approx.PackedCuts

open BlockFlow.Gen.CutCoords Engine.Library

variable {n k u L : ℕ}

def Input.singles (x : Input n k u) := x.extra.map fun w => [w]

-- Sketch: The representation stores one node per supplementary row.
theorem Input.singles_size (y : Input n k u) :
    (y.singles.map List.length).sum = y.extra.length := by
  simp [Input.singles, Function.comp_def]

variable {cuts : List (Finset (Fin n))} {A : Finset (Fin n)} {localA : Finset (Fin k)}
    {x : Input n k cuts.length}

namespace Ready

variable (h : Ready cuts A localA L x)
include h

-- Sketch: The local sweep contributes precisely the exterior part,
-- and finRange 3 contributes all three terminals.
theorem singles_mem (D : Finset (Fin (k + 3))) :
    D ∈ x.singles.map List.toFinset ↔ D ∈ auxSingletons localA := by
  simp only [Input.singles, Input.extra, List.map_append, List.map_map, Function.comp_apply,
    List.mem_append, List.mem_map,
    auxSingletons, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_finRange, h.outer_mem]
  constructor
  · rintro (h | ⟨j, rfl⟩)
    · exact Or.inr h
    · left
      fin_cases j <;> simp
  · rintro ((rfl | rfl | rfl) | h)
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inr ⟨2, rfl⟩
    · exact Or.inl h

-- Sketch: Extra labels are distinct. A label can occur only in its own singleton.
theorem singles_overlap : Overlap (x.singles.map List.toFinset) 1 := by
  apply overlap_of_cover _ (fun u => {{u}})
  · intro u
    simp
  · intro u D hD hu
    obtain ⟨v, rfl⟩ := auxSingletons_singleton localA D ((h.singles_mem _).mp hD)
    simp [Finset.mem_singleton.mp hu]
  · rw [Input.singles, List.map_map]
    apply x.extra_nodup.map
    intro a b he
    simpa using he

end Ready


end BlockFlow.Approx.PackedCuts

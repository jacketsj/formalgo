import BlockFlow.Approx.PackedCuts.Rows

/-!
# Correctness of the packed family builder

The overlap bound and the membership budget account for repeated
source rows. The three new terminals and the exterior all have
singleton coverage independent of the original family.
-/

namespace BlockFlow.Approx.PackedCuts

open BlockFlow.Gen.CutCoords Engine.Library

variable {n k u L : ℕ}

variable {cuts : List (Finset (Fin n))} {A : Finset (Fin n)} {localA : Finset (Fin k)}
    {x : Input n k cuts.length}

namespace Ready

variable (h : Ready cuts A localA L x)
include h

-- Sketch: Split at the boundary between restricted and supplementary rows.
theorem mem (D : Finset (Fin (k + 3))) :
    D ∈ x.out ↔ D.Nonempty ∧
      ((∃ C ∈ cuts, lift A x.pack C = D) ∨ D ∈ auxSingletons localA) := by
  rw [Input.out, Input.rows, List.map_append, List.mem_append, h.base_mem, h.singles_mem]
  have hs : D ∈ auxSingletons localA → D.Nonempty := by
    intro hd
    obtain ⟨_, rfl⟩ := auxSingletons_singleton _ _ hd
    exact Finset.singleton_nonempty _
  constructor
  · rintro (⟨hn, hb⟩ | he)
    · exact ⟨hn, Or.inl hb⟩
    · exact ⟨hs he, Or.inr he⟩
  · rintro ⟨hn, hb | he⟩
    · exact Or.inl ⟨hn, hb⟩
    · exact Or.inr he

-- Sketch: Lift a covered preimage inside the parent. The other
-- labels are exactly the three terminals and the exterior.
theorem singleton (w : Fin (k + 3)) : {w} ∈ x.out := by
  refine (h.mem _).mpr ⟨Finset.singleton_nonempty _, ?_⟩
  refine Fin.addCases (motive := fun v =>
    (∃ C ∈ cuts, lift A x.pack C = {v}) ∨ {v} ∈ auxSingletons localA) ?_ ?_ w
  · intro v
    by_cases hv : v ∈ localA
    · obtain ⟨z, hz, rfl⟩ := h.covers v hv
      exact Or.inl ⟨_, h.cover z, by simp [lift, hz]⟩
    · exact Or.inr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩))
  · intro i
    apply Or.inr
    apply Finset.mem_union_left
    fin_cases i <;> simp

-- Sketch: Combine the two overlap estimates and the exact storage calculation.
theorem valid : Valid cuts A x.pack localA L x.out := by
  have hn : ∀ D ∈ x.out, D.Nonempty := fun D hd => ((h.mem D).mp hd).1
  refine ⟨h.mem, ?_, h.singleton, hn, h.total, (length_le_cards hn).trans h.total⟩
  rw [Input.out, Input.rows, List.map_append]
  exact h.base_overlap.append h.singles_overlap

end Ready


end BlockFlow.Approx.PackedCuts

import BlockFlow.Approx.PackedCuts.Base

/-!
# Multiplicity bound for the local restriction

Selected rows containing a given packed vertex have distinct original
cut IDs. When any such row exists, all its peers come from the same
original vertex, whose inverse membership list bounds their number.
-/

namespace BlockFlow.Approx.PackedCuts

open BlockFlow.Gen.CutCoords Engine.Library

variable {n k u L : ℕ}

/-- Keys of all rows containing w, used only to count occurrences. -/
def hitKeys (y : Input n k u) (w : Fin (k + 3)) :=
  ((GroupRuns.group y.entries).filter (fun r => decide (w ∈ r.2.toFinset))).map Prod.fst

-- Sketch: Filtering preserves the distinctness of the group keys.
theorem hitKeys_nodup (y : Input n k u) (w : Fin (k + 3)) : (hitKeys y w).Nodup :=
  (GroupRuns.keys y.entries).sublist (List.filter_sublist.map _)

-- Sketch: Project the exact record membership equivalence.
theorem hitKeys_mem {y : Input n k u} (i : Fin u) (w : Fin (k + 3)) :
    i ∈ hitKeys y w ↔ (i,w) ∈ y.entries := by
  simp only [hitKeys, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_toFinset,
    GroupRuns.mem_iff]
  constructor
  · rintro ⟨r, ⟨hr, hw⟩, he⟩
    exact ⟨_, hr, he, hw⟩
  · rintro ⟨r, hr, he, hw⟩
    exact ⟨_, ⟨hr, hw⟩, he⟩

variable {cuts : List (Finset (Fin n))} {A : Finset (Fin n)} {localA : Finset (Fin k)}
    {x : Input n k cuts.length}

namespace Ready

variable (h : Ready cuts A localA L x)
include h

-- Sketch: Packed equality identifies the unique active preimage.
theorem hits_le (w : Fin (k + 3)) : (hitKeys x w).length ≤ L := by
  rw [← List.toFinset_card_of_nodup (hitKeys_nodup x w)]
  by_cases he : ∃ v ∈ A, Fin.castAdd 3 (x.pack v) = w
  · obtain ⟨v, hv, rfl⟩ := he
    refine le_trans (Finset.card_le_card ?_) (h.overlap v)
    intro i hi
    rw [List.mem_toFinset, hitKeys_mem, h.entry] at hi
    have hm : x.pack v ∈ ((cuts.get i ∩ A).image x.pack) := by
      simpa [lift] using hi
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hm
    obtain ⟨hc, ha⟩ := Finset.mem_inter.mp hz
    have hzv : z = v := h.injective ha hv he
    subst z
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  · suffices ht : (hitKeys x w).toFinset = ∅ by simp [ht]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    rw [List.mem_toFinset, hitKeys_mem, h.entry] at hi
    obtain ⟨_, hm, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
    exact he ⟨v, (Finset.mem_inter.mp hv).2, rfl⟩

-- Sketch: Counting hit keys counts the selected base rows.
theorem base_overlap : Overlap (x.base.map List.toFinset) L := by
  intro w
  rw [positions_eq_countP _ (fun D => w ∈ D), List.countP_map, Input.base, List.countP_map]
  have hb := h.hits_le w
  rw [hitKeys, List.length_map, ← List.countP_eq_length_filter] at hb
  exact hb

end Ready


end BlockFlow.Approx.PackedCuts

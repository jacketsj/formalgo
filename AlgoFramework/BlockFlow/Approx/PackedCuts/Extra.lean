import BlockFlow.Approx.PackedCuts.Events
import Engine.Library.RowMarks

/-!
# Auxiliary singletons in packed numbering

Mark active packed indices, sweep the local range for the possible
exterior vertex, then append the three terminal indices.
-/

namespace BlockFlow.Approx.PackedCuts

open BlockFlow.Gen.CutCoords Engine.Library

variable {n k u L : ℕ}

def Input.outer (x : Input n k u) :=
  let flags := Engine.RowMarks.paint true (x.active.map x.pack) (Vector.replicate k false)
  (List.finRange k).filter fun w => !flags[w.val]

def Input.extra (x : Input n k u) :=
  (x.outer.map (Fin.castAdd 3)) ++ ((List.finRange 3).map (Fin.natAdd k))

-- Sketch: Filtering does not introduce repeated indices.
theorem Input.outer_nodup (y : Input n k u) : y.outer.Nodup :=
  (List.nodup_finRange _).sublist List.filter_sublist

-- Sketch: Both embeddings are injective with disjoint ranges.
theorem Input.extra_nodup (y : Input n k u) : y.extra.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨y.outer_nodup.map (by intro i j e; exact Fin.ext (congrArg (@Fin.val (k+3)) e)),
    (List.nodup_finRange _).map (by intro i j e; simpa using e), ?_⟩
  intro w hw z ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
  intro he
  have hv := congrArg Fin.val he
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
  omega

variable {cuts : List (Finset (Fin n))} {A : Finset (Fin n)} {localA : Finset (Fin k)}
    {x : Input n k cuts.length}

namespace Ready

variable (h : Ready cuts A localA L x)
include h

-- Sketch: Each local parent point has an active source and vice versa.
theorem packed : (x.active.map x.pack).toFinset = localA := by
  ext w
  simp only [List.mem_toFinset, List.mem_map, h.active]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (h.inside v).mp hv
  · exact h.covers w

-- Sketch: Read the painted flag and complement it.
theorem outer_mem (w : Fin k) : w ∈ x.outer ↔ w ∉ localA := by
  rw [← h.packed]
  simp [Input.outer, Engine.RowMarks.get_paint]

-- Sketch: The local parent preserves cardinality. There is at most
-- one more vertex before the terminal extension.
theorem extra_length : x.extra.length ≤ 4 := by
  have he : x.outer.toFinset = Finset.univ \ localA := by
    ext w
    simp [h.outer_mem]
  have hc : localA.card = A.card := by
    have him : localA = A.image x.pack := by
      ext w
      rw [← h.packed, List.mem_toFinset, List.mem_map, Finset.mem_image]
      simp only [h.active]
    rw [him]
    exact Finset.card_image_of_injOn h.injective
  rw [Input.extra, List.length_append, List.length_map, List.length_map,
    List.length_finRange, ← List.toFinset_card_of_nodup x.outer_nodup, he,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), hc, Finset.card_univ,
    Fintype.card_fin]
  have := h.small
  omega

end Ready


end BlockFlow.Approx.PackedCuts

import BlockFlow.MaxFlow.Pack.Keys
import Engine.Library.Compression.Canonical

/-!
# Matching the canonical active numbering

The order-preserving equivalence in the mathematical normalization
is fixed. Rank assignment on the actual edge table recovers precisely
this equivalence and its inverse.
-/

namespace BlockFlow.MaxFlow.Pack

open Check Engine.Library

variable (P : Input)

/-- Original public label at each dense index. -/
noncomputable def label (i : Fin P.activeVertices.card) :=
  (P.numbering.symm i).val.val

-- Sketch: The inverse of the numbering is the increasing enumeration.
theorem label_mono : StrictMono (label P) := by
  intro i j h
  exact (P.activeVertices.orderIsoOfFin rfl).strictMono h

-- Sketch: Numbering followed by decoding is the identity on active labels.
theorem label_numbering (v : P.activeVertices) : label P (P.numbering v) = v.val.val := by
  rw [label, Equiv.symm_apply_apply]

-- Sketch: Every virtual key is a finite label in the public graph.
theorem key_bound (i : Nat) (hi : i < len (graph P)) :
    key (graph P) i ≤ bound (graph P) := by
  obtain ⟨v, hv⟩ := key_active P i hi
  rw [hv]
  exact v.val.isLt.le

-- Sketch: Use the two directions of the active-key characterization.
theorem key_image (a : Nat) :
    (∃ i < len (graph P), key (graph P) i = a) ↔ ∃ j, label P j = a := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨v, hv⟩ := key_active P i hi
    exact ⟨P.numbering v, (label_numbering P v).trans hv.symm⟩
  · rintro ⟨j, rfl⟩
    exact active_key P (P.numbering.symm j)

-- Sketch: Instantiate the compression theorem with the public inverse.
theorem dictionary :
    (table (graph P)).1 = Radix.padded (2 * P.m + 2) (List.ofFn (label P)) := by
  have h := (Compression.canonical len bound key (graph P)
    (key_bound P) (label_mono P) (key_image P)).1
  rw [len, count_graph] at h
  exact h

-- Sketch: Read the rank at a known occurrence of any active label.
theorem rank_eq {i : Nat} (hi : i < 2 * P.m + 2) (v : P.activeVertices)
    (hv : key (graph P) i = v.val.val) :
    (table (graph P)).2.getD i 0 = (P.numbering v).val := by
  have h := (Compression.canonical len bound key (graph P)
    (key_bound P) (label_mono P) (key_image P)).2
  exact h i (by rw [len, count_graph]; exact hi) (P.numbering v)
    (hv.trans (label_numbering P v).symm)

end BlockFlow.MaxFlow.Pack

import BlockFlow.Impl.PackedGraph.Correct

/-!
# Returning a packed cut to the recursion lists

A split scans only the active positions in the compact vertex array.
It maps each partition list back to its original vertex ID. This
prepares the next parent lists without a full-domain inverse image or
a dense original membership table.
-/

namespace BlockFlow.Impl.PackedGraph

open BlockFlow.Gen Finset

variable {n m a k l L : ℕ} {G : Digraph n m} {A : Finset (Fin n)}
variable {V : Type} {d : Data V n m a k l} {P : Fin n → ℕ}
variable {c : Fin m → V} {cuts : List (Finset (Fin n))} {p : IncidentPack G A k l}

/-- Read the original vertex ID at one active local position. -/
def Data.vertex (d : Data V n m a k l) (i : Fin a) : Fin n :=
  d.geometry.vertices[i.val]

/-- Partition the active local positions by the returned cut bit. -/
def Data.childLists (d : Data V n m a k l) (ha : a ≤ k) (left : Fin k → Bool) :
    List (Fin n) × List (Fin n) :=
  let lr := (List.finRange a).partition (fun i => left (Fin.castLE ha i))
  (lr.1.map d.vertex, lr.2.map d.vertex)

namespace Rep

variable (h : Rep p d P c cuts L)
include h

-- Sketch: Every active local index has an original vertex, and every
-- original parent vertex maps to one active local slot. The inverse
-- table identifies precisely that vertex by injectivity on the parent.
theorem vertex_covers (v : Fin n) (hv : v ∈ A) :
    ∃ i : Fin a, d.vertex i = v := by
  have hi := (h.local_slots (p.pack v)).mp ((p.inside v).mp hv)
  let i : Fin a := ⟨(p.pack v).val, hi⟩
  have hrow := h.vertices i
  have he : p.pack (d.vertex i) = p.pack v := Fin.ext hrow.2
  exact ⟨i, p.injective_inside hrow.1 hv he⟩

-- Sketch: Each read is in the parent and the stored rank equality
-- makes equal original vertex IDs identify equal local positions.
theorem vertex_injective : Function.Injective d.vertex := by
  intro i j he
  have hi := (h.vertices i).2
  have hj := (h.vertices j).2
  change (p.pack (d.vertex i)).val = i.val at hi
  change (p.pack (d.vertex j)).val = j.val at hj
  exact Fin.ext (hi.symm.trans ((congrArg (fun v => (p.pack v).val) he).trans hj))

-- Sketch: The explicit inverse positions of all local parent slots
-- have distinct indices, and their cardinality is a.
theorem active_le : a ≤ k := by
  by_contra! hk
  let i : Fin a := ⟨k, hk⟩
  have hi := (h.vertices i).2
  have hj := (p.pack d.geometry.vertices[i.val]).isLt
  change (p.pack d.geometry.vertices[i.val]).val = k at hi
  omega

-- Sketch: The partition outputs are filters of a duplicate-free
-- enumeration of active indices, and inverse lookup is injective.
theorem childLists_nodup (ha : a ≤ k) (left : Fin k → Bool) :
    (d.childLists ha left).1.Nodup ∧ (d.childLists ha left).2.Nodup := by
  unfold Data.childLists
  rw [List.partition_eq_filter_filter]
  exact ⟨((List.nodup_finRange a).filter _).map h.vertex_injective,
    ((List.nodup_finRange a).filter _).map h.vertex_injective⟩

-- Sketch: The local bit at an active position is exactly the bit of
-- its original vertex's packed index; coverage handles the reverse
-- inclusion. The same scan covers the complement.
theorem childLists_sets (ha : a ≤ k) (left : Fin k → Bool) (U : Finset (Fin k))
    (hbit : ∀ w, left w = decide (w ∈ U)) :
    (d.childLists ha left).1.toFinset = p.liftSet U ∧
      (d.childLists ha left).2.toFinset = A \ p.liftSet U := by
  have hidx (i : Fin a) : Fin.castLE ha i = p.pack (d.vertex i) :=
    Fin.ext (h.vertices i).2.symm
  unfold Data.childLists
  rw [List.partition_eq_filter_filter]
  constructor
  · ext v
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, hbit, decide_eq_true_eq, IncidentPack.liftSet, mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(h.vertices i).1, ?_⟩
      rwa [← hidx i]
    · intro hv
      obtain ⟨i, rfl⟩ := h.vertex_covers v hv.1
      exact ⟨i, by rw [hidx]; exact hv.2, rfl⟩
  · ext v
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, hbit, Function.comp_apply, Bool.not_eq_true', decide_eq_false_iff_not,
      IncidentPack.liftSet, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(h.vertices i).1, fun hv => hi (hidx i ▸ hv.2)⟩
    · intro hv
      obtain ⟨i, rfl⟩ := h.vertex_covers v hv.1
      exact ⟨i, fun he => hv.2 ⟨hv.1, hidx i ▸ he⟩, rfl⟩

end Rep

-- Sketch: A partition preserves total list length; the inverse
-- lookup maps both sublists without changing their lengths.
theorem Data.childLists_length (d : Data V n m a k l) (ha : a ≤ k) (left : Fin k → Bool) :
    (d.childLists ha left).1.length + (d.childLists ha left).2.length = a := by
  unfold Data.childLists
  simp only [List.length_map]
  rw [List.partition_eq_filter_filter]
  simpa [Function.comp_def] using (List.length_eq_length_filter_add (l := List.finRange a) (fun i : Fin a => left (Fin.castLE ha i))).symm

end BlockFlow.Impl.PackedGraph

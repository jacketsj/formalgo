import BlockFlow.Gen.IncidentPack.Edges

/-!
# Constructing the packed parent indices

Active vertices occupy the consecutive ranks assigned by the scratch
table. There is one extra index exactly when the parent is a proper
subset of the original graph. All exterior vertices map to it. The
retained list indexes exactly the original incident edges.
-/

namespace BlockFlow.Gen.IncidentPack

open Finset Engine

variable {n m : ℕ} {G : Digraph n m} {vs : List (Fin n)}

/-- The number of compact vertices. A proper parent has a dummy exterior. -/
def packedSize (vs : List (Fin n)) : ℕ := min n (vs.length + 1)

-- Sketch: The list gives a subset of the whole original vertex set.
theorem length_le (hn : vs.Nodup) : vs.length ≤ n := by
  simpa [List.toFinset_card_of_nodup hn] using card_le_univ vs.toFinset

-- Sketch: If a vertex is absent, the parent has strictly smaller
-- cardinality than the full original vertex set.
theorem length_lt (hn : vs.Nodup) {v : Fin n} (hv : v ∉ vs) : vs.length < n := by
  have h : vs.toFinset.card < (univ : Finset (Fin n)).card := by
    apply card_lt_card
    apply ssubset_of_subset_of_ne (subset_univ _)
    intro he
    exact hv (List.mem_toFinset.mp (he.symm ▸ mem_univ v))
  simpa [List.toFinset_card_of_nodup hn] using h

-- Sketch: Every original parent rank is smaller than the compact size.
theorem packedSize_ge (hn : vs.Nodup) : vs.length ≤ packedSize vs :=
  le_min (length_le hn) (by omega)

namespace RankedParent

variable (r : RankedParent vs) (hn : vs.Nodup)

/-- Lookup the compact index by the scratch mark and stored rank. -/
def index (v : Fin n) : Fin (packedSize vs) :=
  if h : r.marks[v.val] = true then
    ⟨r.ranks[v.val], (r.rank_lt v h).trans_le (packedSize_ge hn)⟩
  else
    ⟨vs.length, lt_min (length_lt hn (by simpa [r.marked] using h)) (by omega)⟩

/-- Active compact indices are exactly the consecutive original ranks. -/
def slots : Finset (Fin (packedSize vs)) := univ.filter fun i => i.val < vs.length

-- Sketch: The list position's vertex is marked and has its position rank.
theorem index_get (i : Fin vs.length) : (r.index hn (vs.get i)).val = i.val := by
  have hm : r.marks[(vs.get i).val] = true := by
    rw [r.marked]
    exact decide_eq_true (List.get_mem _ _)
  rw [index, dif_pos hm]
  exact r.ranked i

-- Sketch: Membership follows from the stored mark; outside vertices
-- get the dummy index, equal to the list length.
theorem inside (v : Fin n) : v ∈ vs.toFinset ↔ r.index hn v ∈ slots (vs := vs) := by
  simp only [List.mem_toFinset, slots, mem_filter, mem_univ, true_and]
  by_cases hv : v ∈ vs
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    rw [r.index_get hn]
    exact ⟨fun _ => i.isLt, fun _ => List.get_mem _ _⟩
  · have hm : r.marks[v.val] ≠ true := by simp [r.marked, hv]
    simp [hv, index, hm]

-- Sketch: Equal packed ranks on active vertices identify equal list
-- positions, hence equal original vertices.
theorem injective_inside : Set.InjOn (r.index hn) ↑vs.toFinset := by
  intro v hv w hw he
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hw)
  have hv := congrArg Fin.val he
  rw [r.index_get hn, r.index_get hn] at hv
  exact congrArg vs.get (Fin.ext hv)

-- Sketch: Every active packed rank gives the corresponding vertex
-- directly from the supplied list.
theorem covers (i : Fin (packedSize vs)) (hi : i ∈ slots (vs := vs)) :
    ∃ v ∈ vs.toFinset, r.index hn v = i := by
  have hpos : i.val < vs.length := by simpa [slots] using hi
  let j : Fin vs.length := ⟨i.val, hpos⟩
  exact ⟨vs.get j, List.mem_toFinset.mpr (List.get_mem _ _), Fin.ext (r.index_get hn j)⟩

end RankedParent

/-- Assemble the compact graph contract from the local rank and incidence scans. -/
def build (x : Incidence G) (r : RankedParent vs) (hn : vs.Nodup) :
    IncidentPack G vs.toFinset (packedSize vs) (x.retained r).length where
  pack := r.index hn
  localA := RankedParent.slots
  inside := r.inside hn
  injective_inside := r.injective_inside hn
  covers := r.covers hn
  edge := ⟨(x.retained r).get, List.nodup_iff_injective_get.mp (x.retained_nodup r hn)⟩
  edge_mem := fun e => by
    rw [← x.mem_retained r e]
    exact List.mem_iff_get.symm
  vertex_le := min_le_left _ _
  vertex_local := by
    rw [List.toFinset_card_of_nodup hn]
    exact min_le_right _ _

end BlockFlow.Gen.IncidentPack

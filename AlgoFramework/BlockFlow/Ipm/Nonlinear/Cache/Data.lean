import BlockFlow.Impl.SolverData

/-!
# Sparse saddle-system data for arbitrary load blocks

Paper §§4–5. The numerical state uses actual sparse row lists, a
list of members of every primal block, and the deduplicated price
neighbors of that block. Columns retain their block adjacency for
the second-level sampler and initialization. No scalar-block
bijection is required.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open BlockFlow.Rbcd SaddleSystem Finset

/-- Each row stores only indices and their scalar coefficients. -/
abbrev Entries (V : Type) (ι : Type) := List (ι × V)

/-- The static sparse arrays used by the incremental solver. -/
structure Data (V : Type) (N p q : ℕ) where
  members : Fin q → List (Fin N)
  rows : Fin N → Entries V (Fin p)
  neighbors : Fin q → Entries V (Fin p)
  columns : Fin p → Entries V (Fin q)
  colTotal : Fin p → V
  g : Fin p → V
  F0 : Fin q → V
  lo : Fin N → V
  mu : V

/-- The sparse support of a single row or aggregate block row.
Keys occur exactly once, and every stored coefficient is nonzero. -/
structure EntriesRep {ι : Type} [Fintype ι] [DecidableEq ι]
    (es : Entries ℝ ι) (f : ι → ℝ) : Prop where
  nodup : (es.map Prod.fst).Nodup
  keys : ∀ j, j ∈ es.map Prod.fst ↔ f j ≠ 0
  value : ∀ e ∈ es, e.2 = f e.1

/-- The static arrays faithfully encode all nonzero coefficients,
including aggregate magnitudes m_ij for groups of coordinates. -/
structure Data.Rep (S : SaddleSystem) (d : Data ℝ S.N S.p S.q) : Prop where
  members_nodup : ∀ i, (d.members i).Nodup
  members_keys : ∀ i c, c ∈ d.members i ↔ S.blk c = i
  rows : ∀ c, EntriesRep (d.rows c) (S.M c)
  neighbors : ∀ i, EntriesRep (d.neighbors i) (S.mBlock i)
  columns : ∀ j, EntriesRep (d.columns j) (fun i => S.mBlock i j)
  colTotal : ∀ j, d.colTotal j = S.colTotal j
  g : ∀ j, d.g j = S.g j
  F0 : ∀ i, d.F0 i = ∑ c with S.blk c = i, |S.F 0 c|
  lo : ∀ c, d.lo c = S.lo c
  mu : d.mu = S.mu

-- Sketch: Uniqueness and coverage identify the member list with the
-- finite set defining the block dimension.
theorem Data.Rep.members_length {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (h : d.Rep S) (i : Fin S.q) : (d.members i).length = S.blockDim i := by
  classical
  have he : (d.members i).toFinset = univ.filter (fun c => S.blk c = i) := by
    ext c
    simp [h.members_keys]
  unfold blockDim
  rw [← he, List.toFinset_card_of_nodup (h.members_nodup i)]

-- Sketch: A weighted sparse row sum agrees with the dense mathematical
-- sum. Each stored coefficient has the required value and all missing
-- entries are zero.
theorem EntriesRep.sum_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {es : Entries ℝ ι} {f : ι → ℝ} (h : EntriesRep es f) (g : ι → ℝ) :
    (es.map (fun e => e.2 * g e.1)).sum = ∑ j, f j * g j := by
  classical
  have he : es.map (fun e => e.2 * g e.1) =
      (es.map Prod.fst).map (fun j => f j * g j) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply]
    rw [h.value e he]
  rw [he, ← List.sum_toFinset _ h.nodup]
  apply sum_subset (subset_univ _) _
  intro j _ hj
  have hz : f j = 0 := by
    by_contra hn
    exact hj (List.mem_toFinset.mpr ((h.keys j).mpr hn))
  simp [hz]

-- Sketch: The same argument applies to the block members themselves.
theorem Data.Rep.member_sum {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (h : d.Rep S) (i : Fin S.q) (f : Fin S.N → ℝ) :
    ((d.members i).map f).sum = ∑ c with S.blk c = i, f c := by
  classical
  have he : (d.members i).toFinset = univ.filter (fun c => S.blk c = i) := by
    ext c
    simp [h.members_keys]
  rw [← he, ← List.sum_toFinset _ (h.members_nodup i)]

-- Sketch: A nonzero entry of a member row makes the corresponding
-- aggregate block magnitude strictly positive.
theorem Data.Rep.row_neighbor {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (h : d.Rep S) {i : Fin S.q} {c : Fin S.N} (hc : c ∈ d.members i)
    {e : Fin S.p × ℝ} (he : e ∈ d.rows c) :
    e.1 ∈ (d.neighbors i).map Prod.fst := by
  have hM : S.M c e.1 ≠ 0 := (h.rows c).keys e.1 |>.mp (List.mem_map.mpr ⟨e, he, rfl⟩)
  have habs : 0 < |S.M c e.1| := abs_pos.mpr hM
  have hj : |S.M c e.1| ≤ S.mBlock i e.1 := by
    unfold mBlock
    exact single_le_sum (f := fun c => |S.M c e.1|) (fun _ _ => abs_nonneg _) (mem_filter.mpr ⟨mem_univ _, (h.members_keys i c).mp hc⟩)
  exact (h.neighbors i).keys e.1 |>.mpr (ne_of_gt (habs.trans_le hj))

end BlockFlow.Ipm.Nonlinear.Cache

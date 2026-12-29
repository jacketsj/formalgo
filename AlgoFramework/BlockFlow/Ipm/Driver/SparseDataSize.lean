import BlockFlow.Impl.SolverBlock
import BlockFlow.Rbcd.RowSupport

/-!
# L4/L5: sparse representation size

Paper §4 and §5.2. The represented sparse rows and columns enumerate
exactly the nonzero matrix entries. Singleton blocks identify each
column-block entry with one matrix entry, so the total column-list
length equals the total row-list length. A row-support bound
therefore bounds both scans, rather than multiplying a worst-case
column length by the matrix dimension.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Rbcd BlockFlow.Impl Finset

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- The represented row length equals the actual support count. -/
-- Sketch: The injective rowCol enumeration has as its image exactly
-- the nonzero entries, by the representation equivalence.
theorem represented_rowLen (hd : d.Rep S) (c : Fin S.N) :
    d.rowLen c = (univ.filter fun j => S.M c j ≠ 0).card := by
  classical
  rcases hd with ⟨_, _, hInj, hNZ, _⟩
  have hImage : univ.image (d.rowCol c) = univ.filter (fun j => S.M c j ≠ 0) := by
    ext j
    simp [hNZ c j]
  calc
    d.rowLen c = (univ.image (d.rowCol c)).card := by
      rw [card_image_of_injective _ (hInj c)]
      simp
    _ = _ := by rw [hImage]

/-- The represented column length equals its nonzero block count. -/
-- Sketch: Use the injective colBlk enumeration and its representation equivalence.
theorem represented_colLen (hd : d.Rep S) (j : Fin S.p) :
    d.colLen j = (univ.filter fun i => S.mBlock i j ≠ 0).card := by
  classical
  rcases hd with ⟨_, _, _, _, _, hInj, hNZ, _⟩
  have hImage : univ.image (d.colBlk j) = univ.filter (fun i => S.mBlock i j ≠ 0) := by
    ext i
    simp [hNZ j i]
  calc
    d.colLen j = (univ.image (d.colBlk j)).card := by
      rw [card_image_of_injective _ (hInj j)]
      simp
    _ = _ := by rw [hImage]

/-- The represented singleton blocks and primal coordinates have equal cardinality. -/
-- Sketch: coord and blk are mutually inverse by the representation.
theorem represented_block_count (hd : d.Rep S) : S.q = S.N := by
  let e : Fin S.q ≃ Fin S.N := ⟨d.coord, S.blk, hd.1, hd.2.1⟩
  simpa using Fintype.card_congr e

/-- A represented column also counts the nonzero primal coordinates. -/
-- Sketch: Identify singleton-block sums with absolute matrix entries,
-- and reindex the count by the coordinate equivalence.
theorem represented_colLen_coords (hd : d.Rep S) (j : Fin S.p) :
    d.colLen j = (univ.filter fun c => S.M c j ≠ 0).card := by
  classical
  let e : Fin S.q ≃ Fin S.N := ⟨d.coord, S.blk, hd.1, hd.2.1⟩
  rw [represented_colLen hd]
  have hfilter : univ.filter (fun i => S.mBlock i j ≠ 0) =
      univ.filter (fun i => S.M (d.coord i) j ≠ 0) := by
    ext i
    simp [SaddleSystem.mBlock, rep_blk_filter_eq_singleton S d hd i]
  rw [hfilter]
  simp_rw [card_filter]
  exact e.sum_comp (fun c => if S.M c j ≠ 0 then (1 : ℕ) else 0)

/-- Row and column lists count the same total number of nonzero entries. -/
-- Sketch: Replace both counts by sums of the support indicator and
-- exchange the two finite sums.
theorem represented_total_entries (hd : d.Rep S) :
    ∑ j, d.colLen j = ∑ c, d.rowLen c := by
  classical
  simp_rw [represented_colLen_coords hd, represented_rowLen hd, card_filter]
  exact sum_comm

/-- All represented row lists have length at most the row-support bound. -/
-- Sketch: Replace rowLen by the actual support count.
theorem represented_row_bound (hd : d.Rep S) {s : ℕ} (hs : S.RowSupport s) :
    ∀ c, d.rowLen c ≤ s := by
  intro c
  rw [represented_rowLen hd]
  exact hs c

/-- All represented column lists have length at most the primal dimension. -/
-- Sketch: Their entries form a subset of the coordinates.
theorem represented_col_bound (hd : d.Rep S) :
    ∀ j, d.colLen j ≤ S.N := by
  intro j
  rw [represented_colLen_coords hd]
  simpa using card_le_univ (s := univ.filter fun c : Fin S.N => S.M c j ≠ 0)

/-- Both total sparse-list sizes are at most S.N times the row support. -/
-- Sketch: Sum the row bounds and use represented_total_entries for columns.
theorem represented_scan_bound (hd : d.Rep S) {s : ℕ} (hs : S.RowSupport s) :
    (∑ c, d.rowLen c) ≤ S.N * s ∧ (∑ j, d.colLen j) ≤ S.N * s := by
  have hr : ∑ c, d.rowLen c ≤ ∑ _ : Fin S.N, s :=
    sum_le_sum fun c _ => represented_row_bound hd hs c
  have hr' : ∑ c, d.rowLen c ≤ S.N * s := by simpa using hr
  exact ⟨hr', by rw [represented_total_entries hd]; exact hr'⟩

end BlockFlow.Ipm.Driver

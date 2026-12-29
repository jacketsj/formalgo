import Engine.FixedGridAssembleSpec
import BlockFlow.Impl.Finite.StorageRep

/-!
# Static finite data from rounded row records

The constructor receives one row per block, one primitive parameter
record per block and one column record per price. It supplies all
offsets itself. The representation proof uses the sparse row order
of the actual system. No enumeration of a dense matrix is required.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Ipm.Driver Engine.FixedGrid Engine.FixedGrid.Storage
open Engine.FixedGrid.Storage.Assemble

variable {S : SaddleSystem} (a : ScalarData S) (d : SysData ℝ S.N S.p S.q) (n : Nat)

/-- Order of fields in a primitive block record. -/
noncomputable def blockFields (i : Fin S.q) : Meta :=
  ((d.coord i).val, truncateReal n (S.F 0 (d.coord i)), truncateReal n (a.B (d.coord i)))

/-- The input row is specified by the existing sparse system arrays. -/
noncomputable def rowFields (i : Fin S.q) : List Entry :=
  List.ofFn fun l : Fin (d.rowLen (d.coord i)) =>
    ((d.rowCol (d.coord i) l).val, truncateReal n (d.rowVal (d.coord i) l))

/-- The column's immutable term and total rounded magnitude. -/
noncomputable def columnFields (j : Fin S.p) : Column :=
  (truncateReal n (d.g j), finiteColumnTotal S n j)

/-- A specification for the data consumed by the assembly machine. -/
noncomputable def staticInput : Raw :=
  raw (List.ofFn (rowFields d n)) (List.ofFn (blockFields a d n)) (List.ofFn (columnFields d n))

-- Sketch: Recover every row from the length-prefix scan and every
-- column by indexed access. Only the supplied sparse coefficient
-- entries are converted to the semantic matrix values.
theorem assembled_static (hd : d.Rep S) :
    StaticRep a d n (build (staticInput a d n)) := by
  let rows := List.ofFn (rowFields d n)
  let ms := List.ofFn (blockFields a d n)
  let cs := List.ofFn (columnFields d n)
  have hi (i : Fin S.q) : i.val < rows.length := by simp [rows]
  have he (i : Fin S.q) : rows[i.val]'(hi i) = rowFields d n i := by simp [rows]
  have hl (i : Fin S.q) : (rows[i.val]'(hi i)).length = d.rowLen (d.coord i) := by
    rw [he, rowFields, List.length_ofFn]
  change StaticRep a d n (build (raw rows ms cs))
  constructor
  · rw [build_raw]
    simp [rows]
  · rw [build_raw]
    simp [cs]
  · intro i
    rw [block_raw rows ms cs (hi i), hl]
    have hm : read ms i.val = blockFields a d n i := by
      simp [ms, Storage.read, Engine.Coordinates.read, i.isLt]
    rw [hm]
    rfl
  · intro i
    have h := fits_raw rows ms cs (hi i)
    rwa [hl] at h
  · intro i l
    have hj : l.val < (rows[i.val]'(hi i)).length := by rw [hl]; exact l.isLt
    rw [entry_raw rows ms cs (hi i) hj]
    simp only [he, rowFields, List.getElem_ofFn]
    rw [(hd.2.2.2.2.1 (d.coord i) l).1]
  · intro j
    rw [build_raw]
    have hg : d.g j = S.g j := hd.2.2.2.2.2.2.2.2.1 j
    simp [cs, Storage.read, Engine.Coordinates.read, j.isLt, columnFields, hg]

end BlockFlow.Impl.Finite

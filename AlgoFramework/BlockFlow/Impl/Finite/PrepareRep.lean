import Engine.FixedGridPrepare
import BlockFlow.Impl.Finite.AssembleSampler

/-!
# Shared setup for the finite sampler and arithmetic state

The physical input contains sparse coefficients, rounded scalar
data and loaded heaps. No arithmetic column total or table offset
is required. The same storage serves both column sampling and
sparse price updates throughout the trial.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open Engine Engine.FixedGrid Engine.FixedGrid.Storage

variable {S : SaddleSystem}

noncomputable def offsets (d : SysData ℝ S.N S.p S.q) (n : ℕ) :=
  List.ofFn fun j => truncateReal n (d.g j)

/-- Serialize the two length tables, primitive offset terms,
row payload and the primitive fields of each block. -/
noncomputable def prepareInput (a : ScalarData S) (d : SysData ℝ S.N S.p S.q) (n : ℕ) :
    Prepare.Input :=
  (((compactColumns d n).input, offsets d n),
    Segments.countEncode (List.ofFn (rowFields d n)), List.ofFn (blockFields a d n))

-- Sketch: The root of each loaded heap is the corresponding
-- column total. The original rounded term is read by its index.
theorem prepared_columns {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S) (n : ℕ) :
    (Prepare.data ((compactColumns d n).tables, offsets d n)).1 =
      List.ofFn (columnFields d n) := by
  have hr := assembled_sampler hd n
  apply List.ext_getElem
  · simp [Prepare.data, offsets]
  intro i hi hj
  let j : Fin S.p := ⟨i, by simpa using hj⟩
  have h : Storage.read (offsets d n) i = truncateReal n (d.g j) := by
    simp [offsets, Storage.read, Coordinates.read, j, show i < S.p from j.isLt]
  simp only [Prepare.data, Coordinates.tabulate, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  change Prepare.column _ i = columnFields d n j
  rw [columnFields_eq hr j]
  unfold Prepare.column Prepare.pick
  rw [h]
  rfl

-- Sketch: The forest is passed through unmodified. Substituting
-- its root totals gives the verified static row input exactly.
theorem prepared_rep (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}
    (hd : d.Rep S) (n : ℕ) :
    let t := Prepare.build (prepareInput a d n)
    StaticRep a d n t.1 ∧ SamplerTablesRep d n (NaturalSampler.height S.q) t.2 := by
  refine ⟨?_, assembled_sampler hd n⟩
  change StaticRep a d n (Assemble.build
    (Segments.countEncode (List.ofFn (rowFields d n)), List.ofFn (blockFields a d n),
      (Prepare.data ((compactColumns d n).tables, offsets d n)).1))
  rw [prepared_columns hd]
  exact assembled_static a d n hd

end BlockFlow.Impl.Finite

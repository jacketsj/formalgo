import BlockFlow.Impl.Hierarchy.Suffix
import BlockFlow.Impl.Sampling.Interface

/-!
# Actual hierarchy cut-family representation

Retain the explicit refinement layers from the backward grouping
plan. Concatenate their vertex rows in increasing layer order and
materialize a single vector of row heads. The semantic cut-list
representation is derived from the same records, so multiplicities
between different layers are preserved.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Approx.Level BlockFlow.Impl.Sampling

/-- Retained layers together with their erased refinement proof. -/
structure RefinementData {n : ℕ} (s : PrefixData n) where
  layers : List (LayerData n)
  length : layers.length = s.length
  rep : ∀ i : Fin layers.length, (layers.get i).Rep s.model.labels s.length i.val

variable {n : ℕ} (s : PrefixData n)

/-- Actual backward family assembly, with the already checked
refinement certificate packaged in the result. -/
def refinementDataPlan : Charged (RefinementData s) :=
  let a := refinementPlan s
  ⟨⟨a.value, refinementPlan_length s, refinementPlan_rep s⟩, a.cost⟩

namespace RefinementData

variable {s} (x : RefinementData s)

/-- Semantic layer view: one list of cells for each committed index. -/
def cutLayers : CutLayers s.model.labels s.length where
  cells i := (x.layers.get (Fin.cast x.length.symm i)).cells
  nodup i := (x.rep (Fin.cast x.length.symm i)).2.1
  correct i := (x.rep (Fin.cast x.length.symm i)).2.2

/-- Actual concatenation of the retained vertex rows. -/
def rows : List (List (Fin n)) :=
  x.layers.flatMap fun d => d.partition.rows

-- Sketch: The semantic layer list reads the same ordered layer
-- records as the actual layer enumeration.
theorem cutLayers_list :
    List.ofFn x.cutLayers.cells = x.layers.map LayerData.cells := by
  apply List.ext_getElem
  · simpa using x.length.symm
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map]
    rfl

-- Sketch: Mapping the concatenated vertex rows to their finsets
-- commutes with concatenation and yields the semantic cut list.
theorem rows_cuts : x.rows.map List.toFinset = x.cutLayers.cuts := by
  rw [CutLayers.cuts, cutLayers_list, rows, List.map_flatMap]
  simp only [List.flatten_eq_flatMap, List.flatMap_map, LayerData.cells, id_eq]

-- Sketch: Each stored vertex row belongs to some represented
-- layer partition and is duplicate-free by its flattened permutation.
theorem rows_nodup : ∀ row ∈ x.rows, row.Nodup := by
  intro row hr
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hr
  exact (List.nodup_flatten.mp d.partition.flat_nodup).1 row hd

/-- Materialize the actual row vector once, retaining the row count. -/
def family : Family n :=
  let rs := x.rows
  ⟨rs.length, ⟨rs.toArray, by simp⟩⟩

-- Sketch: Both list views have one entry per stored row.
theorem family_count : x.family.count = x.cutLayers.cuts.length := by
  rw [← rows_cuts]
  simp [family]

-- Sketch: Casting the stored vector's count changes only its type.
-- Each row's finset is the corresponding semantic cut, and its
-- duplicate freedom is inherited from the layer grouping.
theorem family_rep :
    BlockFlow.Impl.Layout.Rows x.cutLayers.cuts (x.family.rows.cast x.family_count) := by
  intro i
  let j : Fin x.rows.length := Fin.cast x.family_count.symm i
  have hrow : Buckets.row (x.family.rows.cast x.family_count) i = x.rows.get j := by
    simp [Buckets.row, family, j]
  rw [hrow]
  refine ⟨?_, x.rows_nodup _ (List.get_mem _ _)⟩
  have he : (x.cutLayers.cuts.get i) = (x.rows.map List.toFinset).get
      (Fin.cast (by rw [rows_cuts]) i) := by
    simp [rows_cuts]
  rw [he]
  simp [j]

end RefinementData

end BlockFlow.Impl.Hierarchy

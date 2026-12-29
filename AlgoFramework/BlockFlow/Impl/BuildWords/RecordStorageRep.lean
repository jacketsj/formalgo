import BlockFlow.Impl.BuildWords.RecordStorage
import BlockFlow.Impl.BuildWords.RecordViews
import Engine.Library.IndexedSortCSRProject

/-! The physical index tables are exact views of the original two
sparse tables. A block-to-coordinate map inverse to each record's block
assignment is enough to read the solver's rows in block order. -/

namespace BlockFlow.Impl.BuildWords.RecordStorage
open Engine Engine.Library Engine.RationalWords RecordSpecs BlockFlow.Spec
variable {m J L K : Nat}
variable (rs : List (Entry m J L K))

def pack : Input := (m+(m+K),L+J,rs.length,rs.map Entry.word)

def rowRows : List (List Nat) :=
  IndexedSortCSR.orderedRows (IndexedSortCSR.pack Entry.block (fun _ => (0:Fin 1)) rs)

def colRows : List (List Nat) :=
  IndexedSortCSR.orderedRows (IndexedSortCSR.pack Entry.col (fun r => r.block.castSucc) rs)

theorem rowInput_pack :
    rowInput (pack rs) = IndexedSortCSR.pack Entry.block (fun _ => (0:Fin 1)) rs := by
  unfold rowInput pack IndexedSortCSR.pack
  congr 2
  change (List.range rs.length).map
      ((fun r : RecordBatch.Record => (r.1.2.2,0)) ∘ Coordinates.read (rs.map Entry.word)) = _
  rw [← List.map_map,← show (rs.map Entry.word).length=rs.length from by simp]
  rw [FlatRuns.read_range,List.map_map]
  rfl

theorem colInput_pack :
    colInput (pack rs) = IndexedSortCSR.pack Entry.col (fun r => r.block.castSucc) rs := by
  unfold colInput pack IndexedSortCSR.pack
  congr 2
  change (List.range rs.length).map
      ((fun r : RecordBatch.Record => (r.1.2.1,r.1.2.2)) ∘ Coordinates.read (rs.map Entry.word)) = _
  rw [← List.map_map,← show (rs.map Entry.word).length=rs.length from by simp]
  rw [FlatRuns.read_range,List.map_map]
  rfl

theorem output_pack :
    output (pack rs) = (pack rs,Segments.encode (rowRows rs),Segments.encode (colRows rs)) := by
  have hrow : IndexedSortCSR.Valid (IndexedSortCSR.pack Entry.block (fun _ => (0:Fin 1)) rs) := by
    refine ⟨by simp [IndexedSortCSR.pack],?_⟩
    intro a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨r.block.isLt,by simp [IndexedSortCSR.pack]⟩
  have hcol : IndexedSortCSR.Valid (IndexedSortCSR.pack Entry.col (fun r => r.block.castSucc) rs) := by
    refine ⟨by simp [IndexedSortCSR.pack],?_⟩
    intro a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨r.col.isLt,r.block.castSucc.isLt⟩
  unfold output colStage rowStage rowRows colRows
  rw [rowInput_pack,colInput_pack,IndexedSortCSR.output_exact _ hrow,IndexedSortCSR.output_exact _ hcol]

theorem row_indices {r : List Nat} (hr : r∈rowRows rs) {i : Nat} (hi : i∈r) : i<rs.length := by
  simpa [IndexedSortCSR.len,IndexedSortCSR.pack] using IndexedSortCSR.orderedRows_indices _ hr hi

theorem col_indices {r : List Nat} (hr : r∈colRows rs) {i : Nat} (hi : i∈r) : i<rs.length := by
  simpa [IndexedSortCSR.len,IndexedSortCSR.pack] using IndexedSortCSR.orderedRows_indices _ hr hi

def sortedEntries (j : Fin (L+J)) : List (Entry m J L K) :=
  (rs.filter (fun r => decide (r.col=j))).mergeSort (Buckets.before Entry.block)

theorem row_read (i : Fin (m+(m+K))) :
    ((rowRows rs)[i.val]'(by simp [rowRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack,i.isLt])).map
      (record (pack rs)) =
      (rs.filter (fun r => decide (r.block=i))).map Entry.word :=
  IndexedSortCSR.project_row_const Entry.block Entry.word rs i

theorem col_read (j : Fin (L+J)) :
    ((colRows rs)[j.val]'(by simp [colRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack,j.isLt])).map
      (record (pack rs)) =
      (sortedEntries rs j).map Entry.word := by
  have h := IndexedSortCSR.project_row Entry.col (fun r => r.block.castSucc) Entry.word rs j
  change _ = ((rs.filter (fun r => decide (r.col=j))).mergeSort
    (Buckets.before (fun r => r.block.castSucc))).map Entry.word at h
  have hk : Buckets.before (fun r : Entry m J L K => r.block.castSucc)=Buckets.before Entry.block := by
    funext a b
    rfl
  rw [hk] at h
  exact h

/-- The row table stores precisely the source coordinate's records. -/
theorem row_read_coord (coord : Fin (m+(m+K))→Fin (m+(m+J)))
    (h : ∀ r∈rs,∀ i, r.block=i ↔ r.coord=coord i) (i : Fin (m+(m+K))) :
    ((rowRows rs)[i.val]'(by simp [rowRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack,i.isLt])).map
      (record (pack rs)) =
      (rs.filter (fun r => decide (r.coord=coord i))).map Entry.word := by
  rw [row_read]
  congr 1
  apply List.filter_congr
  intro r hr
  by_cases he : r.block=i
  · simp [he,(h r hr i).mp he]
  · have hn := fun he' => he ((h r hr i).mpr he')
    exact by rw [decide_eq_false_iff_not.mpr he,decide_eq_false_iff_not.mpr hn]

/-- Source sorted columns, projected from the same records. -/
theorem sorted_column (j : Fin (L+J)) :
    (sortedEntries rs j).map Entry.column =
      (RecordSpecs.column rs j).mergeSort (fun a b => a.1≤b.1) := by
  unfold sortedEntries RecordSpecs.column
  exact List.map_mergeSort (fun _ _ _ _ => rfl)

end BlockFlow.Impl.BuildWords.RecordStorage

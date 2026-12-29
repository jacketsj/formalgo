import BlockFlow.Impl.BuildWords.PayloadProjection
import BlockFlow.Impl.BuildWords.RecordPrefixSpec
import Engine.SegmentProjection

/-! Exact source data for the final indexed payload projection.
The represented records and prefixes are already computed; every
field projected below is a retained rational word or an index. -/

namespace BlockFlow.Impl.BuildWords.PayloadProjection
open Engine Engine.RationalWords Engine.Library BlockFlow.Impl.Finite.Serialization
open RecordSpecs
variable {m J L K : Nat}
variable (rs : List (Entry m J L K))
variable (g : Fin (L+J)→ℚ)
variable (f : Fin (m+(m+J))→ℚ×ℚ×ℚ)
variable (coord : Fin (m+(m+K))→Fin (m+(m+J)))

/-- Retain irrelevant original columns' denominators and f0 words
in the representation. They need not be recomputed for projection. -/
def packFull (den : Fin (L+J)→ℚ) (f0 : Fin (m+(m+J))→ℚ) : Input :=
  (( (RecordStorage.pack rs,Segments.encode (RecordStorage.rowRows rs),
      Segments.encode (RecordStorage.colRows rs)),1,Segments.encode (RecordStorage.prefixRows rs)),
    List.ofFn (fun j => (1,encode (den j),encode (g j))),
    List.ofFn (fun c => (1,encode (f c).1,encode (f c).2.1,encode (f c).2.2,encode (f0 c))),
    List.ofFn (fun b => (coord b).val))

def rawRows : List (List PayloadWords.RowEntry) :=
  List.ofFn (fun i => (RecordSpecs.row rs (coord i)).map (fun r => (r.1.val,encode r.2.1)))

def rawBlocks : List (List Nat) :=
  List.ofFn (fun j => (RecordStorage.sortedEntries rs j).map (fun r => r.block.val))

def rawPrefixes : List (List PayloadWords.Prefix) :=
  List.ofFn (fun j =>
    let p := RecordStorage.sourcePrefixes rs j
    (List.range (RecordStorage.sourceValues rs j).length).map
      (fun i => (encode (Coordinates.read p (i+1)),encode (Coordinates.read p i))))

def raw : PayloadWords.Raw :=
  ((m+(m+K),(rawBlocks rs).map List.length,(rawBlocks rs).flatten,(rawPrefixes rs).flatten),
    List.ofFn (fun j => encode (g j)),Segments.countEncode (rawRows rs coord),
    List.ofFn (fun b => ((coord b).val,encode (f (coord b)).1,encode (f (coord b)).2.1,encode (f (coord b)).2.2)))

variable (den : Fin (L+J)→ℚ) (f0 : Fin (m+(m+J))→ℚ)
local notation "X" => packFull rs g f coord den f0

theorem row_lengths (h : ∀ r∈rs,∀ i, r.block=i ↔ r.coord=coord i) :
    (List.range (q X)).map (rowLength X)=(rawRows rs coord).map List.length := by
  change (List.range (m+(m+K))).map (Segments.size (Segments.encode (RecordStorage.rowRows rs))) = _
  rw [← show (RecordStorage.rowRows rs).length=m+(m+K) from by
    simp [RecordStorage.rowRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack],← Segments.encode_count,
    Segments.sizes_encode]
  unfold rawRows
  apply List.ext_getElem
  · simp [RecordStorage.rowRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack]
  · intro i hi hj
    let b : Fin (m+(m+K)) := ⟨i,by simpa using hj⟩
    have he := congrArg List.length (RecordStorage.row_read_coord rs coord h b)
    simpa [RecordSpecs.row,b] using he

theorem col_lengths :
    (List.range (p X)).map (colLength X)=(rawBlocks rs).map List.length := by
  change (List.range (L+J)).map (Segments.size (Segments.encode (RecordStorage.colRows rs))) = _
  rw [← show (RecordStorage.colRows rs).length=L+J from by
    simp [RecordStorage.colRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack],← Segments.encode_count,
    Segments.sizes_encode]
  unfold rawBlocks
  apply List.ext_getElem
  · simp [RecordStorage.colRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack]
  · intro i hi hj
    let b : Fin (L+J) := ⟨i,by simpa using hj⟩
    have he := congrArg List.length (RecordStorage.col_read rs b)
    simpa [b] using he

theorem row_entries
    (h : ∀ r∈rs,∀ i, r.block=i ↔ r.coord=coord i) :
    (List.range (rowCells X)).map (rowEntry X)=(rawRows rs coord).flatten := by
  let ys := RecordStorage.rowRows rs
  let project := fun r : RecordBatch.Record => (r.1.2.1,r.2.2.1)
  change (List.range ys.flatten.length).map
      ((project ∘ RecordStorage.record (RecordStorage.pack rs)) ∘ Coordinates.read ys.flatten) = _
  rw [← List.map_map,FlatRuns.read_range,List.map_flatten]
  unfold ys RecordStorage.rowRows IndexedSortCSR.orderedRows rawRows
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext b
  have he := congrArg (List.map project) (RecordStorage.row_read_coord rs coord h b)
  simp only [List.map_map,Function.comp_def,Entry.word,project] at he
  simpa [RecordStorage.rowRows,IndexedSortCSR.orderedRows,List.getElem_ofFn,Function.comp_def,
    RecordSpecs.row,Entry.row] using he

theorem col_blocks :
    (List.range (colCells X)).map (colBlock X)=(rawBlocks rs).flatten := by
  let ys := RecordStorage.colRows rs
  let project := fun r : RecordBatch.Record => r.1.2.2
  change (List.range ys.flatten.length).map
      ((project ∘ RecordStorage.record (RecordStorage.pack rs)) ∘ Coordinates.read ys.flatten) = _
  rw [← List.map_map,FlatRuns.read_range,List.map_flatten]
  unfold ys RecordStorage.colRows IndexedSortCSR.orderedRows rawBlocks
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext j
  have he := congrArg (List.map project) (RecordStorage.col_read rs j)
  simp only [List.map_map,Function.comp_def,Entry.word,project] at he
  simpa [RecordStorage.colRows,IndexedSortCSR.orderedRows,List.getElem_ofFn,Function.comp_def] using he

theorem offsets :
    (List.range (p X)).map (offset X)=List.ofFn (fun j => encode (g j)) := by
  apply List.ext_getElem
  · simp [p,store,packFull,RecordStorage.pack]
  · intro j hj hj'
    have hj'' : j<L+J := by simpa using hj'
    simp [offset,packFull,Coordinates.read,hj'',p,store]

theorem coefficients :
    blocks X=List.ofFn (fun b => ((coord b).val,encode (f (coord b)).1,encode (f (coord b)).2.1,
      encode (f (coord b)).2.2)) := by
  apply List.ext_getElem
  · simp [blocks,q,store,packFull,RecordStorage.pack]
  · intro i hi hi'
    have hi'' : i < m+(m+K) := by simpa using hi'
    simp [blocks,coefficient,packFull,Coordinates.read,hi'',q,store]

theorem valid_flags : good X=1 := by
  have hFlag : ∀ i<flagCount X,flag X i=1 := by
    intro i hi
    change i < (rs.map Entry.word).length+(List.ofFn (fun j => (1,encode (den j),encode (g j)))).length+
      (List.ofFn (fun c => (1,encode (f c).1,encode (f c).2.1,encode (f c).2.2,encode (f0 c)))).length at hi
    simp only [List.length_map,List.length_ofFn] at hi
    unfold flag
    by_cases h₁ : i<rs.length
    · simp [packFull,store,RecordStorage.pack,record,RecordStorage.record,Coordinates.read,h₁,Entry.word]
    · by_cases h₂ : i-rs.length<L+J
      · simp [packFull,store,RecordStorage.pack,Coordinates.read,h₁,h₂]
      · have h₃ : i-rs.length-(L+J) < m+(m+J) := by omega
        simp [packFull,store,RecordStorage.pack,Coordinates.read,h₁,h₂,h₃]
  unfold good
  have hs : ∀ is : List Nat, (∀ i∈is,i<flagCount X) →
      is.foldl (fun a i => min a (flag X i)) 1=1 := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      intro hi
      rw [List.foldl_cons,hFlag i (hi i (by simp)),min_self]
      exact ih (fun j hj => hi j (List.mem_cons_of_mem _ hj))
  exact hs _ (fun i hi => List.mem_range.mp hi)

end BlockFlow.Impl.BuildWords.PayloadProjection

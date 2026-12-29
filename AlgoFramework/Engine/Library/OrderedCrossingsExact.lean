import Engine.Library.OrderedCrossings
import Engine.SegmentPackingBounds
import Engine.Library.OrderedIncidenceExact
import Engine.Library.SparseCrossingsExact
import Engine.Library.SparseCrossingsVolume

/-! Exact ordered cut boundaries. A cut's listed vertices are
visited in their given order, with each vertex's outgoing
crossing occurrences before its incoming ones. No assumption
of distinct endpoints or distinct cut members is needed for
the ordered-list correspondence. -/
namespace Engine.Library.OrderedCrossings

open Engine Engine.Library

variable {n m : Nat} (f g : Fin m → Fin n)

def memberRows (rs : List (List (Fin n))) := rs.map (List.map Fin.val)
def sourceInput (rs : List (List (Fin n))) : Input :=
  (OrderedIncidence.finiteInput f g,Segments.encode (memberRows rs))

def outgoing (v : Fin n) := (List.finRange m).filter (fun e => f e=v)
def incoming (v : Fin n) := (List.finRange m).filter (fun e => g e=v)
def chunk (r : List (Fin n)) (v : Fin n) : List Nat :=
  (((outgoing f v).filter (fun e => decide (g e∉r))) ++
    ((incoming g v).filter (fun e => decide (f e∉r)))).map Fin.val
def boundary (r : List (Fin n)) : List Nat := r.flatMap (chunk f g r)

private theorem member_eq (r : List (Fin n)) (v : Fin n) :
    v.val ∈ r.map Fin.val ↔ v∈r := by
  rw [List.mem_map]
  constructor
  · rintro ⟨w,hw,he⟩
    exact (show w=v from Fin.ext he) ▸ hw
  · intro hv
    exact ⟨v,hv,rfl⟩

private theorem tag_filter (other : Fin m → Fin n) (r : List (Fin n)) (es : List (Fin m)) :
    (((es.map (fun e => e.val*(n+1)+(other e).val)).filter
      (fun a => decide (a%(n+1)∉ r.map Fin.val))).map (fun a => a/(n+1))) =
      (es.filter (fun e => decide (other e∉r))).map Fin.val := by
  have hd (e : Fin m) : (e.val*(n+1)+(other e).val)/(n+1)=e.val :=
    (FlatRuns.CSR.key_decode _ _ _ (by omega) ((other e).isLt.trans (by omega))).1
  have hm (e : Fin m) : (e.val*(n+1)+(other e).val)%(n+1)=(other e).val :=
    (FlatRuns.CSR.key_decode _ _ _ (by omega) ((other e).isLt.trans (by omega))).2
  rw [List.filter_map,List.map_map]
  simp only [Function.comp_def,hd,hm,member_eq]

private theorem chunk_source (r : List (Fin n)) (v : Fin n) :
    ((((OrderedIncidence.sourceRows f g)[v.val]?).getD []).filter
      (fun a => decide (a%(n+1)∉ r.map Fin.val))).map (fun a => a/(n+1)) =
      chunk f g r v := by
  simp only [OrderedIncidence.sourceRows,List.getElem?_ofFn,v.isLt,dif_pos,Option.getD_some]
  rw [List.filter_append,List.map_append,tag_filter,tag_filter]
  simp [chunk,outgoing,incoming]

theorem crossingRows_source (rs : List (List (Fin n))) :
    SparseCrossings.crossingRows (n+1) (memberRows rs) (OrderedIncidence.sourceRows f g) =
      rs.map (boundary f g) := by
  unfold SparseCrossings.crossingRows memberRows
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  unfold boundary
  simp only [Function.comp_def,List.flatMap_map,List.filter_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro v hv
  exact chunk_source f g r v

theorem prepare_source (rs : List (List (Fin n))) :
    prepare (sourceInput f g rs)=
      SparseCrossings.pack (n+1) (m+1) (memberRows rs) (OrderedIncidence.sourceRows f g) := by
  unfold prepare sourceInput
  rw [OrderedIncidence.output_finite]
  rfl

/-- Exact source rows and edge IDs, with the original order and
multiplicity of each supplied vertex row. -/
theorem output_source (rs : List (List (Fin n))) :
    output (sourceInput f g rs) =
      (Segments.encode (memberRows rs),Segments.encode (rs.map (boundary f g))) := by
  unfold output
  rw [prepare_source]
  rw [SparseCrossings.output_pack _ _ _ _ (by omega) (by omega) ?_ ?_
    (OrderedIncidence.sourceRows_bounded f g),crossingRows_source]
  · intro r hr v hv
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    have := w.isLt
    omega
  · intro r hr v hv
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    simp only [OrderedIncidence.sourceRows,List.length_ofFn]
    exact w.isLt

def visits (rs : List (List (Fin n))) :=
  ((rs.map (fun r => (r.map (fun v => (outgoing f v).length+(incoming g v).length)).sum))).sum

theorem memberVolume_source (rs : List (List (Fin n))) :
    SparseCrossings.memberVolume (prepare (sourceInput f g rs))=rs.flatten.length := by
  rw [prepare_source,SparseCrossings.memberVolume_pack]
  simp [memberRows,← List.map_flatten]

theorem candidateVolume_source (rs : List (List (Fin n))) :
    SparseCrossings.candidateVolume (prepare (sourceInput f g rs))=visits f g rs := by
  rw [prepare_source,SparseCrossings.candidateVolume_pack _ _ _ _ (by omega) ?_ ?_]
  · unfold SparseCrossings.rawRows memberRows visits
    simp only [List.length_flatten,List.map_map,Function.comp_def,List.flatMap_map]
    congr 1
    apply List.map_congr_left
    intro row hrow
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro v hv
    simp [OrderedIncidence.sourceRows,v.isLt,outgoing,incoming]
  · intro r hr v hv
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    have := w.isLt
    omega
  · intro r hr v hv
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    simp only [OrderedIncidence.sourceRows,List.length_ofFn]
    exact w.isLt

/-- The actual cross-boundary preprocessing visits only the
source vertex and incidence volume, plus one stable incidence
grouping and the radix membership join. -/
theorem work_source (rs : List (List (Fin n))) :
    work (sourceInput f g rs) = OrderedIncidence.work (OrderedIncidence.finiteInput f g)+2+
      ((rs.length*(n+1)).log2+1)*(5*(rs.flatten.length+visits f g rs)+18)+
      40*(rs.flatten.length+visits f g rs)+20*rs.length+120 := by
  unfold work prepareWork SparseCrossings.work
  rw [memberVolume_source,candidateVolume_source,prepare_source]
  simp [SparseCrossings.rowCount,SparseCrossings.nodeBase,SparseCrossings.members,
    SparseCrossings.pack,memberRows,sourceInput,Nat.add_assoc]

theorem output_rowCounts (x : Input) :
    (output x).1=x.2 ∧ (output x).2.1.length=x.2.1.length := by
  constructor
  · rfl
  · unfold output SparseCrossings.output SparseCrossings.finalStage FlatRuns.CSR.output Segments.pack
    dsimp only [FlatRuns.CSR.counted]
    rw [Segments.prefixEnds_length,FlatRuns.counts_length]
    rfl

end Engine.Library.OrderedCrossings

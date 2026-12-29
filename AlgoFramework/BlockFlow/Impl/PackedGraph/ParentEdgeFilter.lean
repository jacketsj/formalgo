import BlockFlow.Impl.PackedGraph.ParentEdgeQueries

/-! # Decode the exact retained original-edge sequence

Outgoing occurrences always survive. An incoming occurrence
survives precisely when its original tail has no parent mark.
The physical cursor thus enumerates the exact original edge
sequence used by IncidentPack.materialize, in the same order.
-/

namespace BlockFlow.Impl.PackedGraph.ParentWords

open Engine Engine.Library BlockFlow.Gen.IncidentPack

variable {n m : Nat} {G : Digraph n m} {vs : List (Fin n)}

private theorem keep_out (G : Digraph n m) (r : RankedParent vs) (e : Fin m) :
    NaturalParentEdges.keep (edgeInput G r) e.val = true := by
  have h : e.val < m+1 := by have := e.isLt; omega
  simp [NaturalParentEdges.keep,NaturalParentEdges.radix,edgeInput,Nat.div_eq_of_lt h]

private theorem keep_in (G : Digraph n m) (r : RankedParent vs) (e : Fin m) :
    NaturalParentEdges.keep (edgeInput G r) (m+1+e.val) = !r.marks[(G.tail e).val] := by
  have h : e.val < m+1 := by have := e.isLt; omega
  obtain ⟨hd,hm⟩ := FlatRuns.CSR.key_decode (m+1) 1 e.val (by omega) h
  simp only [Nat.one_mul] at hd hm
  unfold NaturalParentEdges.keep NaturalParentEdges.radix
  change decide ((m+1+e.val)/(m+1)=0 ∨
    Coordinates.read (r.marks.toList.map markWord)
      (Coordinates.read (List.ofFn (fun j => (G.tail j).val)) ((m+1+e.val)%(m+1)))=0) = _
  rw [hd,hm]
  have htail : Coordinates.read (List.ofFn (fun j => (G.tail j).val)) e.val =
      (G.tail e).val := by
    simp [Coordinates.read,e.isLt]
  rw [htail]
  have hmark : Coordinates.read (r.marks.toList.map markWord) (G.tail e).val =
      markWord r.marks[(G.tail e).val] := by
    have hi : (G.tail e).val < (r.marks.toList.map markWord).length := by simp
    simp [Coordinates.read,List.getElem?_eq_getElem hi]
  rw [hmark]
  cases r.marks[(G.tail e).val] <;> rfl

-- Sketch: Every outgoing edge keeps its payload and remains in
-- its original position within the parent vertex's chunk.
private theorem filter_out (G : Digraph n m) (r : RankedParent vs) (es : List (Fin m)) :
    ((es.map Fin.val).filter (NaturalParentEdges.keep (edgeInput G r))).map (fun i => i%(m+1)) =
      es.map Fin.val := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : e.val < m+1 := by have := e.isLt; omega
    simp [keep_out G r e,Nat.mod_eq_of_lt h,ih]

-- Sketch: The encoded incoming label selects exactly the
-- outside-tail filter, and decoding recovers its original ID.
private theorem filter_in (G : Digraph n m) (r : RankedParent vs) (es : List (Fin m)) :
    ((es.map (fun e => m+1+e.val)).filter (NaturalParentEdges.keep (edgeInput G r))).map
      (fun i => i%(m+1)) = (es.filter (fun e => !r.marks[(G.tail e).val])).map Fin.val := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : e.val < m+1 := by have := e.isLt; omega
    have hm := (FlatRuns.CSR.key_decode (m+1) 1 e.val (by omega) h).2
    simp only [Nat.one_mul] at hm
    simp only [List.map_cons,List.filter_cons,keep_in G r e]
    split <;> simp [hm,ih]

-- Sketch: The expansion order is the same as the original
-- chunk enumeration. The two role-filter lemmas recover every
-- retained chunk, hence the entire parent edge list.
theorem ids_eq (G : Digraph n m) (r : RankedParent vs) :
    NaturalParentEdges.ids (edgeInput G r) = ((Incidence.make G).retained r).map Fin.val := by
  rw [NaturalParentEdges.ids_eq,expanded_eq]
  unfold events Incidence.retained
  rw [List.filter_flatMap,List.map_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro v hv
  simp only [List.filter_append,List.map_append,Incidence.chunk]
  rw [show NaturalParentEdges.radix (edgeInput G r) = m+1 from rfl,filter_out G r,filter_in G r]
  rfl

-- Sketch: The physical expansion's allocation counts exactly
-- the full incoming/outgoing incidence volume before filtering.
theorem volume_eq (G : Digraph n m) (r : RankedParent vs) :
    NaturalParentEdges.volume (edgeInput G r) = (Incidence.make G).visits (vs := vs) := by
  have h := congrArg List.length (expanded_eq G r)
  rw [FlatRuns.Expand.output_eq,FlatRuns.Expand.expansion_length] at h
  change NaturalParentEdges.volume (edgeInput G r) = (events G vs).length at h
  rw [h]
  simp [events,out,inc,Incidence.visits,List.length_flatMap]

theorem work_eq (G : Digraph n m) (r : RankedParent vs) :
    NaturalParentEdges.work (edgeInput G r) =
      6*(Incidence.make G).visits (vs := vs)+28*vs.length+25 := by
  rw [NaturalParentEdges.work,volume_eq]
  simp [NaturalParentEdges.queryCount,NaturalParentEdges.vertices,edgeInput]
  ring

-- Sketch: The active cursor length agrees with the number of
-- retained edge IDs, not its possibly larger incidence allocation.
theorem count_eq (G : Digraph n m) (r : RankedParent vs) :
    (NaturalParentEdges.output (edgeInput G r)).2.1 = ((Incidence.make G).retained r).length := by
  have h := congrArg List.length (ids_eq G r)
  unfold NaturalParentEdges.ids at h
  unfold NaturalParentEdges.output at h ⊢
  rw [NaturalParentEdges.filter_exact] at h ⊢
  simp [Radix.padded] at h ⊢
  exact h

end BlockFlow.Impl.PackedGraph.ParentWords

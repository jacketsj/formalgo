import Engine.NaturalParentGeometry
import BlockFlow.Impl.PackedGraph.ParentEdgeFilter

/-! # Physical local graph equals the represented materialization

The active cursor supplies exactly the retained original edge
IDs. Each local endpoint reads the same marked rank (or dummy
index), and the rational capacity word is the canonical encoding
of the original capacity. Top labels are gathered in active rank
order with zero at the possible dummy vertex.
-/

namespace BlockFlow.Impl.PackedGraph.ParentWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen.IncidentPack

variable {n m : Nat} {G : Digraph n m} {vs : List (Fin n)}

def geometrySource (G : Digraph n m) (r : RankedParent vs) (P : Fin n → Nat)
    (c : Fin m → ℚ) : NaturalParentGeometry.Input :=
  (n,m,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn (encode ∘ c),
    List.ofFn P,vs.map Fin.val,scratchWords r.marks r.ranks,
    (NaturalParentEdges.output (edgeInput G r)).2)

-- Sketch: The physical active prefix enumerates the retained
-- edge IDs, so its indexed optional read equals the original
-- finite edge at that position.
theorem orig_eq (G : Digraph n m) (r : RankedParent vs) (P : Fin n → Nat) (c : Fin m → ℚ)
    (i : Fin ((Incidence.make G).retained r).length) :
    NaturalParentGeometry.orig (geometrySource G r P c) i.val =
      (((Incidence.make G).retained r).get i).val := by
  have hcount := count_eq G r
  have hi : i.val < (NaturalParentEdges.output (edgeInput G r)).2.1 := by
    rw [hcount]
    exact i.isLt
  have hids := congrArg (fun xs : List Nat => xs[i.val]?) (ids_eq G r)
  unfold NaturalParentEdges.ids at hids
  rw [List.getElem?_map,List.getElem?_take_of_lt hi,List.getElem?_map,
    List.getElem?_eq_getElem i.isLt] at hids
  have he := congrArg (fun z : Option Nat => z.getD 0) hids
  unfold NaturalParentGeometry.orig NaturalParentGeometry.retained NaturalParentGeometry.m
  dsimp only [geometrySource]
  unfold Coordinates.read
  change (((NaturalParentEdges.output (edgeInput G r)).2.2[i.val]?).getD 0)%(m+1) = _
  change ((NaturalParentEdges.output (edgeInput G r)).2.2[i.val]?.map
    (fun z => z%(m+1))).getD 0 = _ at he
  cases h : (NaturalParentEdges.output (edgeInput G r)).2.2[i.val]? <;>
    simpa [h] using he

-- Sketch: At an original vertex both scratch arrays are
-- accessed in range. The mark determines the same rank or
-- exterior branch as RankedParent.index.
theorem rank_eq (r : RankedParent vs) (hn : vs.Nodup) (P : Fin n → Nat) (c : Fin m → ℚ)
    (v : Fin n) :
    NaturalParentGeometry.rank (geometrySource G r P c) v.val = (r.index hn v).val := by
  have h₁ : v.val < (r.marks.toList.map markWord).length := by simp
  have h₂ : v.val < r.ranks.toList.length := by simp
  unfold NaturalParentGeometry.rank NaturalParentGeometry.scratch
    NaturalParentGeometry.active NaturalParentGeometry.vertices
  simp only [geometrySource,scratchWords,List.length_map]
  have hm : Coordinates.read (r.marks.toList.map markWord) v.val = markWord r.marks[v.val] := by
    simp [Coordinates.read,List.getElem?_eq_getElem h₁]
  have hr : Coordinates.read r.ranks.toList v.val = r.ranks[v.val] := by
    simp [Coordinates.read,List.getElem?_eq_getElem h₂]
  rw [hm,hr]
  cases hb : r.marks[v.val] <;> simp [markWord,hb,RankedParent.index]

-- Sketch: A physical edge record uses the same retained ID
-- and the two checked local rank lookups as materialize.
theorem edge_eq (r : RankedParent vs) (hn : vs.Nodup) (P : Fin n → Nat) (c : Fin m → ℚ)
    (i : Fin ((Incidence.make G).retained r).length) :
    NaturalParentGeometry.edge (geometrySource G r P c) i.val =
      let e := ((Incidence.make G).retained r).get i
      (e.val,(r.index hn (G.tail e)).val,(r.index hn (G.head e)).val,encode (c e)) := by
  unfold NaturalParentGeometry.edge
  rw [orig_eq G r P c i]
  let e := ((Incidence.make G).retained r).get i
  have hend : ((NaturalParentGeometry.ends (geometrySource G r P c))[e.val]?).getD (0,0) =
      ((G.tail e).val,(G.head e).val) := by
    simp [NaturalParentGeometry.ends,geometrySource,e.isLt]
  have hcap : ((NaturalParentGeometry.capacities (geometrySource G r P c))[e.val]?).getD zero =
      encode (c e) := by
    simp [NaturalParentGeometry.capacities,geometrySource,e.isLt,Function.comp_apply]
  dsimp only
  rw [hend,hcap,rank_eq r hn P c (G.tail e),rank_eq r hn P c (G.head e)]

-- Sketch: Active positions read their original vertex labels,
-- and the exterior position uses zero, exactly as materialize.
theorem top_eq (r : RankedParent vs) (hn : vs.Nodup) (P : Fin n → Nat) (c : Fin m → ℚ)
    (i : Fin (packedSize vs)) :
    NaturalParentGeometry.top (geometrySource G r P c) i.val =
      (materialize (Incidence.make G) r hn P c).top[i.val] := by
  unfold NaturalParentGeometry.top NaturalParentGeometry.active NaturalParentGeometry.vertices
    NaturalParentGeometry.labels
  simp only [geometrySource,List.length_map]
  by_cases h : i.val < vs.length
  · have hm : i.val < (vs.map Fin.val).length := by simpa using h
    have hv : Coordinates.read (vs.map Fin.val) i.val = (vs[i.val]'h).val := by
      simp [Coordinates.read,List.getElem?_eq_getElem hm]
    rw [if_pos h,hv]
    simp [Coordinates.read,materialize,vertexVector,h]
  · simp [h,materialize,vertexVector]

def materializedWords {a k l : Nat} (d : Materialized ℚ n m a k l) :
    NaturalParentGeometry.Local :=
  (k,a,l,List.ofFn (fun i : Fin l =>
    (d.edges[i.val].val,d.tails[i.val].val,d.heads[i.val].val,encode d.capacities[i.val])),
    d.top.toList)

-- Sketch: Compare the local sizes and the two actually filled
-- arrays point by point, using the retained original edge and
-- visible top-label correspondences.
theorem geometry_eq (r : RankedParent vs) (hn : vs.Nodup) (P : Fin n → Nat) (c : Fin m → ℚ) :
    NaturalParentGeometry.localData (geometrySource G r P c) =
      materializedWords (materialize (Incidence.make G) r hn P c) := by
  let x := geometrySource G r P c
  have hc : NaturalParentGeometry.edgeCount x = ((Incidence.make G).retained r).length := count_eq G r
  have hs : NaturalParentGeometry.size x = packedSize vs := by
    simp [NaturalParentGeometry.size,NaturalParentGeometry.n,NaturalParentGeometry.active,
      NaturalParentGeometry.vertices,x,geometrySource,packedSize]
  have he : (List.range (NaturalParentGeometry.edgeCount x)).map (NaturalParentGeometry.edge x) =
      List.ofFn (fun i : Fin ((Incidence.make G).retained r).length =>
        let d := materialize (Incidence.make G) r hn P c
        (d.edges[i.val].val,d.tails[i.val].val,d.heads[i.val].val,encode d.capacities[i.val])) := by
    apply List.ext_getElem
    · simp [hc]
    · intro i hi hj
      have hj' : i < ((Incidence.make G).retained r).length := by simpa using hj
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rw [edge_eq r hn P c ⟨i,hj'⟩]
      simp [materialize,edgeVector_read]
      exact congrArg Fin.val (edgeVector_read (Incidence.make G) r ⟨i,hj'⟩).symm
  have ht : (List.range (NaturalParentGeometry.size x)).map (NaturalParentGeometry.top x) =
      (materialize (Incidence.make G) r hn P c).top.toList := by
    apply List.ext_getElem
    · simp [hs]
    · intro i hi hj
      have hj' : i < packedSize vs := by simpa using hj
      simp only [List.getElem_map,List.getElem_range,Vector.getElem_toList]
      exact top_eq r hn P c ⟨i,hj'⟩
  unfold NaturalParentGeometry.localData materializedWords
  change (NaturalParentGeometry.size x,NaturalParentGeometry.active x,NaturalParentGeometry.edgeCount x,
    (List.range (NaturalParentGeometry.edgeCount x)).map (NaturalParentGeometry.edge x),
    (List.range (NaturalParentGeometry.size x)).map (NaturalParentGeometry.top x)) = _
  rw [he,ht,hs,hc]
  simp [NaturalParentGeometry.active,NaturalParentGeometry.vertices,x,geometrySource]

end BlockFlow.Impl.PackedGraph.ParentWords

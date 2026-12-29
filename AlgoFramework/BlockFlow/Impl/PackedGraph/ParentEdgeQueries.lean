import Engine.NaturalParentEdges
import Engine.Library.NaturalDirectedIncidenceCorrect
import Engine.Library.FlatRuns.ExpandCorrect
import BlockFlow.Impl.PackedGraph.ParentRanksWord

/-! # Exact ordered parent incidence expansion

The physical global CSR has both role ranges. Query the outgoing
and incoming row of each active parent vertex consecutively.
The expansion is exactly the existing ordered incidence lists,
with one bit of role encoded in the common edge radix.
-/

namespace BlockFlow.Impl.PackedGraph.ParentWords

open Engine Engine.Library BlockFlow.Gen.IncidentPack

variable {n m : Nat} {G : Digraph n m} {vs : List (Fin n)}

def edgeInput (G : Digraph n m) (r : RankedParent vs) : NaturalParentEdges.Input :=
  (n,m+1,vs.map Fin.val,NaturalIncidence.Directed.output
    (NaturalIncidence.Directed.finiteInput G.tail G.head),
    List.ofFn (fun e => (G.tail e).val),r.marks.toList.map markWord)

def out (G : Digraph n m) (v : Fin n) : List (Fin m) :=
  (Incidence.make G).outgoing v

def inc (G : Digraph n m) (v : Fin n) : List (Fin m) :=
  (Incidence.make G).incoming v

def events (G : Digraph n m) (vs : List (Fin n)) : List Nat :=
  vs.flatMap (fun v => (out G v).map Fin.val ++ (inc G v).map (fun e => m+1+e.val))

private theorem range_twice (a : Nat) :
    List.range (2*a) = (List.range a).flatMap (fun i => [2*i,2*i+1]) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 2*(a+1) = (2*a+1)+1 by omega,List.range_succ,List.range_succ,ih,
      List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil]
    simp [List.append_assoc]

-- Sketch: The two virtual query positions per active vertex
-- address its two role rows in the original parent list order.
theorem queries_eq (G : Digraph n m) (r : RankedParent vs) :
    NaturalParentEdges.queries (edgeInput G r) =
      vs.flatMap (fun v => [(0,v.val),(1,n+v.val)]) := by
  unfold NaturalParentEdges.queries NaturalParentEdges.queryCount
  change (List.range (2*(vs.map Fin.val).length)).map _ = _
  rw [List.length_map,range_twice,List.map_flatMap]
  rw [show vs.flatMap (fun v => [(0,v.val),(1,n+v.val)]) =
    (vs.map Fin.val).flatMap (fun v => [(0,v),(1,n+v)]) by rw [List.flatMap_map]]
  rw [← FlatRuns.read_range (vs.map Fin.val),List.flatMap_map,List.length_map]
  apply List.flatMap_congr
  intro i hi
  have h : i < vs.length := List.mem_range.mp hi
  have h₁ : 2*i%2 = 0 := by omega
  have h₂ : (2*i+1)%2 = 1 := by omega
  have hd₁ : 2*i/2 = i := by omega
  have hd₂ : (2*i+1)/2 = i := by omega
  simp [NaturalParentEdges.query,NaturalParentEdges.vertices,edgeInput,h₁,h₂,hd₁,hd₂,
    Coordinates.read,List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by simpa using h),Nat.add_comm,show (1+2*i)/2 = i by omega]

private theorem row_out (G : Digraph n m) (v : Fin n) :
    ((NaturalIncidence.Directed.roleRows G.tail G.head)[v.val]?).getD [] =
      (out G v).map Fin.val := by
  have h := NaturalIncidence.Directed.outgoing G.tail G.head v
  rw [NaturalIncidence.Directed.output_finite] at h
  have hv : v.val < (NaturalIncidence.Directed.roleRows G.tail G.head).length := by
    simp [NaturalIncidence.Directed.roleRows]
    have := v.isLt
    omega
  rw [Segments.slice_encode hv] at h
  rw [List.getElem?_eq_getElem hv,Option.getD_some,h]
  simp [out,Incidence.make,Incidence.outgoing,Fibers.row_eq]

private theorem row_in (G : Digraph n m) (v : Fin n) :
    ((NaturalIncidence.Directed.roleRows G.tail G.head)[n+v.val]?).getD [] =
      (inc G v).map Fin.val := by
  have h := NaturalIncidence.Directed.incoming G.tail G.head v
  rw [NaturalIncidence.Directed.output_finite] at h
  have hv : n+v.val < (NaturalIncidence.Directed.roleRows G.tail G.head).length := by
    simp [NaturalIncidence.Directed.roleRows]
    have := v.isLt
    omega
  rw [Segments.slice_encode hv] at h
  rw [List.getElem?_eq_getElem hv,Option.getD_some,h]
  simp [inc,Incidence.make,Incidence.incoming,Fibers.row_eq]

-- Sketch: Apply the exact CSR query theorem to the interleaved
-- query list, then identify each role slice with the original
-- stable fiber row.
theorem expanded_eq (G : Digraph n m) (r : RankedParent vs) :
    FlatRuns.Expand.output (NaturalParentEdges.expandInput (edgeInput G r)) = events G vs := by
  unfold NaturalParentEdges.expandInput
  rw [queries_eq]
  change FlatRuns.Expand.output (m+1,NaturalIncidence.Directed.output
    (NaturalIncidence.Directed.finiteInput G.tail G.head),
    vs.flatMap (fun v => [(0,v.val),(1,n+v.val)])) = _
  rw [NaturalIncidence.Directed.output_finite,FlatRuns.Expand.output_queries]
  · rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro v hv
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.zero_mul,Nat.zero_add,Nat.one_mul]
    rw [row_out G v,row_in G v,List.map_map]
    simp [Function.comp_def]
  · intro q hq
    obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hq
    have hl : (NaturalIncidence.Directed.roleRows G.tail G.head).length = 2*n := by
      simp [NaturalIncidence.Directed.roleRows]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h
    · rw [h,hl]
      have := v.isLt
      omega
    · rw [h,hl]
      have := v.isLt
      omega

end BlockFlow.Impl.PackedGraph.ParentWords

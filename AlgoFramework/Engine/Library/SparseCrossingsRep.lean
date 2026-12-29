import Engine.Library.SparseCrossings
import Engine.Library.SparseMembershipCorrect

/-! Source representation of the crossing pipeline. All the
intermediate arrays below retain the ordered occurrence lists.
The membership join removes only events whose other endpoint is
also in the same row. -/

namespace Engine.Library.SparseCrossings
open Engine Engine.Library
open Engine.Library.FlatRuns

def pack (N T : Nat) (rs inc : List (List Nat)) : Input :=
  (N,T,Segments.encode rs,Segments.encode inc)

def rawRows (rs inc : List (List Nat)) : List (List Nat) :=
  rs.map (fun r => r.flatMap (fun v => (inc[v]?).getD []))

/-- A record contains an event tag in the quotient and the opposite
node in the remainder. -/
def crossingRows (N : Nat) (rs inc : List (List Nat)) : List (List Nat) :=
  rs.map (fun r => ((r.flatMap (fun v => (inc[v]?).getD [])).filter
    (fun a => decide (a%N ∉ r))).map (fun a => a/N))

theorem memberStage_pack (N T : Nat) (rs inc : List (List Nat)) :
    (memberStage (pack N T rs inc)).2 = CSR.encodeRows N 0 rs := by
  change Expand.output (N,Segments.encode rs,memberQueries (pack N T rs inc)) = _
  have hq : memberQueries (pack N T rs inc) = Expand.rowQueries rs 0 := by
    simp [memberQueries,Expand.rowQueries,rowCount,members,pack]
  rw [hq,Expand.output_rows]

def labeledQueries (s : Nat) : List (List Nat) → List (Nat × Nat)
  | [] => []
  | r::rs => r.map (fun v => (s,v)) ++ labeledQueries (s+1) rs

private theorem decode_queries (N s : Nat) (rs : List (List Nat)) (hN : 0<N)
    (h : ∀ r∈rs, ∀ v∈r, v<N) :
    (CSR.encodeRows N s rs).map (fun z => (z/N,z%N)) = labeledQueries s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [CSR.encodeRows,labeledQueries,List.map_append,List.map_map,
      ih (s+1) (fun r hr v hv => h r (List.mem_cons_of_mem _ hr) v hv)]
    congr 1
    apply List.map_congr_left
    intro v hv
    exact Prod.ext (CSR.key_decode N s v hN (h r (by simp) v hv)).1
      (CSR.key_decode N s v hN (h r (by simp) v hv)).2

private theorem queries_valid (s : Nat) (rs : List (List Nat)) (M : Nat)
    (h : ∀ r∈rs, ∀ v∈r, v<M) :
    ∀ q ∈ labeledQueries s rs, q.2<M := by
  induction rs generalizing s with
  | nil => simp [labeledQueries]
  | cons r rs ih =>
    intro q hq
    rw [labeledQueries,List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      exact h r (by simp) v hv
    · exact ih (s+1) (fun r hr v hv => h r (List.mem_cons_of_mem _ hr) v hv) q hq

private theorem expand_queries (B s : Nat) (rs inc : List (List Nat)) :
    (labeledQueries s rs).flatMap (fun q =>
      ((inc[q.2]?).getD []).map (fun a => q.1*B+a)) =
      CSR.encodeRows B s (rawRows rs inc) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [labeledQueries,List.flatMap_append,List.flatMap_map,show rawRows (r::rs) inc =
      (r.flatMap (fun v => (inc[v]?).getD [])) :: rawRows rs inc from rfl,CSR.encodeRows,← ih (s+1)]
    congr 1
    simp [List.map_flatMap, Function.comp_def]

theorem candidateQueries_pack (N T : Nat) (rs inc : List (List Nat)) (hN : 0<N)
    (h : ∀ r∈rs, ∀ v∈r, v<N) :
    candidateQueries (memberStage (pack N T rs inc)) = labeledQueries 0 rs := by
  unfold candidateQueries candidateQuery
  change (List.range (memberStage (pack N T rs inc)).2.length).map
    ((fun z => (z/N,z%N)) ∘ Coordinates.read (memberStage (pack N T rs inc)).2) = _
  rw [← List.map_map,FlatRuns.read_range,memberStage_pack,decode_queries N 0 rs hN h]

theorem candidateStage_pack (N T : Nat) (rs inc : List (List Nat)) (hN : 0<N)
    (h : ∀ r∈rs, ∀ v∈r, v<N) (hi : ∀ r∈rs, ∀ v∈r, v < inc.length) :
    (candidateStage (memberStage (pack N T rs inc))).2.2.2.2 =
      CSR.encodeRows (N*T) 0 (rawRows rs inc) := by
  change Expand.output (N*T,Segments.encode inc,candidateQueries (memberStage (pack N T rs inc))) = _
  rw [candidateQueries_pack N T rs inc hN h,Expand.output_queries _ _ _ (queries_valid 0 rs inc.length hi)]
  exact expand_queries (N*T) 0 rs inc

theorem rawRows_length (rs inc : List (List Nat)) : (rawRows rs inc).length = rs.length := by simp [rawRows]

theorem rawRows_get (rs inc : List (List Nat)) (i : Nat) (hi : i<rs.length) :
    (rawRows rs inc)[i]'(by simpa [rawRows] using hi) =
      rs[i].flatMap (fun v => (inc[v]?).getD []) := by simp [rawRows]

theorem rawRows_bound (N T : Nat) (rs inc : List (List Nat))
    (h : ∀ r∈inc,∀ a∈r,a<N*T) :
    ∀ r∈rawRows rs inc,∀ a∈r,a<N*T := by
  intro r hr a ha
  obtain ⟨r',_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,_,ha⟩ := List.mem_flatMap.mp ha
  by_cases hv : v < inc.length
  · exact h _ (List.getElem_mem hv) a (by simpa [List.getElem?_eq_getElem hv] using ha)
  · simp [List.getElem?_eq_none (by omega : inc.length≤v)] at ha

end Engine.Library.SparseCrossings

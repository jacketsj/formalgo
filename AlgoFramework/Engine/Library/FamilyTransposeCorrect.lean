import Engine.Library.FamilyTranspose
import Mathlib.Data.List.Sort

/-! The physical inverse membership table contains precisely
the original source row indices mentioning each destination.
Coalescing duplicate swapped keys preserves membership and
orders every inverse row by its source index.
-/

namespace Engine.Library.FamilyTranspose

open Engine Engine.Library

def inverseRows (n : Nat) (rs : List (List Nat)) : List (List Nat) :=
  (List.range n).map (fun v =>
    (List.range rs.length).filter (fun i => v ∈ (rs[i]?).getD []))

def source (n : Nat) (rs : List (List Nat)) : Input := (n,rs.length,Segments.encode rs)

def Valid (n : Nat) (rs : List (List Nat)) : Prop := ∀ r ∈ rs, ∀ v ∈ r, v < n

-- Sketch: The encoded input row labels are the original
-- cut positions. Cancel the radix before swapping each cell.
theorem mem_swapped (n : Nat) (rs : List (List Nat)) (h : Valid n rs) (a : Nat) :
    a ∈ (swapped (expanded (source n rs))).2 ↔
      ∃ i : Fin rs.length, ∃ v ∈ rs[i.val], a = v*(rs.length+1)+i.val := by
  have he : FlatRuns.Expand.output (expandInput (source n rs)) =
      FlatRuns.CSR.encodeRows (n+1) 0 rs := by
    simpa [expandInput,source,base,table,queries,cutCount,vertexCount,FlatRuns.Expand.rowQueries]
      using FlatRuns.Expand.output_rows (n+1) 0 rs
  change a ∈ (FlatRuns.Expand.output (expandInput (source n rs))).map (swap (source n rs)) ↔ _
  rw [he,List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,v,hv,rfl⟩ := (FlatRuns.CSR.mem_encodeRows _ _ _ z).mp hz
    have hv' : v < n+1 := by have := h rs[i.val] (List.getElem_mem i.isLt) v hv; omega
    obtain ⟨hd,hm⟩ := FlatRuns.CSR.key_decode (n+1) i.val v (by omega) hv'
    refine ⟨i,v,hv,?_⟩
    change ((0+i.val)*(n+1)+v)%(n+1)*(rs.length+1)+
      ((0+i.val)*(n+1)+v)/(n+1) = _
    simpa only [Nat.zero_add,hd,hm]
  · rintro ⟨i,v,hv,rfl⟩
    have hv' : v < n+1 := by have := h rs[i.val] (List.getElem_mem i.isLt) v hv; omega
    obtain ⟨hd,hm⟩ := FlatRuns.CSR.key_decode (n+1) i.val v (by omega) hv'
    refine ⟨i.val*(n+1)+v,?_,?_⟩
    · apply (FlatRuns.CSR.mem_encodeRows _ _ _ _).mpr
      exact ⟨i,v,hv,by simp⟩
    · change (i.val*(n+1)+v)%(n+1)*(rs.length+1)+(i.val*(n+1)+v)/(n+1) = _
      rw [hd,hm]

-- Sketch: Reading a valid inverse row means filtering the
-- original cut range by membership of its destination vertex.
private theorem inverse_get (n : Nat) (rs : List (List Nat)) {i : Nat}
    (hi : i < (inverseRows n rs).length) :
    (inverseRows n rs)[i] =
      (List.range rs.length).filter (fun j => i ∈ (rs[j]?).getD []) := by
  simp [inverseRows]

-- Sketch: The destination row and its cut-index payload
-- encode the same pair as the swapped expansion.
theorem mem_inverse_encoded (n : Nat) (rs : List (List Nat)) (h : Valid n rs) (a : Nat) :
    a ∈ FlatRuns.CSR.encodeRows (rs.length+1) 0 (inverseRows n rs) ↔
      ∃ i : Fin rs.length, ∃ v ∈ rs[i.val], a = v*(rs.length+1)+i.val := by
  rw [FlatRuns.CSR.mem_encodeRows]
  constructor
  · rintro ⟨v,i,hi,he⟩
    rw [inverse_get n rs v.isLt] at hi
    obtain ⟨hi,hmem⟩ := List.mem_filter.mp hi
    have hi' := List.mem_range.mp hi
    refine ⟨⟨i,hi'⟩,v.val,?_,by simpa using he⟩
    simpa [List.getElem?_eq_getElem hi'] using hmem
  · rintro ⟨i,v,hv,rfl⟩
    have hvn : v < (inverseRows n rs).length := by
      simpa [inverseRows] using h rs[i.val] (List.getElem_mem i.isLt) v hv
    refine ⟨⟨v,hvn⟩,i.val,?_,by simp⟩
    rw [inverse_get n rs hvn]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,by
      simp [List.getElem?_eq_getElem i.isLt,hv]⟩

private theorem inverse_valid (n : Nat) (rs : List (List Nat)) :
    ∀ r ∈ inverseRows n rs, r.Pairwise (· < ·) ∧ ∀ i ∈ r, i < rs.length+1 := by
  intro r hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  refine ⟨List.pairwise_lt_range.filter _,?_⟩
  intro i hi
  have h := List.mem_range.mp (List.mem_filter.mp hi).1
  omega

-- Sketch: Within a row the increasing payloads give sorted
-- keys; the positive radix separates successive labeled rows.
private theorem encoded_sorted (B s : Nat) (rs : List (List Nat))
    (h : ∀ r ∈ rs, r.Pairwise (· < ·) ∧ ∀ i ∈ r, i < B) :
    (FlatRuns.CSR.encodeRows B s rs).Pairwise (· < ·) := by
  induction rs generalizing s with
  | nil => simp [FlatRuns.CSR.encodeRows]
  | cons r rs ih =>
    rw [FlatRuns.CSR.encodeRows,List.pairwise_append]
    refine ⟨?_,ih (s+1) (fun r hr => h r (List.mem_cons_of_mem _ hr)),?_⟩
    · rw [List.pairwise_map]
      exact (h r (by simp)).1.imp (fun {_ _} ha => Nat.add_lt_add_left ha _)
    · intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,k,hk,rfl⟩ := (FlatRuns.CSR.mem_encodeRows B (s+1) rs b).mp hb
      have hiB := (h r (by simp)).2 i hi
      have hleft : s*B+i < (s+1)*B := by rw [Nat.add_mul,Nat.one_mul]; omega
      have hright : (s+1)*B ≤ (s+1+j.val)*B := Nat.mul_le_mul_right _ (by omega)
      omega

-- Sketch: Both the FlatRuns dictionary and the expected
-- encoded inverse rows are strictly increasing enumerations
-- of the same distinct swapped keys. Therefore they coincide.
theorem unique_eq (n : Nat) (rs : List (List Nat)) (h : Valid n rs) :
    (unique (swapped (expanded (source n rs)))).2 =
      FlatRuns.CSR.encodeRows (rs.length+1) 0 (inverseRows n rs) := by
  have hr : ∀ a ∈ (swapped (expanded (source n rs))).2, a ≤ keyBound (source n rs) := by
    intro a ha
    obtain ⟨i,v,hv,rfl⟩ := (mem_swapped n rs h a).mp ha
    have hvn := h rs[i.val] (List.getElem_mem i.isLt) v hv
    have hmul := Nat.mul_le_mul_right (rs.length+1) hvn.le
    have hi := i.isLt
    change v*(rs.length+1)+i.val ≤ n*(rs.length+1)+rs.length
    omega
  let z := swapped (expanded (source n rs))
  have hr' : ∀ a ∈ (runsInput z).2, a ≤ (runsInput z).1 := hr
  obtain ⟨ys,hs,hm,he⟩ := FlatRuns.output_spec (runsInput z) hr'
  change (FlatRuns.output (runsInput z)).map Prod.fst = _
  rw [he,List.map_map]
  change ys.map id = _
  rw [List.map_id]
  have hc := encoded_sorted (rs.length+1) 0 (inverseRows n rs) (inverse_valid n rs)
  apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by omega) hs hc
  apply (List.perm_ext_iff_of_nodup hs.nodup hc.nodup).mpr
  intro a
  rw [hm]
  exact (mem_swapped n rs h a).trans (mem_inverse_encoded n rs h a).symm

-- Sketch: The CSR decoder receives exactly the distinct
-- encoded inverse rows. The original input table is retained.
theorem output_eq (n : Nat) (rs : List (List Nat)) (h : Valid n rs) :
    output (source n rs) = (source n rs,Segments.encode (inverseRows n rs)) := by
  apply Prod.ext
  · rfl
  unfold output csrInput
  have he := unique_eq n rs h
  change FlatRuns.CSR.output (rs.length+1,n,(unique (swapped (expanded (source n rs)))).2) = _
  rw [he]
  simpa only [show (inverseRows n rs).length = n by simp [inverseRows]] using
    FlatRuns.CSR.output_encodeRows (rs.length+1) (inverseRows n rs) (by omega)
      (fun r hr i hi => (inverse_valid n rs r hr).2 i hi)

end Engine.Library.FamilyTranspose

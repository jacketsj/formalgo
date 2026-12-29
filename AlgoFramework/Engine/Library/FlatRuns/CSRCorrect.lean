import Engine.Library.FlatRuns.CSR

/-! The sorted labeled encoding of represented rows decodes
exactly to the same physical count and offset tables. This
permits callers to identify a sparse sorted output by its
canonical row specification without a dense row scan. -/

namespace Engine.Library.FlatRuns.CSR
open Engine

/-- If a row fits the radix, its encoded label and payload
recover the original two coordinates. -/
-- Sketch: Apply natural quotient and remainder cancellation.
theorem key_decode (B s j : ℕ) (hB : 0<B) (hj : j<B) :
    (s*B+j)/B=s ∧ (s*B+j)%B=j := by
  rw [Nat.mul_comm s B,Nat.mul_add_div hB,Nat.div_eq_of_lt hj,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  exact ⟨rfl,rfl⟩

/-- EncodeRows consists of precisely its labeled row members. -/
-- Sketch: Induct over the actual row enumeration.
theorem mem_encodeRows (B s : ℕ) (rs : List (List ℕ)) (k : ℕ) :
    k∈encodeRows B s rs ↔ ∃ i : Fin rs.length, ∃ j∈rs[i.val], k=(s+i.val)*B+j := by
  induction rs generalizing s with
  | nil => simp [encodeRows]
  | cons r rs ih =>
    simp only [encodeRows,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨j,hj,hk⟩|⟨i,j,hj,hk⟩)
      · exact ⟨0,j,hj,by simpa using hk.symm⟩
      · exact ⟨i.succ,j,hj,by simpa [Nat.add_assoc,Nat.add_comm 1] using hk⟩
    · rintro ⟨i,j,hj,hk⟩
      cases i using Fin.cases with
      | zero => exact Or.inl ⟨j,hj,by simpa using hk.symm⟩
      | succ i => exact Or.inr ⟨i,j,hj,by simpa [Nat.add_assoc,Nat.add_comm 1] using hk⟩

/-- Projecting the payload of represented encoded rows recovers
their concatenated original cells, including duplicates. -/
-- Sketch: Cancel the supplied radix in each labeled cell.
theorem decode_payload (B s : ℕ) (rs : List (List ℕ)) (hB : 0<B)
    (h : ∀ r∈rs,∀ j∈r,j<B) : (encodeRows B s rs).map (fun k => k%B)=rs.flatten := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [encodeRows,List.map_append,List.flatten_cons]
    rw [List.map_map,ih (s+1) (fun r hr j hj => h r (by simp [hr]) j hj)]
    congr 1
    calc
      _ = r.map id := List.map_congr_left (fun j hj => (key_decode B s j hB (h r (by simp) j hj)).2)
      _ = _ := List.map_id _

/-- The encoded label stream is exactly a consecutive run of
each original row index, with its original multiplicity. -/
-- Sketch: The quotient of a represented labeled cell is its
-- row label, so each row's map is a repeated constant.
theorem decode_labels (B s : ℕ) (rs : List (List ℕ)) (hB : 0<B)
    (h : ∀ r∈rs,∀ j∈r,j<B) :
    (encodeRows B s rs).map (fun k => k/B) =
      (List.range rs.length).flatMap (fun i => List.replicate ((rs[i]?).getD []).length (s+i)) := by
  induction rs generalizing s with
  | nil => simp [encodeRows]
  | cons r rs ih =>
    simp only [encodeRows,List.map_append,List.map_map,List.length_cons]
    have hh : r.map ((fun k : ℕ => k/B) ∘ fun j => s*B+j)=List.replicate r.length s := by
      rw [←List.map_const' (l:=r)]
      apply List.map_congr_left
      intro j hj
      exact (key_decode B s j hB (h r (by simp) j hj)).1
    rw [hh,ih (s+1) (fun r hr j hj => h r (by simp [hr]) j hj),List.range_succ_eq_map]
    simp only [List.flatMap_cons,List.flatMap_map,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero]
    congr 1
    apply List.flatMap_congr
    intro i hi
    simp [Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

/-- The histogram at an actual row label equals the row's
original length. -/
-- Sketch: Distinct successive labels ensure only its own row
-- contributes to that histogram slot.
theorem label_count (B s : ℕ) (rs : List (List ℕ)) (hB : 0<B)
    (h : ∀ r∈rs,∀ j∈r,j<B) (k : ℕ) :
    ((encodeRows B s rs).map (fun z => z/B)).count k =
      if s≤k then ((rs[k-s]?).getD []).length else 0 := by
  induction rs generalizing s with
  | nil => by_cases hs : s≤k <;> simp [encodeRows,hs]
  | cons r rs ih =>
    simp only [encodeRows,List.map_append,List.map_map,List.count_append]
    have hh : r.map ((fun z : ℕ => z/B) ∘ fun j => s*B+j)=List.replicate r.length s := by
      rw [←List.map_const' (l:=r)]
      apply List.map_congr_left
      intro j hj
      exact (key_decode B s j hB (h r (by simp) j hj)).1
    rw [hh,ih (s+1) (fun r hr j hj => h r (by simp [hr]) j hj),List.count_replicate]
    by_cases hs : k<s
    · have hs' : ¬s≤k := by omega
      have ht : ¬s+1≤k := by omega
      have hne : s≠k := by omega
      simp [hs',ht,hne]
    · by_cases he : k=s
      · subst k
        simp
      · have hs' : s≤k := by omega
        have ht : s+1≤k := by omega
        have hne : s≠k := Ne.symm he
        have hu : k-s=(k-(s+1))+1 := by omega
        simp [hs',ht,hne,hu]

/-- The exact counted and offset encodings agree with the
canonical represented nested family. -/
-- Sketch: The histogram is the row-length list by label_count,
-- while the remainder list is the original flattened payload.
theorem counted_encodeRows (B : ℕ) (rs : List (List ℕ)) (hB : 0<B)
    (h : ∀ r∈rs,∀ j∈r,j<B) : counted (B,rs.length,encodeRows B 0 rs)=Segments.countEncode rs := by
  unfold counted labels payload Segments.countEncode
  congr 1
  · apply Coordinates.ext (n:=rs.length)
    · exact counts_length _
    · simp
    · funext i
      change Coordinates.read (counts (rs.length,(encodeRows B 0 rs).map (fun z => z/B))) i.val = _
      rw [counts_read (rs.length,(encodeRows B 0 rs).map (fun z => z/B)) i,label_count B 0 rs hB h i.val]
      have hi : i.val < rs.length := i.isLt
      simp [Coordinates.vector,Coordinates.read,List.getElem?_map,List.getElem?_eq_getElem hi]
  · exact decode_payload B 0 rs hB h

theorem output_encodeRows (B : ℕ) (rs : List (List ℕ)) (hB : 0<B)
    (h : ∀ r∈rs,∀ j∈r,j<B) : output (B,rs.length,encodeRows B 0 rs)=Segments.encode rs := by
  unfold output
  rw [counted_encodeRows B rs hB h,Segments.pack_countEncode]

end Engine.Library.FlatRuns.CSR

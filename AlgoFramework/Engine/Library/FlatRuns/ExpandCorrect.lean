import Engine.Library.FlatRuns.Expand
import Engine.Library.FlatRuns.CSRCorrect

/-! The indexed physical row expansion agrees with the represented
nested row family and with its canonical labeled flat encoding. -/

namespace Engine.Library.FlatRuns.Expand
open Engine Engine.Library.FlatRuns

/-- On a represented packed row family the clipped query size is
exactly its original row size. -/
-- Sketch: The original row end never exceeds the actual payload
-- length, so the defensive clipping does not change its size.
theorem size_encoded (B : ℕ) (rs : List (List ℕ)) (qs : List (ℕ × ℕ))
    (i : ℕ) (hi : i<qs.length) (hq : (qs[i].2)<rs.length) :
    size (B,Segments.encode rs,qs) i=rs[qs[i].2].length := by
  have hquery : query (B,Segments.encode rs,qs) i=qs[i] := by
    simp [query,Coordinates.read,List.getElem?_eq_getElem hi]
  unfold size
  rw [hquery,Segments.size_encode hq,min_eq_left]
  have he := Segments.stop_le_payload hq
  rw [Segments.stop_eq_start_add hq] at he
  change rs[qs[i].2].length ≤ (Segments.encode rs).2.length-Segments.start (Segments.encode rs) qs[i].2
  omega

/-- Each emitted labeled cell is its actual source row entry
with the supplied query label. -/
-- Sketch: Segment read correctness identifies the cell at its
-- physical start-plus-local-offset index.
theorem entry_encoded (B : ℕ) (rs : List (List ℕ)) (qs : List (ℕ × ℕ))
    (i : ℕ) (hi : i<qs.length) (hq : (qs[i].2)<rs.length)
    (j : ℕ) (hj : j<rs[qs[i].2].length) :
    entry (B,Segments.encode rs,qs) i j=qs[i].1*B+rs[qs[i].2][j] := by
  have hquery : query (B,Segments.encode rs,qs) i=qs[i] := by
    simp [query,Coordinates.read,List.getElem?_eq_getElem hi]
  have he := Segments.get_encode hq hj
  have hsize : j<Segments.size (Segments.encode rs) qs[i].2 := by rw [Segments.size_encode hq]; exact hj
  unfold Segments.get at he
  rw [if_pos hsize] at he
  unfold entry
  rw [hquery]
  change qs[i].1*B+Coordinates.read (Segments.encode rs).2 (Segments.start (Segments.encode rs) qs[i].2+j)=_
  unfold Coordinates.read
  rw [he]

/-- The row selected by one physical query has precisely the
source row's original ordered entries with the new label. -/
-- Sketch: Use the exact visited length and read theorem at
-- every actual position in that row.
theorem row_encoded (B : ℕ) (rs : List (List ℕ)) (qs : List (ℕ × ℕ))
    (i : ℕ) (hi : i<qs.length) (hq : (qs[i].2)<rs.length) :
    row (B,Segments.encode rs,qs) i=rs[qs[i].2].map (fun j => qs[i].1*B+j) := by
  unfold row
  rw [size_encoded B rs qs i hi hq]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_map,List.getElem_range]
    exact entry_encoded B rs qs i hi hq j (by simpa using hj)

/-- The actual flat output is the ordered concatenation of the
original labeled query rows, including repeated queries. -/
-- Sketch: Reindex the actual query range by its original list
-- entries, and apply the exact row theorem.
theorem output_queries (B : ℕ) (rs : List (List ℕ)) (qs : List (ℕ × ℕ))
    (h : ∀ q∈qs,q.2<rs.length) :
    output (B,Segments.encode rs,qs) =
      qs.flatMap (fun q => ((rs[q.2]?).getD []).map (fun j => q.1*B+j)) := by
  rw [output_eq]
  change (List.range qs.length).flatMap (row (B,Segments.encode rs,qs))=_
  calc
    _ = (List.range qs.length).flatMap ((fun q : ℕ × ℕ =>
        ((rs[q.2]?).getD []).map (fun j => q.1*B+j)) ∘ Coordinates.read qs) := by
      apply List.flatMap_congr
      intro i hi
      have hi' : i<qs.length := List.mem_range.mp hi
      have hq := h qs[i] (List.getElem_mem hi')
      rw [row_encoded B rs qs i hi' hq]
      simp [Coordinates.read,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hq]
    _ = ((List.range qs.length).map (Coordinates.read qs)).flatMap (fun q =>
        ((rs[q.2]?).getD []).map (fun j => q.1*B+j)) := by rw [List.flatMap_map]; rfl
    _ = _ := by rw [read_range]

/-- Query each represented row once in order, using its index
as the emitted label (plus the common starting label). -/
def rowQueries (rs : List (List ℕ)) (s : ℕ) : List (ℕ × ℕ) :=
  (List.range rs.length).map (fun i => (s+i,i))

/-- The actual primitive row queries recover the exact canonical
labeled encoding of the nested source rows. -/
-- Sketch: Apply output_queries and induct over the enumeration
-- of represented source rows.
theorem output_rows (B s : ℕ) (rs : List (List ℕ)) :
    output (B,Segments.encode rs,rowQueries rs s)=CSR.encodeRows B s rs := by
  rw [output_queries _ _ _ (by intro q hq; simp [rowQueries] at hq; obtain ⟨i,hi,rfl⟩ := hq; exact hi)]
  unfold rowQueries
  rw [List.flatMap_map]
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons,List.range_succ_eq_map]
    simp only [List.flatMap_cons,List.flatMap_map,CSR.encodeRows,List.getElem?_cons_zero,
      Option.getD_some, Function.comp_apply,Nat.add_zero]
    congr 1
    rw [←ih (s+1)]
    apply List.flatMap_congr
    intro i hi
    simp [Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

end Engine.Library.FlatRuns.Expand

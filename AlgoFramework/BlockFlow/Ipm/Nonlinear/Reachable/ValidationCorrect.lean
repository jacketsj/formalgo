import BlockFlow.Ipm.Nonlinear.Reachable.ValidationRows
import BlockFlow.Gen.CutOverlapAppend

/-! # Exact structural cut guards

The prefix table counts the number of previous rows containing
each vertex. A fresh timestamp permits precisely one increment
at the next row, including when rows repeat or contain duplicates.
The Boolean checks coincide with the sparse structural predicates. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable.Validation

open Engine Gen.CutCoords

variable {n : Nat}

def prefixTable (cap : Nat) (rs : List (List (Fin n))) (i : Nat) : Table :=
  (List.range i).foldl (rowStep (pack cap rs)) (List.replicate n (0,0))

theorem prefix_length (cap : Nat) (rs : List (List (Fin n))) (i : Nat) :
    (prefixTable cap rs i).length = n := by
  induction i with
  | zero => simp [prefixTable]
  | succ i ih =>
    simp only [prefixTable,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      rowStep_length]
    exact ih

-- Sketch: All stamps after i rows are at most i. Thus a hit in
-- the next row has a fresh stamp and increases the occurrence
-- count once, independently of repeats within the row.
theorem prefix_spec (cap : Nat) (rs : List (List (Fin n))) (v : Fin n)
    (i : Nat) (hi : i ≤ rs.length) :
    let z := Coordinates.vector n (prefixTable cap rs i) v
    z.1 ≤ i ∧ z.2 = (rs.take i).countP (fun row => decide (v ∈ row)) := by
  induction i with
  | zero => simp [prefixTable]
  | succ i ih =>
    have hj : i < rs.length := by omega
    have hp := ih (Nat.le_of_lt hj)
    dsimp only at hp ⊢
    have he : prefixTable cap rs (i+1) = rowStep (pack cap rs) (prefixTable cap rs i) i := by
      simp [prefixTable,List.range_succ]
    rw [he,rowStep_pack cap rs hj,touch_row _ (prefix_length cap rs i)]
    have hf : (Coordinates.vector n (prefixTable cap rs i) v).1 ≠ i+1 := by omega
    rw [List.take_succ_eq_append_getElem hj,List.countP_append]
    by_cases hm : v ∈ rs[i]
    · simp [hm,hf,hp.2]
    · simp [hm,hp.2,le_trans hp.1 (Nat.le_succ _)]

theorem countTable_at (cap : Nat) (rs : List (List (Fin n))) (v : Fin n) :
    (Coordinates.vector n (countTable (pack cap rs)) v).2 =
      rs.countP (fun row => decide (v ∈ row)) := by
  have h := (prefix_spec cap rs v rs.length le_rfl).2
  simpa [prefixTable,countTable] using h

private theorem foldChecks (test : Nat → Bool) (is : List Nat) (ok : Bool) :
    is.foldl (fun b i => b && test i) ok = true ↔
      ok = true ∧ ∀ i ∈ is, test i = true := by
  induction is generalizing ok with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons,ih,Bool.and_eq_true,List.mem_cons]
    constructor
    · rintro ⟨⟨hb,hi⟩,hs⟩
      exact ⟨hb,fun j hj => hj.elim (fun he => he ▸ hi) (hs j)⟩
    · rintro ⟨hb,hs⟩
      exact ⟨⟨hb,hs i (.inl rfl)⟩,fun j hj => hs j (.inr hj)⟩

theorem allRows_pack (cap : Nat) (rs : List (List (Fin n))) :
    allRows (pack cap rs) = true ↔ ∀ C ∈ rs.map List.toFinset, C.Nonempty := by
  unfold allRows
  change (List.range (rowCount (pack cap rs))).foldl
    (fun b i => b && decide (0 < rowSize (pack cap rs) i)) true = true ↔ _
  rw [foldChecks,pack_rowCount]
  simp only [true_and,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h C hC
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hC
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hl
    have hp := h i hi
    rw [size_pack cap rs hi] at hp
    cases hrow : rs[i] with
    | nil => simp [hrow] at hp
    | cons x xs => exact ⟨x,by simp⟩
  · intro h i hi
    have hm : rs[i].toFinset ∈ rs.map List.toFinset :=
      List.mem_map.mpr ⟨_,List.getElem_mem _,rfl⟩
    obtain ⟨v,hv⟩ := h _ hm
    have hv' : v ∈ rs[i] := List.mem_toFinset.mp hv
    rw [size_pack cap rs hi]
    exact List.length_pos_of_mem hv'

-- Sketch: The final vertex pass ranges over the allocated table;
-- its exact counts are precisely the finite-set membership counts.
theorem allCounts_pack (cap : Nat) (rs : List (List (Fin n))) (ok : Bool) :
    allCounts cap (countTable (pack cap rs)) ok = true ↔
      ok = true ∧ Overlap (rs.map List.toFinset) cap := by
  unfold allCounts
  change (List.range (countTable (pack cap rs)).length).foldl
    (fun b i => b && decide ((Coordinates.read (countTable (pack cap rs)) i).2 ≤ cap))
      ok = true ↔ _
  rw [foldChecks,countTable_length,pack_vertices]
  simp only [List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hb,h⟩
    refine ⟨hb,fun v => ?_⟩
    rw [positions_eq_countP _ (fun C => v ∈ C),List.countP_map]
    have hv := h v.val v.isLt
    change (Coordinates.vector n (countTable (pack cap rs)) v).2 ≤ cap at hv
    rw [countTable_at cap rs v] at hv
    simpa [Function.comp_def] using hv
  · rintro ⟨hb,h⟩
    refine ⟨hb,fun i hi => ?_⟩
    let v : Fin n := ⟨i,hi⟩
    have hv := h v
    rw [positions_eq_countP _ (fun C => v ∈ C),List.countP_map] at hv
    change (Coordinates.vector n (countTable (pack cap rs)) v).2 ≤ cap
    rw [countTable_at cap rs v]
    simpa [Function.comp_def] using hv

/-- The compiled check accepts exactly the sparse and nonempty
families, even for repeated rows and repeated members. -/
theorem output_pack_iff (cap : Nat) (rs : List (List (Fin n))) :
    output (pack cap rs) = true ↔
      Overlap (rs.map List.toFinset) cap ∧ ∀ C ∈ rs.map List.toFinset, C.Nonempty := by
  change allCounts cap (countTable (pack cap rs)) (allRows (pack cap rs)) = true ↔ _
  rw [allCounts_pack,allRows_pack,and_comm]

end BlockFlow.Ipm.Nonlinear.Reachable.Validation

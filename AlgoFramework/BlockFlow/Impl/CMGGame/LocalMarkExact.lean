import BlockFlow.Impl.CMGGame.LocalFlagsExact

/-! Right cursor paint is exactly finite-set membership of
the returned source list. The newly blocked cut and
matching target read the same actual parent, active and
right bits, with no extra membership queries. -/

namespace BlockFlow.Impl.CMGGame.LocalFlagsWords

open Engine BlockFlow.Spec BlockFlow.Gen CMGPrep.NaturalDegree

-- Sketch: A valid marked index becomes one and every
-- other entry is preserved. Induct through the occupied
-- cursor prefix and observe its membership test.
theorem marks_exact (x : MarkInput) (h : x.2.1 ≤ x.2.2.length) (v : Fin x.1) :
    Coordinates.read (marks x) v.val = if v.val ∈ x.2.2.take x.2.1 then 1 else 0 := by
  let s (j : Nat) := (List.range j).foldl (markStep x) (List.replicate x.1 0)
  have hl (j : Nat) : (s j).length=x.1 := by
    induction j with
    | zero => simp [s]
    | succ j ih => unfold s; rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,markStep,List.length_set]; exact ih
  have aux (j : Nat) (hj : j ≤ x.2.1) : Coordinates.read (s j) v.val = if v.val ∈ x.2.2.take j then 1 else 0 := by
    induction j with
    | zero => simp [s,Coordinates.read,v.isLt]
    | succ j ih =>
      have hj' : j < x.2.2.length := (by omega : j < x.2.1).trans_le h
      have he : s (j+1)=(s j).set x.2.2[j] 1 := by
        unfold s; rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,markStep]
        simp [Coordinates.read,hj']
      rw [he]
      have hm : v.val ∈ x.2.2.take (j+1) ↔ v.val ∈ x.2.2.take j ∨ v.val=x.2.2[j] := by rw [List.take_succ_eq_append_getElem hj']; simp only [List.mem_append,List.mem_singleton]
      by_cases hh : v.val=x.2.2[j]
      · unfold Coordinates.read
        rw [← hh,List.getElem?_set_self (by rw [hl]; exact v.isLt)]
        rw [if_pos (hm.mpr (Or.inr hh))]; rfl
      · unfold Coordinates.read at *
        rw [List.getElem?_set_ne (Ne.symm hh),ih (by omega)]
        simp [hm,hh]
  exact aux _ le_rfl

variable {n : Nat}

-- Sketch: When a physical cut cursor represents the source
-- ordered right list, the painted table reads as the source
-- Boolean membership function, including the empty list.
theorem marks_list (x : MarkInput) (hn : x.1=n) (hcap : x.2.1 ≤ x.2.2.length) (right : List (Fin n))
    (hr : x.2.2.take x.2.1=right.map Fin.val) : marks x=boolWords (fun v => decide (v∈right)) := by
  have hlen : (marks x).length=n := by
    unfold marks
    have aux (is : List Nat) (s : List Nat) : (is.foldl (markStep x) s).length=s.length := by
      induction is generalizing s with
      | nil => rfl
      | cons i is ih => rw [List.foldl_cons,ih,markStep,List.length_set]
    rw [aux,List.length_replicate,hn]
  apply List.ext_getElem
  · simp [hlen,boolWords]
  · intro i hi hj
    let v : Fin x.1 := ⟨i,by omega⟩
    have he := marks_exact x hcap v
    rw [hr] at he
    have hm : i∈right.map Fin.val ↔ (⟨i,by simpa [boolWords] using hj⟩ : Fin n)∈right := by
      simp only [List.mem_map]
      constructor
      · rintro ⟨u,hu,he⟩; exact (Fin.ext he : u=⟨i,_⟩) ▸ hu
      · intro hu; exact ⟨_,hu,rfl⟩
    change Coordinates.read (marks x) i=if i∈right.map Fin.val then 1 else 0 at he
    rw [if_congr hm rfl rfl] at he
    simpa [boolWords,Coordinates.read,hi] using he

-- Sketch: Each updated removal entry is the Boolean union
-- with the fair cut intersected with the actual parent.
theorem removed_exact (w : Fin n → Nat) (on r b : Fin n → Bool) :
    removedTable (source w on r,boolWords b)=boolWords (fun v => r v || (on v && b v)) := by
  apply List.ext_getElem
  · simp [removedTable,source,LocalFlagsWords.n,boolWords]
  · intro i hi hj
    let v : Fin n := ⟨i,by simpa [boolWords] using hj⟩
    simp only [removedTable,List.getElem_map,List.getElem_range,boolWords,List.getElem_ofFn,removedNext]
    change (if Coordinates.read (boolWords r) v.val ≠ 0 ∨ Coordinates.read (boolWords on) v.val ≠ 0 ∧ Coordinates.read (boolWords b) v.val ≠ 0 then 1 else 0)=(if r v || (on v && b v) then 1 else 0)
    simp only [bool_read]
    cases hr : r v <;> cases ho : on v <;> cases hb : b v <;> simp [hr,ho,hb]

-- Sketch: The matching target is the original degree on
-- active, left and surviving vertices, and zero elsewhere.
-- Its denominator is multiplied by twenty-four externally.
theorem targets_exact (w : Fin n → Nat) (on r b a right : Fin n → Bool) :
    targets ((source w on r,boolWords b),boolWords a,boolWords right)=
      List.ofFn (fun v => if a v && !right v && !(on v && b v) then w v else 0) := by
  apply List.ext_getElem
  · simp [targets,source,LocalFlagsWords.n]
  · intro i hi hj
    let v : Fin n := ⟨i,by simpa using hj⟩
    simp only [targets,List.getElem_map,List.getElem_range,List.getElem_ofFn,targetCell]
    change (if Coordinates.read (boolWords a) v.val ≠ 0 ∧ Coordinates.read (boolWords right) v.val=0 ∧ ¬(Coordinates.read (boolWords on) v.val ≠ 0 ∧ Coordinates.read (boolWords b) v.val ≠ 0) then Coordinates.read (List.ofFn w) v.val else 0)=(if a v && !right v && !(on v && b v) then w v else 0)
    simp only [bool_read]
    cases ha : a v <;> cases hr : right v <;> cases ho : on v <;> cases hb : b v <;> simp [ha,hr,ho,hb,Coordinates.read,v.isLt]

end BlockFlow.Impl.CMGGame.LocalFlagsWords

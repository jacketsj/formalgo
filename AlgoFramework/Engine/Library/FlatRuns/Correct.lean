import Engine.Library.FlatRuns.Plan

/-! Exact frequencies of the sparse sorted run table.
Each original key has the rank assigned by the checked dictionary
and the dense histogram counts exactly its original occurrences. -/

namespace Engine.Library.FlatRuns
open Engine Engine.Library

/-- Indexed reads across an exactly sized list recover the list. -/
-- Sketch: Compare every position in the common finite length.
theorem read_range {A : Type} [Inhabited A] (xs : List A) :
    (List.range xs.length).map (Coordinates.read xs)=xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [Coordinates.read,List.getElem?_eq_getElem hi']

/-- Every final dictionary rank has precisely the multiplicity of
its key in the original source array. -/
-- Sketch: The rank relation and strict dictionary order give a
-- predicate equivalence at every original position. Count the
-- two equivalent predicates on the common finite index range.
theorem rank_count (x : Input) {ys rs : List ℕ}
    (h : Compression.Ready (len x) (key x) [] ys rs) (i : Fin ys.length) :
    rs.count i.val=x.2.count ys[i.val] := by
  have hread : (List.range x.2.length).map (Coordinates.read rs)=rs := by
    rw [←show rs.length=x.2.length from h.size]
    exact read_range rs
  calc
    _ = ((List.range x.2.length).map (Coordinates.read rs)).count i.val := by rw [hread]
    _ = ((List.range x.2.length).map (Coordinates.read x.2)).count ys[i.val] := by
      rw [List.count_eq_countP,List.count_eq_countP,List.countP_map,List.countP_map]
      apply List.countP_congr
      intro j hj
      have hj' : j < len x := List.mem_range.mp hj
      obtain ⟨hr,hv⟩ := h.rank j hj' (by simp)
      have hc : Coordinates.read rs j=rs.getD j 0 := rfl
      have hkey : Coordinates.read x.2 j=key x j := rfl
      simp only [Function.comp_apply,beq_iff_eq,hc,hkey]
      constructor
      · intro he
        rw [he] at hv
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,
          Option.getD_some] using hv.symm
      · intro he
        rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr,Option.getD_some] at hv
        exact (List.getElem_inj h.sorted.nodup).mp hv
    _ = _ := by rw [read_range]

/-- The actually emitted run keys are strictly sorted, enumerate
exactly the original distinct keys, and each count is exact. -/
-- Sketch: Apply the existing final ranking invariant. Every
-- padded dictionary slot and actual histogram slot below the
-- distinct cursor is read exactly once by the final output pass.
theorem output_spec (x : Input) (hk : ∀ z∈x.2,z≤x.1) :
    ∃ ys : List ℕ, ys.Pairwise (· < ·) ∧
      (∀ z, z∈ys ↔ z∈x.2) ∧ output x=ys.map (fun z => (z,x.2.count z)) := by
  have hk' (i : ℕ) (hi : i<len x) : key x i≤x.1 := by
    unfold key Coordinates.read
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact hk _ (List.getElem_mem hi)
  obtain ⟨ys,rs,he,hr⟩ := Compression.compress_spec len Prod.fst key x hk'
  refine ⟨ys,hr.sorted,fun z => ?_,?_⟩
  · rw [hr.mem_iff]
    constructor
    · rintro ⟨i,hi,hz⟩
      rw [←hz]
      unfold key Coordinates.read
      rw [List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem hi
    · intro hz
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hz
      refine ⟨i,hi,?_⟩
      simp [key,Coordinates.read,List.getElem?_eq_getElem hi,he]
  · unfold output ranking
    rw [he]
    simp only [frequencies,Radix.padded]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i<ys.length := by simpa using hi
      simp only [List.getElem_map,List.getElem_range,resultEntry]
      congr 1
      · have h := Compression.padded_read (len x) ys i hi'
        change Coordinates.read (ys++List.replicate (len x-ys.length) 0) i=ys[i]
        rw [show Coordinates.read (ys++List.replicate (len x-ys.length) 0) i =
          (Radix.padded (len x) ys).2.getD i 0 from rfl,h,
          List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',Option.getD_some]
      · exact (counts_read (ys.length,rs) ⟨i,hi'⟩).trans (rank_count x hr ⟨i,hi'⟩)

end Engine.Library.FlatRuns

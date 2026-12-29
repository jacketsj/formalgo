import Engine.Library.FamilyTransposeCorrect
import Engine.Library.BucketTranspose

/-! # Finite source family and its represented inverse rows

Naturalizing a finite vertex label preserves membership, even
when the original row contains repeated vertices. The physical
inverse rows agree exactly with Buckets.transpose and can feed
the sparse hierarchy restriction directly.
-/

namespace Engine.Library.FamilyTranspose

open Engine

variable {n : Nat}

def finiteRows (rs : List (List (Fin n))) : List (List Nat) :=
  rs.map (List.map Fin.val)

def finiteSource (rs : List (List (Fin n))) : Input := source n (finiteRows rs)

theorem finite_valid (rs : List (List (Fin n))) : Valid n (finiteRows rs) := by
  intro r hr v hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact i.isLt

private theorem finRange_values (m : Nat) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

-- Sketch: Preserve source row positions and replace natural
-- vertex membership with the equivalent finite membership.
theorem inverseRows_finite (rs : List (List (Fin n))) :
    inverseRows n (finiteRows rs) =
      List.ofFn (fun v : Fin n =>
        ((List.finRange rs.length).filter (fun i => decide (v ∈ rs[i.val]))).map Fin.val) := by
  apply List.ext_getElem
  · simp [inverseRows]
  · intro i hi hj
    have hv : i < n := by simpa using hj
    let v : Fin n := ⟨i,hv⟩
    simp only [inverseRows,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [show (finiteRows rs).length = rs.length by simp [finiteRows],
      ← finRange_values rs.length,List.filter_map]
    congr 1
    apply List.filter_congr
    intro j hj
    change decide (v.val ∈ ((finiteRows rs)[j.val]?).getD []) =
      decide (v ∈ rs[j.val])
    have hj' : j.val < (finiteRows rs).length := by simpa [finiteRows] using j.isLt
    rw [List.getElem?_eq_getElem hj',Option.getD_some]
    simp only [finiteRows,List.getElem_map]
    apply Bool.decide_congr
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := List.mem_map.mp h
      have : u = v := Fin.ext he
      simpa [this] using hu
    · intro h
      exact List.mem_map.mpr ⟨v,h,rfl⟩

-- Sketch: Apply the exact transpose to the finite encoding and
-- identify its CSR rows with the original finite membership
-- filter. Repetitions have already been coalesced by FlatRuns.
theorem output_finite (rs : List (List (Fin n))) :
    (output (finiteSource rs)).2 =
      Segments.encode (List.ofFn (fun v : Fin n =>
        ((List.finRange rs.length).filter (fun i => decide (v ∈ rs[i.val]))).map Fin.val)) := by
  rw [finiteSource,output_eq _ _ (finite_valid rs),inverseRows_finite]

end Engine.Library.FamilyTranspose

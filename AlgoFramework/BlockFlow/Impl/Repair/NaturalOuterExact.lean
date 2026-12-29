import BlockFlow.Impl.Repair.NaturalOuterWords
import BlockFlow.Impl.CMGPrep.NaturalWeightsExact
import BlockFlow.Impl.Repair.Outer

/-! The physical boundary-degree table identifies the same
selected internal edges and survivor vertices as the exact
rational repair source. Its numerators retain the original
shared denominator. -/

namespace BlockFlow.Impl.Repair.NaturalOuterWords

open Engine BlockFlow.Spec BlockFlow.Gen CMGPrep.NaturalDegree

variable {n m : Nat} (G : Digraph n m)

def source (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on removed : Fin n → Bool) : Source :=
  (CMGPrep.NaturalWeightsWords.source G D c P on,List.ofFn (fun v => if removed v then 1 else 0))

-- Sketch: Original compact endpoints read the same two
-- membership bits and the same removed-cut crossing.
theorem selected_eq (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on r : Fin n → Bool) (e : Fin m) :
    selected (source G D c P on r) e.val=if Repair.selected G on r e then 1 else 0 := by
  have ht := (G.tail e).isLt
  have hh := (G.head e).isLt
  unfold selected Repair.selected
  simp only [source,CMGPrep.NaturalWeightsWords.source,CMGPrep.NaturalWeightsWords.ends,CMGPrep.NaturalWeightsWords.member,CMGPrep.NaturalWeightsWords.parent,Coordinates.read,List.getElem?_ofFn,e.isLt,ht,hh,dif_pos,Option.getD_some]
  cases on (G.tail e) <;> cases on (G.head e) <;> cases r (G.tail e) <;> cases r (G.head e) <;> simp

theorem mask_eq (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on r : Fin n → Bool) :
    mask (source G D c P on r)=List.ofFn (fun e => if Repair.selected G on r e then 1 else 0) := by
  apply List.ext_getElem
  · simp [mask,source,CMGPrep.NaturalWeightsWords.source,CMGPrep.NaturalWeightsWords.m]
  · intro i hi hj
    simp [mask,selected_eq G D c P on r ⟨i,by simpa using hj⟩]

-- Sketch: The exact selected degree scan produces the
-- boundary numerators. Masking its entries and dividing
-- by the common grid gives the scalar survivor table.
theorem outer_exact (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on r : Fin n → Bool) :
    ∃ a, evalRat (outerM G (numValue D ∘ c) on r)=some a ∧
      (output (source G D c P on r)).2.map (numValue D)=List.ofFn a := by
  let x := source G D c P on r
  let z := (x,(NaturalDegreeWords.output (CMGPrep.NaturalWeightsWords.degreeInput x.1 (mask x))).2)
  have he : CMGPrep.NaturalWeightsWords.degreeInput x.1 (mask x)=CMGPrep.NaturalDegree.source G c (Repair.selected G on r) := by unfold x; rw [mask_eq]; rfl
  obtain ⟨a,ha,hdeg⟩ := CMGPrep.NaturalDegree.output_exact G D c (Repair.selected G on r)
  have hz : z.2.map (numValue D)=List.ofFn a := by unfold z; rw [he]; exact hdeg
  let o (v : Fin n) := if on v && !r v then a v else 0
  refine ⟨o,?_,?_⟩
  · unfold outerM
    rw [evalRat_bind,ha]
    rfl
  · change (outer z).map (numValue D)=List.ofFn o
    apply List.ext_getElem
    · simp [outer,z,x,source,CMGPrep.NaturalWeightsWords.source,CMGPrep.NaturalWeightsWords.n]
    · intro i hi hj
      let v : Fin n := ⟨i,by simpa using hj⟩
      have hread := CMGPrep.NaturalWeightsWords.read_eq hz v
      have hmem : CMGPrep.NaturalWeightsWords.member z.1.1 i ∧ Coordinates.read z.1.2 i=0 ↔ (on v && !r v)=true := by
        change CMGPrep.NaturalWeightsWords.member x.1 i ∧ Coordinates.read x.2 i=0 ↔ _
        have hi' : i<n := v.isLt
        simp [x,source,CMGPrep.NaturalWeightsWords.source,CMGPrep.NaturalWeightsWords.member,CMGPrep.NaturalWeightsWords.parent,Coordinates.read,hi',v]
      simp only [List.getElem_map,outer,List.getElem_range,List.getElem_ofFn,cell]
      change numValue D (if CMGPrep.NaturalWeightsWords.member z.1.1 i ∧ Coordinates.read z.1.2 i=0 then Coordinates.read z.2 i else 0)=o v
      by_cases hv : (on v && !r v)=true
      · rw [if_pos (hmem.mpr hv),hread]; exact (if_pos hv).symm
      · rw [if_neg (fun hh => hv (hmem.mp hh))]; change numValue D 0 = if (on v && !r v)=true then a v else 0; rw [if_neg hv]; simp [numValue]

end BlockFlow.Impl.Repair.NaturalOuterWords

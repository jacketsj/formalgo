import BlockFlow.Impl.CMGGame.LocalCutExact
import BlockFlow.Impl.CMGPrep.RawFlowWordLink

/-! The source matching row targets read the represented active,
right and fair-cut columns. The fair cut may include the three
auxiliary terminal bits, which lie outside the original vertex scan. -/

namespace BlockFlow.Impl.CMGGame.LocalFlagsWords
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Impl.Fair
open BlockFlow.Impl.CMGPrep.RawFlowWordLink

variable {n m : Nat}

-- Sketch: A blocked flag clips the actual fair cut to parent membership.
theorem blocked_fair (w : Fin n → Nat) (on r : Fin n → Bool) (f : FairData ℚ n m) (v : Fin n) :
    blocked (source w on r,SweepWords.marks f.cut) v.val ↔ f.blocked on v=true := by
  unfold blocked FairData.blocked
  change Coordinates.read (boolWords on) v.val≠0 ∧ Coordinates.read (SweepWords.marks f.cut) v.val≠0 ↔ _
  rw [bit_read,fair_cut_read]
  by_cases h₁ : on v=true <;> by_cases h₂ : f.cut[(Fin.castAdd 3 v).val]=true <;> simp [h₁,h₂]

theorem blocked_column (w : Fin n → Nat) (on r : Fin n → Bool) (f : FairData ℚ n m) :
    (List.range n).map (fun i=>if blocked (source w on r,SweepWords.marks f.cut) i then 1 else 0)=
      boolWords (f.blocked on) := by
  apply List.ext_getElem
  · simp [boolWords]
  · intro i hi hj
    let v : Fin n := ⟨i,by simpa [boolWords] using hj⟩
    simp only [List.getElem_map,List.getElem_range,boolWords,List.getElem_ofFn]
    change (if blocked (source w on r,SweepWords.marks f.cut) v.val then 1 else 0)=(if f.blocked on v then 1 else 0)
    exact if_congr (blocked_fair w on r f v) rfl rfl

-- Sketch: Surviving left targets are the actual degree on active
-- vertices outside the selected right side and clipped fair cut.
theorem targets_fair (w : Fin n → Nat) (on r a b : Fin n → Bool) (f : FairData ℚ n m) :
    targets ((source w on r,SweepWords.marks f.cut),boolWords a,boolWords b)=
      List.ofFn (fun v => if a v && !b v && !(f.blocked on v) then w v else 0) := by
  apply List.ext_getElem
  · simp [targets,source,LocalFlagsWords.n]
  · intro i hi hj
    let v : Fin n := ⟨i,by simpa using hj⟩
    simp only [targets,List.getElem_map,List.getElem_range,List.getElem_ofFn,targetCell]
    change (if Coordinates.read (boolWords a) v.val≠0 ∧ Coordinates.read (boolWords b) v.val=0 ∧
      ¬blocked (source w on r,SweepWords.marks f.cut) v.val then Coordinates.read (List.ofFn w) v.val else 0)=
      (if a v && !b v && !(f.blocked on v) then w v else 0)
    simp only [blocked_fair,bit_read,zero_read]
    have he : Coordinates.read (List.ofFn w) v.val=w v := by simp [Coordinates.read,v.isLt]
    rw [he]
    by_cases ha : a v=true <;> by_cases hb : b v=true <;> by_cases hc : f.blocked on v=true <;> simp [ha,hb,hc]

end BlockFlow.Impl.CMGGame.LocalFlagsWords

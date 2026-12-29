import BlockFlow.Impl.CMGGame.LocalMarkExact
import BlockFlow.Impl.Fair.SweepWords
import BlockFlow.Impl.Repair.Split

/-! A fair cut contains three extra terminal bits. The checked
local union and target masks consult only the original vertices,
and the returned split observes the new local Boolean array. -/

namespace BlockFlow.Impl.CMGGame.LocalFlagsWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Fair

variable {n m : Nat}

-- Sketch: Reading an original vertex from the full auxiliary mask
-- returns its canonical bit, including the extra terminal suffix.
theorem fair_cut_read (f : FairData ℚ n m) (v : Fin n) :
    Coordinates.read (SweepWords.marks f.cut) v.val=if f.cut[(Fin.castAdd 3 v).val] then 1 else 0 := by
  have hv : v.val<n+3 := by omega
  simp [SweepWords.marks,Coordinates.read,hv]

-- Sketch: The first n entries of the fair cut are exactly the
-- clipped original-vertex tests used in the source repair.
theorem removed_fair (w : Fin n → Nat) (on r : Fin n → Bool) (f : FairData ℚ n m) :
    removedTable (source w on r,SweepWords.marks f.cut)=boolWords (fun v => r v || f.blocked on v) := by
  apply List.ext_getElem
  · simp [removedTable,source,LocalFlagsWords.n,boolWords]
  · intro i hi hj
    let v : Fin n := ⟨i,by simpa [boolWords] using hj⟩
    simp only [removedTable,List.getElem_map,List.getElem_range,boolWords,List.getElem_ofFn,removedNext]
    change (if Coordinates.read (boolWords r) v.val≠0 ∨
      Coordinates.read (boolWords on) v.val≠0 ∧ Coordinates.read (SweepWords.marks f.cut) v.val≠0 then 1 else 0)=(if r v || f.blocked on v then 1 else 0)
    rw [fair_cut_read]
    simp only [bool_read,FairData.blocked]
    by_cases h₁ : r v=true <;> by_cases h₂ : on v=true <;> by_cases h₃ : f.cut[(Fin.castAdd 3 v).val]=true <;> simp [h₁,h₂,h₃]

-- Sketch: The source advance and repair materialize the same
-- union; their subsequent indexed reads return those entries.
theorem advance_mask (s : State ℚ n m) (a : Fin n → Bool) (r : BlockFlow.Impl.Shortcut.DecompositionReply ℚ n) :
    (s.advance a r).removedBit=(fun v => s.removedBit v || a v) := by
  funext v
  simp [State.advance,State.removedBit,Method.readVector]

theorem repair_mask (s : State ℚ n m) (f : FairData ℚ n m) (on : Fin n → Bool) :
    Method.readVector (BlockFlow.Impl.Repair.repaired s f on).mask=(fun v => s.removedBit v || f.blocked on v) := by
  funext v
  simp [BlockFlow.Impl.Repair.repaired,Method.readVector]

end BlockFlow.Impl.CMGGame.LocalFlagsWords

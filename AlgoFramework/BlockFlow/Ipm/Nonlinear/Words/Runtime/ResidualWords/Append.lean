import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords

namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Residual
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

/-! Append the computed prices to a supplied primal array. A separate
allocated concatenation copies each primitive record once, and its
linear work is included in the returned region's charge. -/
namespace Append

abbrev JoinInput := List Parts × List Parts

def joinLen (x : JoinInput) : Nat := x.1.length+x.2.length

def joinAt (x : JoinInput) (i : Nat) : Parts :=
  (if i<x.1.length then (Storage.read x.1 i).1 else (Storage.read x.2 (i-x.1.length)).1,
   if i<x.1.length then (Storage.read x.1 i).2 else (Storage.read x.2 (i-x.1.length)).2)

theorem join_eq (x : JoinInput) : (List.range (joinLen x)).map (joinAt x)=x.1++x.2 := by
  apply List.ext_getElem
  · simp [joinLen]
  · intro i hi hi'
    rw [List.getElem_map,List.getElem_range]
    by_cases h : i<x.1.length
    · rw [List.getElem_append_left h]
      simp [joinAt,h,Coordinates.read]
    · have hj : i-x.1.length<x.2.length := by simp [joinLen] at hi; omega
      rw [List.getElem_append_right (Nat.le_of_not_gt h)]
      simp [joinAt,h,Coordinates.read,List.getElem?_eq_getElem hj]

def joinPlan : Algorithm (fun x : JoinInput => (x,x.1++x.2)) :=
  (Algorithm.fillRows joinLen joinAt).congr (fun x => congrArg (fun y => (x,y)) (join_eq x))

abbrev AppendInput := Input × List Parts

def appendOutput (x : AppendInput) : List Parts := x.2++output x.1

def appendPlan : Algorithm (fun x : AppendInput => (x,appendOutput x)) :=
  (((retainedPlan.first (List Parts)).thenDo
    ((joinPlan.first Input).prepare (fun y : (Input × List Parts) × List Parts =>
      ((y.2,y.1.2),y.1.1)))).map (fun y => ((y.2,y.1.1.1),y.1.2))).congr (fun _ => rfl)

def appendWork (x : AppendInput) : Nat := work x.1+3*(x.2.length+count x.1)+6

theorem append_cost (x : AppendInput) : appendPlan.cost x ≤ appendWork x := by
  have h := retained_cost x.1
  have hl : (output x.1).length=count x.1 := by simp [output,PriceTable.residuals,count]
  change retainedPlan.cost x.1+(1+(joinLen (x.2,output x.1)+1+
    (2*joinLen (x.2,output x.1)+3)))+1 ≤ _
  unfold joinLen appendWork
  dsimp only
  rw [hl]
  omega

instance : Growth appendWork := by
  letI : Growth (fun x : AppendInput => work x.1) := Growth.fst work
  letI : Growth (fun x : AppendInput => count x.1) := Growth.fst count
  unfold appendWork
  infer_instance

set_option maxHeartbeats 4000000 in
-- The temporary price array is local to this composed region.
noncomputable def appendRegion : VerifiedRegion (fun x : AppendInput => (x,appendOutput x)) :=
  verified_bounded(appendPlan,appendWork,append_cost)

theorem append_word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : AppendInput) (y : AppendInput × List Parts) => y=(x,appendOutput x)⟩
      (fun x => C*total appendWork x) := appendRegion.word
#machine_check append_word

theorem append_work_bits (x : AppendInput) (B W : Nat)
    (hlevel : ∀ j<count x.1, Dyadic.level (args (x.1,j)).1 (absNumerator (args (x.1,j)).2.2.2.1) ≤ B)
    (hraw : ∀ j<count x.1, absNumerator (priceRaw (args (x.1,j))) ≤ 2^W) :
    appendWork x ≤ 3*x.2.length+count x.1*(4*B+4*W+30)+11 := by
  have h := work_bits x.1 B W hlevel hraw
  unfold appendWork
  calc
    _ ≤ (count x.1*(4*B+4*W+27)+5)+3*(x.2.length+count x.1)+6 := by omega
    _ = _ := by ring

end Append

end BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidualWords

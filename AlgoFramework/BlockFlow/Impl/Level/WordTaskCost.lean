import BlockFlow.Impl.Level.WordTaskReplay

/-! Meter the represented DFS task expansion. The fees here are
the actual physical leaf, local visit and split charges, including
the countdown guard. Recursion follows the same retained data
and stable children as the existing exact task observation. -/
namespace BlockFlow.Impl.Level.WordController

open Engine

def leafCharge (vs : List Nat) : Nat := 2*vs.length+10

def visitCharge {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (p : Algorithm node) (d : Data) (vs : List Nat) : Nat :=
  3*vs.length+4+WordVisit.work p (d.1,d.2.1,vs)+
    (if (taskVisit node d vs).2.1≠1 then 2*vs.length+8 else 4*vs.length+15)+6

def taskCharge {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (p : Algorithm node) (s : TaskState) : Nat :=
  match s.2 with
  | [] => 0
  | t::_ => if t.2.1=0 ∨ t.1.isEmpty then leafCharge t.1 else visitCharge p s.1 t.1

def recursiveCharge {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (p : Algorithm node) : Nat → Data → List Nat → Nat → Nat → Nat
  | 0,_,vs,_,_ => leafCharge vs
  | fuel+1,d,vs,q,placeWord =>
      if vs.isEmpty then leafCharge vs else
      let z := taskVisit node d vs
      let d' := taskData d z
      let price := visitCharge p d vs
      if z.2.1≠1 then price else
      let kids := children d' (vs,fuel+1,q,placeWord) z.2
      let l := recursive node fuel d' kids.1.1 kids.1.2.2.1 kids.1.2.2.2
      price+recursiveCharge p fuel d' kids.1.1 kids.1.2.2.1 kids.1.2.2.2+
        if z.2.2.1=1 then recursiveCharge p fuel l kids.2.1 kids.2.2.2.1 kids.2.2.2.2
        else leafCharge kids.2.1

def finishCharge {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (p : Algorithm node) : List Task → Data → Nat
  | [],_ => 0
  | t::ts,d => recursiveCharge p t.2.1 d t.1 t.2.2.1 t.2.2.2+
    finishCharge p ts (recursive node t.2.1 d t.1 t.2.2.1 t.2.2.2)

def taskRemainingCharge {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (p : Algorithm node) (s : TaskState) := finishCharge p s.2 s.1

/-- One observed expansion pays exactly the corresponding
recursive charge, and leaves the remaining ordered tasks. -/
theorem expand_charge {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (p : Algorithm node) (s : TaskState) :
    taskCharge p s+taskRemainingCharge p (expand node s)=taskRemainingCharge p s := by
  rcases s with ⟨d,ts⟩
  cases ts with
  | nil => rfl
  | cons t ts =>
    rcases t with ⟨vs,k,q,placeWord⟩
    cases k with
    | zero => simp [taskCharge,taskRemainingCharge,expand,finishCharge,recursiveCharge,recursive]
    | succ k =>
      by_cases hv : vs.isEmpty
      · simp [taskCharge,taskRemainingCharge,expand,finishCharge,recursiveCharge,recursive,hv]
      · simp only [taskCharge,taskRemainingCharge,expand,reduceCtorEq,false_or,hv,if_false,
          finishCharge,recursiveCharge,recursive,Nat.succ_ne_zero]
        split
        · rfl
        · dsimp only [children]
          split <;> simp [finishCharge,recursiveCharge,recursive,Nat.add_assoc]

end BlockFlow.Impl.Level.WordController

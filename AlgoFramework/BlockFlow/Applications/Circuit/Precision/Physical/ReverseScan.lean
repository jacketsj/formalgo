import BlockFlow.Applications.Circuit.Precision.Physical.ReverseGate
import BlockFlow.Applications.Circuit.Precision.Physical.ForwardScan

/-! The reverse controller retains the previously written forward
bank and updates two newly allocated banks in the reverse gate
order. Each contribution is accumulated at its actual address.
The fixed cap protects every changed cell, including on malformed
input and when both predecessor addresses coincide. -/
namespace BlockFlow.Applications.Circuit.Precision.Physical
open Engine Engine.FixedGrid FloatWords MachineKit.Control

abbrev ReverseData := Static × List Words
abbrev ReverseAcc := List Parts × List Parts
abbrev ReverseState := Scan.State ReverseData ReverseAcc

def bump (C : Nat) (a : List Parts) (i : Nat) (t : Parts) : List Parts :=
  a.set i (clampParts C (Engine.FixedGrid.add (Coordinates.read a i) t))

def backRequest (p : ReverseData) (a : ReverseAcc) (i : Nat) : BackReq :=
  let row := gateAt p.1 i
  (gridScale p.1,row.1,Coordinates.read p.2 row.2.1,
    Coordinates.read p.2 row.2.2.1,Coordinates.read a.1 i)

def applyContrib (C : Nat) (row : Row) (a : ReverseAcc) (v : Contributions) : ReverseAcc :=
  if v.1=1 then (a.1,bump C a.2 row.2.1 v.2.1) else
  if v.1=2 then (bump C (bump C a.1 row.2.1 v.2.1) row.2.2.1 v.2.2,a.2) else a

def reverseWrite (p : ReverseData) (a : ReverseAcc) (i : Nat) : ReverseAcc :=
  applyContrib (magnitudeCap p.1) (gateAt p.1 i) a (backEval (backRequest p a i))

def reverseTick : ReverseState → ReverseState := Scan.reverseTick reverseWrite

def reversePrepare (s : ReverseState) : BackReq × ReverseState :=
  (backRequest s.1 s.2.1 (s.2.2-1),s)

abbrev Finish := Contributions × ReverseState

def finishGradient (x : Finish) : ReverseState :=
  let s := x.2
  let row := gateAt s.1.1 (s.2.2-1)
  (s.1,(s.2.1.1,bump (magnitudeCap s.1.1) s.2.1.2 row.2.1 x.1.2.1),s.2.2-1)

def finishAdjoints (x : Finish) : ReverseState :=
  let s := x.2
  let row := gateAt s.1.1 (s.2.2-1)
  let C := magnitudeCap s.1.1
  (s.1,(bump C (bump C s.2.1.1 row.2.1 x.1.2.1) row.2.2.1 x.1.2.2,s.2.1.2),s.2.2-1)

def finishNone (x : Finish) : ReverseState :=
  (x.2.1,x.2.2.1,x.2.2.2-1)

def reverseFinish (x : Finish) : ReverseState :=
  if x.1.1=1 then finishGradient x else if x.1.1=2 then finishAdjoints x else finishNone x

noncomputable def finishRegion : VerifiedRegion reverseFinish :=
  VerifiedRegion.branch (fun x : Finish => x.1.1=1) (compile_checked_probe(fun x : Finish => x.1.1=1))
    (verified_action(finishGradient))
    (VerifiedRegion.branch (fun x : Finish => x.1.1=2) (compile_checked_probe(fun x : Finish => x.1.1=2))
      (verified_action(finishAdjoints)) (verified_action(finishNone)))

noncomputable def reverseTickRegion : VerifiedRegion reverseTick :=
  (((verified_action(reversePrepare)).thenDo (backRegion.first ReverseState)).thenDo
    finishRegion).congr (fun s => by simp only [reverseFinish,finishGradient,finishAdjoints,
      finishNone,reverseTick,Scan.reverseTick,reverseWrite,applyContrib,reversePrepare]; split_ifs <;> rfl)

theorem bump_live {M C : Nat} {a : List Parts} (ha : SizeOK M a) (hc : C < M)
    (i : Nat) (t : Parts) : SizeOK M (bump C a i t) :=
  SizeOK.rowSet ha (clampParts_size _ _ _ hc)

theorem apply_live {M C : Nat} (row : Row) (a : ReverseAcc) (v : Contributions)
    (ha : SizeOK M a) (hc : C < M) : SizeOK M (applyContrib C row a v) := by
  obtain ⟨ha,hz⟩ := SizeOK.pair_iff.mp ha
  unfold applyContrib
  split
  · exact SizeOK.pair_iff.mpr ⟨ha,bump_live hz hc _ _⟩
  split
  · exact SizeOK.pair_iff.mpr ⟨bump_live (bump_live ha hc _ _) hc _ _,hz⟩
  · exact SizeOK.pair_iff.mpr ⟨ha,hz⟩

theorem reverse_tick_live (M : Nat) (s : ReverseState) (h : SizeOK M s) :
    SizeOK M (reverseTick s) := by
  obtain ⟨hp,ha⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hv,hn⟩ := SizeOK.pair_iff.mp ha
  have hc := static_cap_size (SizeOK.pair_iff.mp hp).1
  exact SizeOK.pair_iff.mpr ⟨hp,SizeOK.pair_iff.mpr ⟨apply_live _ _ _ hv hc,
    SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hn))⟩⟩

noncomputable def reverseProbe : CheckedProbe
    (Countdown.more (Scan.remaining (P := ReverseData) (A := ReverseAcc)) Scan.flag) :=
  compile_checked_probe(Countdown.more (Scan.remaining (P := ReverseData) (A := ReverseAcc)) Scan.flag)

noncomputable def reverseLoop : VerifiedRegion
    (Countdown.output Scan.remaining Scan.flag reverseTick) :=
  Scan.region reverseTick reverseTickRegion reverseProbe (fun _ => rfl) reverse_tick_live

def initialAdjoints (p : ReverseData) : List Parts :=
  (List.replicate (gateCount p.1) (0,0)).set (outputIndex p.1) (gridScale p.1,0)

def reverseStart (p : ReverseData) : ReverseState :=
  (p,(initialAdjoints p,List.replicate (inputCount p.1) (0,0)),gateCount p.1)

def allocateAdjoints : Algorithm (fun p : ReverseData => (p,initialAdjoints p)) :=
  ((Algorithm.appendRowsDefault Parts (fun p : ReverseData => gateCount p.1)).map
    (fun x => (x.1,x.2.set (outputIndex x.1.1) (gridScale x.1.1,0)))).congr (fun _ => rfl)

def allocateGradients : Algorithm (fun x : ReverseData × List Parts =>
    (x.1,(x.2,List.replicate (inputCount x.1.1) (0,0)),gateCount x.1.1)) :=
  ((Algorithm.appendRowsDefault Parts (fun x : ReverseData × List Parts => inputCount x.1.1)).map
    (fun x => (x.1.1,(x.1.2,x.2),gateCount x.1.1.1))).congr (fun _ => rfl)

def allocateReverse : Algorithm reverseStart := (allocateAdjoints.thenDo allocateGradients).congr
  (fun _ => rfl)
def reverseAllocationWork (p : ReverseData) : Nat := gateCount p.1+inputCount p.1+4
instance : Growth reverseAllocationWork := by unfold reverseAllocationWork gateCount inputCount; infer_instance

theorem allocate_reverse_cost (p : ReverseData) : allocateReverse.cost p ≤ reverseAllocationWork p := by
  change gateCount p.1+2+(inputCount p.1+2) ≤ _
  unfold reverseAllocationWork
  omega

noncomputable def reverseAllocationRegion : VerifiedRegion reverseStart :=
  verified_bounded(allocateReverse,reverseAllocationWork,allocate_reverse_cost)

def reverseOutput (p : ReverseData) : ReverseData × List Parts :=
  let s := Countdown.output Scan.remaining Scan.flag reverseTick (reverseStart p)
  (s.1,s.2.1.2)

noncomputable def reverseRegion : VerifiedRegion reverseOutput :=
  ((reverseAllocationRegion.thenDo reverseLoop).thenDo
    (verified_action(fun s : ReverseState => (s.1,s.2.1.2)))).congr (fun _ => rfl)

end BlockFlow.Applications.Circuit.Precision.Physical

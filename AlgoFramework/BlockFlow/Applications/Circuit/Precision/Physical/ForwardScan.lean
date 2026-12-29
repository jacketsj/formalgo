import BlockFlow.Applications.Circuit.Precision.Physical.ForwardGate
import BlockFlow.Applications.Circuit.Precision.Physical.Scan
import Engine.PlanAllocation
import MachineKit.RowChanges

/-! Allocate one forward table and write one scalar result per
gate. The source row and both operands are gathered by index.
The retained frame shares the immutable gate and input arrays,
and the only mutable array is updated at the current gate index.
A supplied magnitude cap bounds every written word, including
on arbitrary malformed gate sequences.
-/
namespace BlockFlow.Applications.Circuit.Precision.Physical

open Engine MachineKit.Control FloatWords Engine.Coordinates

abbrev ForwardState := Scan.State Static (List Words)

def gateRequest (p : Static) (a : List Words) (i : Nat) : GateReq :=
  let row := gateAt p i
  (gridScale p,row.1,row.2.2.2,Coordinates.read p.2.1 row.2.1,
    Coordinates.read a row.2.1,Coordinates.read a row.2.2.1)

def forwardWrite (p : Static) (a : List Words) (i : Nat) : List Words :=
  a.set i (clampWord (magnitudeCap p) (gateEval (gateRequest p a i)))

def forwardTick : ForwardState → ForwardState := Scan.forwardTick gateCount forwardWrite

def currentForward (s : ForwardState) : Nat := gateCount s.1-s.2.2

def forwardPrepare (s : ForwardState) : GateReq × ForwardState :=
  (gateRequest s.1 s.2.1 (currentForward s),s)

def forwardFinish (x : Words × ForwardState) : ForwardState :=
  let s := x.2
  (s.1,s.2.1.set (currentForward s) (clampWord (magnitudeCap s.1) x.1),s.2.2-1)

noncomputable def forwardTickRegion : VerifiedRegion forwardTick :=
  (((verified_action(forwardPrepare)).thenDo (gateRegion.first ForwardState)).thenDo
    (verified_action(forwardFinish))).congr (fun _ => rfl)

theorem clampParts_size (C M : Nat) (p : Engine.FixedGrid.Parts) (hc : C < M) :
    SizeOK M (clampParts C p) :=
  SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hc),
    SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hc)⟩

theorem clampWord_size (C M : Nat) (w : Words) (hc : C < M) : SizeOK M (clampWord C w) :=
  SizeOK.pair_iff.mpr ⟨clampParts_size C M w.1 hc,
    SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hc)⟩

theorem static_cap_size {M : Nat} {p : Static} (hp : SizeOK M p) :
    magnitudeCap p < M :=
  SizeOK.nat_iff.mp (SizeOK.pair_iff.mp
    (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hp).1).2).2).1

theorem forward_tick_live (M : Nat) (s : ForwardState) (h : SizeOK M s) :
    SizeOK M (forwardTick s) := by
  obtain ⟨hp,ha⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hv,hn⟩ := SizeOK.pair_iff.mp ha
  have hcap := static_cap_size hp
  refine SizeOK.pair_iff.mpr ⟨hp,SizeOK.pair_iff.mpr ⟨?_,?_⟩⟩
  · exact SizeOK.rowSet hv (clampWord_size _ _ _ hcap)
  · exact SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hn))

noncomputable def forwardProbe : CheckedProbe
    (Countdown.more (Scan.remaining (P := Static) (A := List Words)) Scan.flag) :=
  compile_checked_probe(Countdown.more (Scan.remaining (P := Static) (A := List Words)) Scan.flag)

noncomputable def forwardLoop : VerifiedRegion
    (Countdown.output Scan.remaining Scan.flag forwardTick) :=
  Scan.region forwardTick forwardTickRegion forwardProbe (fun _ => rfl) forward_tick_live

def forwardStart (p : Static) : ForwardState :=
  (p,List.replicate (gateCount p) zeroWord,gateCount p)

def allocateForward : Algorithm forwardStart :=
  ((Algorithm.appendRowsDefault Words gateCount).map (fun x => (x.1,x.2,gateCount x.1))).congr
    (fun _ => rfl)

def allocationWork (p : Static) : Nat := gateCount p+2
instance : Growth allocationWork := by unfold allocationWork gateCount; infer_instance

theorem allocate_cost (p : Static) : allocateForward.cost p ≤ allocationWork p := by rfl

noncomputable def allocationRegion : VerifiedRegion forwardStart :=
  verified_bounded(allocateForward,allocationWork,allocate_cost)

def forwardOutput (p : Static) : Static × List Words :=
  let s := Countdown.output Scan.remaining Scan.flag forwardTick (forwardStart p)
  (s.1,s.2.1)

noncomputable def forwardRegion : VerifiedRegion forwardOutput :=
  ((allocationRegion.thenDo forwardLoop).thenDo
    (verified_action(fun s : ForwardState => (s.1,s.2.1)))).congr (fun _ => rfl)

theorem forward_output_eq (p : Static) :
    forwardOutput p =
      (p,(List.range (gateCount p)).foldl (forwardWrite p) (List.replicate (gateCount p) zeroWord)) := by
  simp only [forwardOutput,Countdown.output,forwardStart,Scan.remaining,forwardTick]
  rw [Scan.forward_run _ _ _ _ _ le_rfl]
  simp [List.range_eq_range']

end BlockFlow.Applications.Circuit.Precision.Physical

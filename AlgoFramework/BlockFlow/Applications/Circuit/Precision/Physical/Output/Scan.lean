import BlockFlow.Applications.Circuit.Precision.Physical.Contract

/-! Rescale each accumulated normalized adjoint against the stored
output value and its own represented input. Allocate the signed
output bank once. The retained frame is immutable and the body
performs a fixed-size scalar request and one addressed write. -/
namespace BlockFlow.Applications.Circuit.Precision.Physical

open Engine Engine.FixedGrid FloatWords MachineKit.Control

abbrev OutputData := ReverseData × List Parts
abbrev OutputState := Scan.State OutputData (List SignedWords)

def outputCount (p : OutputData) : Nat := inputCount p.1.1

def readValue (p : OutputData) : Words :=
  Coordinates.read p.1.2 (outputIndex p.1.1)

def rescaleRequest (p : OutputData) (i : Nat) : RescaleInput :=
  (precision p.1.1,gridScale p.1.1,readValue p,Coordinates.read p.2 i,
    Coordinates.read p.1.1.2.1 i)

def clampSigned (C : Nat) (w : SignedWords) : SignedWords :=
  (min C w.1,clampWord C w.2)

def outputCell (p : OutputData) (i : Nat) : SignedWords :=
  clampSigned (magnitudeCap p.1.1) (rescaleWords (rescaleRequest p i))

def outputTick : OutputState → OutputState :=
  Scan.forwardTick outputCount (fun p a i => a.set i (outputCell p i))

def outputPrepare (s : OutputState) : RescaleInput × OutputState :=
  (rescaleRequest s.1 (outputCount s.1 - s.2.2),s)

def outputFinish (x : SignedWords × OutputState) : OutputState :=
  let s := x.2
  (s.1,s.2.1.set (outputCount s.1-s.2.2) (clampSigned (magnitudeCap s.1.1.1) x.1),s.2.2-1)

noncomputable def outputTickRegion : VerifiedRegion outputTick :=
  (((verified_action(outputPrepare)).thenDo (rescaleRegion.first OutputState)).thenDo
    (verified_action(outputFinish))).congr (fun _ => rfl)

theorem clampSigned_size (C M : Nat) (w : SignedWords) (hc : C < M) :
    SizeOK M (clampSigned C w) :=
  SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hc),
    clampWord_size _ _ _ hc⟩

theorem output_tick_live (M : Nat) (s : OutputState) (h : SizeOK M s) :
    SizeOK M (outputTick s) := by
  obtain ⟨hp,ha⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hv,hn⟩ := SizeOK.pair_iff.mp ha
  have hc := static_cap_size (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hp).1).1
  refine SizeOK.pair_iff.mpr ⟨hp,SizeOK.pair_iff.mpr ⟨?_,?_⟩⟩
  · exact SizeOK.rowSet hv (clampSigned_size _ _ _ hc)
  · exact SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hn))

noncomputable def outputProbe : CheckedProbe
    (Countdown.more (Scan.remaining (P := OutputData) (A := List SignedWords)) Scan.flag) :=
  compile_checked_probe(Countdown.more (Scan.remaining (P := OutputData) (A := List SignedWords)) Scan.flag)

noncomputable def outputLoop : VerifiedRegion
    (Countdown.output Scan.remaining Scan.flag outputTick) :=
  Scan.region outputTick outputTickRegion outputProbe (fun _ => rfl) output_tick_live

def outputStart (p : OutputData) : OutputState :=
  (p,List.replicate (outputCount p) default,outputCount p)

def allocateOutput : Algorithm outputStart :=
  ((Algorithm.appendRowsDefault SignedWords outputCount).map (fun x =>
    (x.1,x.2,outputCount x.1))).congr (fun _ => rfl)

def outputAllocationWork (p : OutputData) : Nat := outputCount p+2
instance : Growth outputAllocationWork := by unfold outputAllocationWork outputCount inputCount; infer_instance

theorem allocate_output_cost (p : OutputData) : allocateOutput.cost p ≤ outputAllocationWork p := by rfl

noncomputable def outputAllocationRegion : VerifiedRegion outputStart :=
  verified_bounded(allocateOutput,outputAllocationWork,allocate_output_cost)

def outputResult (p : OutputData) : Answer :=
  let s := Countdown.output Scan.remaining Scan.flag outputTick (outputStart p)
  (readValue s.1,s.2.1)

noncomputable def outputRegion : VerifiedRegion outputResult :=
  ((outputAllocationRegion.thenDo outputLoop).thenDo
    (verified_action(fun s : OutputState => (readValue s.1,s.2.1)))).congr (fun _ => rfl)

end BlockFlow.Applications.Circuit.Precision.Physical

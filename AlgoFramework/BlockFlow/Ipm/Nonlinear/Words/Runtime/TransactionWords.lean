import BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalPackedEmit
import BlockFlow.Ipm.Nonlinear.Words.Update.Word
import MachineKit.VerifiedRegionWork

/-! # Executable packed block transaction
The selected local response and the packed member/incidence tables
produce the sparse writes. The shared mutable state moves into the
existing vector scatter, which consumes those writes and updates the
stored norm and heap. The immutable static arrays remain available. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev PackedInput := LocalEmitWords.Packed.Input
abbrev Controls := Shape × Nat
abbrev Input := PackedInput × Controls
abbrev Retained := PriceTable × Nat × List Parts × List Members.Member × IncidentWords.Table × Controls
abbrev Emitted := (PackedInput × LocalEmitWords.Output) × Controls
abbrev Frame := Update.Input × Retained

def retain (x : Input) : Retained := (x.1.1,x.1.2.1,x.1.2.2.2.1,x.1.2.2.2.2.1,x.1.2.2.2.2.2,x.2)

def updateFrame (x : Emitted) : Frame :=
  let a := x.1.1
  let b := x.1.2
  ((x.2.1,x.2.2,b.1,b.2,a.2.2.1),retain (a,x.2))

def updateInput (x : Input) : Update.Input := (updateFrame ((x.1,LocalEmitWords.Packed.output x.1),x.2)).1

def output (x : Input) : Mutable × Retained := (Update.apply (updateInput x),retain x)

noncomputable def updateFrameRegion : VerifiedRegion updateFrame := verified_action(updateFrame)

noncomputable def region : VerifiedRegion output :=
  (((LocalEmitWords.Packed.region.first Controls).thenDo updateFrameRegion).thenDo
    (Update.region.first Retained)).congr (fun _ => rfl)

def work (x : Input) : Nat := LocalEmitWords.Packed.work x.1+Update.work (updateInput x)+1

theorem region_cost (x : Input) : region.plan.cost x=work x := by
  change LocalEmitWords.Packed.region.plan.cost x.1+1+Update.work (updateInput x)=_
  rw [LocalEmitWords.Packed.region_cost]
  unfold work
  omega

-- The real scatter input is exactly the emitted member and column
-- records. No snapshot copy of the mutable state is kept.
theorem updateInput_eq (x : Input) : updateInput x =
    (x.2.1,x.2.2,(LocalEmitWords.Packed.output x.1).1,(LocalEmitWords.Packed.output x.1).2,x.1.2.2.1) := rfl

theorem retained (x : Input) : (output x).2=retain x := rfl

theorem state_of (pt : PriceTable) (n : Nat) (z : Mutable) (ans : List Parts)
    (ms : List Members.Member) (cols : List Incident.Column) (a : Shape) (i : Nat) :
    (output ((pt,n,z,ans,ms,IncidentWords.tableOf cols),a,i)).1 =
      Update.apply (a,i,(LocalBlock.emit pt n (ms,cols) z ans).1,(LocalBlock.emit pt n (ms,cols) z ans).2,z) := by
  unfold output
  rw [updateInput_eq,LocalEmitWords.Packed.output_of]

theorem emitted_lengths (x : PackedInput) : (LocalEmitWords.Packed.output x).1.length=x.2.2.2.2.1.length ∧
    (LocalEmitWords.Packed.output x).2.1.length=IncidentWords.count (LocalEmitWords.Packed.incidentInput x) := by
  constructor
  · simp [LocalEmitWords.Packed.output,LocalEmitWords.output,LocalEmitWords.Packed.localInput,
      LocalEmitWords.Packed.reframe,MemberWords.output,Members.writes]
  · change (columnPatches x.1 x.2.1 _ _ x.2.2.1
      (PatchBatch.output (LocalEmitWords.Packed.batch x))).length=_
    simp only [columnPatches,List.length_map,PatchBatch.output]
    change (IncidentWords.output (LocalEmitWords.Packed.incidentInput x)).length=_
    simp [IncidentWords.output]

theorem work_eq (x : Input) : work x =
    2*IncidentWords.volume (LocalEmitWords.Packed.incidentInput x.1)+
    16*IncidentWords.count (LocalEmitWords.Packed.incidentInput x.1)+6*x.1.2.2.2.2.1.length+
    PatchBatch.work (LocalEmitWords.Packed.batch x.1)+
    IncidentWords.count (LocalEmitWords.Packed.incidentInput x.1)*(priceWriteWork x.2.1+4)+
    2*(x.2.1.2.2.1+1)+47 := by
  unfold work
  rw [LocalEmitWords.Packed.work_eq,updateInput_eq]
  unfold Update.work
  dsimp only
  rw [(emitted_lengths x.1).1,(emitted_lengths x.1).2]
  omega

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Mutable × Retained) => y=output x⟩ (fun x => C*total work x) := by
  obtain ⟨C,h⟩ := region.word
  exact ⟨C,by simpa only [show region.plan.cost=work from funext region_cost] using h⟩
#machine_check word

open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

variable {S : SaddleSystem} {D K n : Nat} {t : Trial S D K} {q : Precision t}

theorem buffers (x : Input) (h : Buffers S x.1.2.2.1) : Buffers S (output x).1 :=
  apply_buffers (updateInput x) h

/-- Exact state and observation law for a packed provider on its
canonical selected block. The cache invariant is preserved by the
same physical vector scatter whose source price is in `work`. -/
theorem live_of (t : Trial S D K) {n : Nat} (hs : 2^t.sampleBits≤n)
    (hc : 2^Correction.bits t≤n) {a : Layout} (ha : Config (t.grid n hs) n a)
    {pt : PriceTable} (hp : pt.Rep t n) {slot : LocalBlock.Slots S} {f : LocalBlock.Oracle}
    (hf : LocalBlock.Accurate (t.grid n hs) n a slot f)
    {z : Mutable} (hz : Runtime.Retained (t.grid n hs) n a (CacheRep (t.grid n hs) n) z)
    (hl : Live S n a z) (i : Fin S.q) :
    let y := (output ((pt,n,z,f z i.val,Members.table S n i (slot i),
      IncidentWords.tableOf (Incident.columns S n i (slot i))),(a.shape S.p S.q,i.val))).1
    Runtime.Retained (t.grid n hs) n a (CacheRep (t.grid n hs) n) y ∧
      (observe S n y).1=t.approx (observe S n z).1 (observe S n z).2 i ∧
      (∑ j, |(observe S n y).2 j-(S.blockStep (observe S n z).1 (observe S n z).2 i
        (t.approx (observe S n z).1 (observe S n z).2 i)).2 j|)≤(t.grid n hs).p := by
  dsimp only
  rw [state_of]
  have hr : Storage.read (LocalBlock.rows S n slot) i.val =
      (Members.table S n i (slot i),Incident.columns S n i (slot i)) := by
    simp [LocalBlock.rows,Storage.read,Coordinates.read,i.isLt]
  have h := LocalBlock.ready t hs hc ha hp hf z hz hl i
  dsimp only [LocalBlock.handler] at h
  rw [hr] at h
  obtain ⟨target,hvalid,hcover,hd⟩ := h
  have hstate := block_transaction hz.1 i _ _ ⟨target,hvalid⟩
  have hcache := hz.2.block_of_delta hz.1.toBuffers (a.shape S.p S.q) i _ _ target hvalid hcover hd
  exact ⟨⟨hstate.1,hcache⟩,hstate.2⟩

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionWords

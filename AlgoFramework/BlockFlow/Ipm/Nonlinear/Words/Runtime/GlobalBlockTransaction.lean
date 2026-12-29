import BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockSelect
import BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionWords
import MachineKit.VerifiedRegionWork

/-! # Selected transaction on retained global tables
Select exactly one block's primitive table slices, feed the already
supplied local response and shared mutable state to TransactionWords,
then discard local table copies. The original global table and static
price data remain available across the next selected tick. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTable.Transaction
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

/-- Static price table, grid, tree shape, evolving state, and already
computed local answer words for the selected block. -/
abbrev Context := PriceTable × Nat × Shape × Mutable × List Parts
abbrev Input := GlobalBlockTable.Input × Context
abbrev Selected := (GlobalBlockTable.Input × Local) × Context
abbrev Frame := TransactionWords.Input × Table
abbrev Executed := (Mutable × TransactionWords.Retained) × Table
abbrev Retained := GlobalBlockTable.Input × PriceTable × Nat × Shape × List Parts

def reframe (x : Selected) : Frame :=
  let d := x.1.2
  let c := x.2
  (((c.1,c.2.1,c.2.2.2.1,c.2.2.2.2,d.1,d.2),c.2.2.1,x.1.1.2),x.1.1.1)

def finish (x : Executed) : Mutable × Retained :=
  let k := x.1.2
  (x.1.1,(x.2,k.2.2.2.2.2.2),k.1,k.2.1,k.2.2.2.2.2.1,k.2.2.1)

def transactionInput (x : Input) : TransactionWords.Input :=
  (reframe ((x.1,GlobalBlockTable.output x.1),x.2)).1

def retain (x : Input) : Retained := (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.2)

def output (x : Input) : Mutable × Retained :=
  ((TransactionWords.output (transactionInput x)).1,retain x)

noncomputable def reframeRegion : VerifiedRegion reframe := verified_action(reframe)
noncomputable def finishRegion : VerifiedRegion finish := verified_action(finish)

noncomputable def region : VerifiedRegion output :=
  ((((GlobalBlockTable.region.first Context).thenDo reframeRegion).thenDo
    (TransactionWords.region.first Table)).thenDo finishRegion).congr (fun _ => rfl)

def work (x : Input) : Nat := GlobalBlockTable.work x.1+TransactionWords.work (transactionInput x)+2

theorem region_cost (x : Input) : region.plan.cost x=work x := by
  change GlobalBlockTable.work x.1+1+TransactionWords.region.plan.cost (transactionInput x)+1=_
  rw [TransactionWords.region_cost]
  unfold work
  omega

-- The emitted local tables and supplied answer feed precisely one
-- block transaction. The original global arrays are carried once.
theorem input_eq (x : Input) : transactionInput x =
    ((x.2.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,(GlobalBlockTable.output x.1).1,(GlobalBlockTable.output x.1).2),
      x.2.2.2.1,x.1.2) := rfl

theorem state_of (rows : List LocalBlock.Data) {i : Nat} (hi : i<rows.length)
    (pt : PriceTable) (n : Nat) (a : Shape) (z : Mutable) (ans : List Parts) :
    (output ((pack rows,i),pt,n,a,z,ans)).1 =
      Update.apply (a,i,(LocalBlock.emit pt n rows[i] z ans).1,(LocalBlock.emit pt n rows[i] z ans).2,z) := by
  unfold output
  rw [input_eq,GlobalBlockTable.output_of rows hi]
  exact TransactionWords.state_of pt n z ans rows[i].1 rows[i].2 a i

theorem work_of (rows : List LocalBlock.Data) {i : Nat} (hi : i<rows.length)
    (pt : PriceTable) (n : Nat) (a : Shape) (z : Mutable) (ans : List Parts) :
    work ((pack rows,i),pt,n,a,z,ans) =
      3*(rows[i].1.length+2*rows[i].2.length+(rows[i].2.map (fun c=>c.2.2.length)).sum)+25+
      TransactionWords.work ((pt,n,z,ans,rows[i].1,IncidentWords.tableOf rows[i].2),a,i)+2 := by
  unfold work
  rw [GlobalBlockTable.work_of rows hi,input_eq,GlobalBlockTable.output_of rows hi]

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Mutable × Retained) => y=output x⟩ (fun x => C*total work x) := by
  obtain ⟨C,h⟩ := region.word
  exact ⟨C,by simpa only [show region.plan.cost=work from funext region_cost] using h⟩
#machine_check word

open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

/-- The canonical globally packed table selects the actual trial's
member and incidence rows. The existing transaction's numerical and
cache preservation theorem then applies to the returned state. -/
theorem live_of {S : SaddleSystem} {D K n : Nat} (t : Trial S D K)
    (hs : 2^t.sampleBits≤n) (hc : 2^Correction.bits t≤n)
    {a : Layout} (ha : Config (t.grid n hs) n a) {pt : PriceTable} (hp : pt.Rep t n)
    {slot : LocalBlock.Slots S} {f : LocalBlock.Oracle}
    (hf : LocalBlock.Accurate (t.grid n hs) n a slot f)
    {z : Mutable} (hz : Runtime.Retained (t.grid n hs) n a (CacheRep (t.grid n hs) n) z)
    (hl : Live S n a z) (i : Fin S.q) :
    let y := (output ((pack (LocalBlock.rows S n slot),i.val),pt,n,a.shape S.p S.q,z,f z i.val)).1
    Runtime.Retained (t.grid n hs) n a (CacheRep (t.grid n hs) n) y ∧
      (observe S n y).1=t.approx (observe S n z).1 (observe S n z).2 i ∧
      (∑ j, |(observe S n y).2 j-(S.blockStep (observe S n z).1 (observe S n z).2 i
        (t.approx (observe S n z).1 (observe S n z).2 i)).2 j|)≤(t.grid n hs).p := by
  dsimp only
  have hi : i.val<(LocalBlock.rows S n slot).length := by simp [LocalBlock.rows,i.isLt]
  have he : (LocalBlock.rows S n slot)[i.val] =
      (Members.table S n i (slot i),Incident.columns S n i (slot i)) := by simp [LocalBlock.rows]
  have h : transactionInput ((pack (LocalBlock.rows S n slot),i.val),pt,n,a.shape S.p S.q,z,f z i.val)=
      ((pt,n,z,f z i.val,Members.table S n i (slot i),IncidentWords.tableOf (Incident.columns S n i (slot i))),
        a.shape S.p S.q,i.val) := by
    rw [input_eq,GlobalBlockTable.output_of _ hi,he]
  have heq : (output ((pack (LocalBlock.rows S n slot),i.val),pt,n,a.shape S.p S.q,z,f z i.val)).1 =
      (TransactionWords.output ((pt,n,z,f z i.val,Members.table S n i (slot i),
        IncidentWords.tableOf (Incident.columns S n i (slot i))),a.shape S.p S.q,i.val)).1 := by
    change (TransactionWords.output (transactionInput _)).1=_
    rw [h]
  rw [heq]
  exact TransactionWords.live_of t hs hc ha hp hf hz hl i

end BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTable.Transaction

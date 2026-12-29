import BlockFlow.Impl.BuildWords.RecordStorage
import Engine.Library.CSRLeadingEvents
import Engine.RationalResetPrefixScanWord

/-! Compute every column prefix in the ordered record table.
Insert one reset event per column in the index-only CSR, gather
the existing absolute values at the event indices, and run one
guarded mutable prefix scan. All original sparse tables remain
available for the final payload projection. -/

namespace BlockFlow.Impl.BuildWords.StoragePrefix
open Engine Engine.RationalWords Engine.Library MachineKit.Control Formalgo.Lib.IR

abbrev Input := Nat × RecordStorage.Output
abbrev PrefixCSR := List Nat × List Words
abbrev Output := RecordStorage.Output × Nat × PrefixCSR
-- The event CSR and its explicit physical cell count.
abbrev EventCSR := List Nat × List CSRLeadingEvents.Event
abbrev Prepared := Input × EventCSR × Nat
abbrev LeadSaved := Nat × RecordStorage.Input × RecordStorage.CSR
abbrev ScanSaved := RecordStorage.Output × List Nat

def colIndices (x : Input) : RecordStorage.CSR := x.2.2.2

def eventCount (e : EventCSR) : Nat := Coordinates.read e.1 (e.1.length-1)

def leadingStage (x : Input) : Prepared :=
  let e := (CSRLeadingEvents.output (colIndices x)).2
  (x,e,eventCount e)

def leadingPlan : Algorithm leadingStage :=
  ((CSRLeadingEvents.plan.first LeadSaved).prepare (fun x : Input =>
    (colIndices x,x.1,x.2.1,x.2.2.1))).map (fun z =>
      ((z.2.1,z.2.2.1,z.2.2.2,z.1.1),z.1.2,eventCount z.1.2))

def eventWord (z : Prepared) (i : Nat) : ResetPrefixScan.Event :=
  let e := Coordinates.read z.2.1.2 i
  (e.1,if e.1=0 then zero else (RecordStorage.record z.1.2.1 e.2).2.2.2)

def scanInput (z : Prepared) : ResetPrefixScan.Input :=
  (z.1.1,z.2.2,(List.range z.2.2).map (eventWord z))

def scanStage (z : Prepared) : Output :=
  let r := ResetPrefixScan.output (scanInput z)
  (z.1.2,r.1,z.2.1.1,r.2)

def scanPlan : Algorithm scanStage :=
  ((Algorithm.fillRows (fun z : Prepared => z.2.2) eventWord).thenDo
    ((ResetPrefixScan.plan.first ScanSaved).prepare (fun z : Prepared × List ResetPrefixScan.Event =>
      ((z.1.1.1,z.1.2.2,z.2),z.1.1.2,z.1.2.1.1)))).map
      (fun z => (z.2.1,z.1.1,z.2.2,z.1.2))

def output (x : Input) : Output := scanStage (leadingStage x)

def plan : Algorithm output := leadingPlan.thenDo scanPlan

def work (x : Input) : Nat :=
  CSRLeadingEvents.work (colIndices x)+3*(leadingStage x).2.2+8+
    ResetPrefixScan.work (scanInput (leadingStage x))

theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have hC := CSRMapLeadingPhysical.plan_cost CSRLeadingEvents.transform CSRLeadingEvents.leading (colIndices x)
  have hs := ResetPrefixScan.plan_cost (scanInput (leadingStage x))
  change (1+CSRLeadingEvents.plan.cost (colIndices x)+1)+
    ((leadingStage x).2.2+1+(2*(leadingStage x).2.2+3)+
      (1+ResetPrefixScan.plan.cost (scanInput (leadingStage x)))+1)≤_
  unfold work
  exact by
    change CSRLeadingEvents.plan.cost (colIndices x)≤CSRLeadingEvents.work (colIndices x) at hC
    omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

private theorem eventCount_eq (x : Input) :
    (leadingStage x).2.2=CSRMapLeading.total (colIndices x) := by
  unfold leadingStage eventCount CSRLeadingEvents.output CSRMapLeading.output CSRMapLeading.total
  rfl

instance : Growth work := by
  refine ⟨⟨500,3,fun x => ?_⟩⟩
  let T := inputMetric x+2
  have hT : 2≤T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hc := (WordMetric.nat_iff _ _).mp hx.1
  have hy := (WordMetric.prod_iff _ _ _).mp hx.2
  have hz := (WordMetric.prod_iff _ _ _).mp hy.2
  have hc' := (WordMetric.prod_iff _ _ _).mp hz.2
  have hr : (colIndices x).1.length≤T := ((WordMetric.list_iff _ _).mp hc'.1).1.trans (by unfold T; omega)
  have hp : (colIndices x).2.length≤T := ((WordMetric.list_iff _ _).mp hc'.2).1.trans (by unfold T; omega)
  have hv := (CSRMapLeading.volume_le (colIndices x)).trans (Nat.mul_le_mul hr hp)
  have hn : (leadingStage x).2.2≤T*T+T := by
    rw [eventCount_eq,CSRMapLeading.total_eq]
    exact Nat.add_le_add hv hr
  have hmax : Guard.cap x.1≤T := max_le (by omega) (hc.trans (by unfold T; omega))
  have hlog := (Nat.log2_le_self (Guard.cap x.1)).trans hmax
  have hfee : Guard.work (x.1,0,zero,zero)+7≤100*T := by
    change 24*((Guard.cap x.1).log2+1)+71+7≤_
    omega
  unfold work CSRLeadingEvents.work
  rw [CSRMapLeading.work_eq]
  change 3*CSRMapLeading.volume (colIndices x)+16*(colIndices x).1.length+20+
    3*(leadingStage x).2.2+8+((leadingStage x).2.2*(Guard.work (x.1,0,zero,zero)+7)+9)≤_
  calc
    _ ≤ 3*(T*T)+16*T+20+3*(T*T+T)+8+((T*T+T)*(100*T)+9) := by gcongr
    _ ≤ _ := by
      have hp₁ : T≤T^3 := by simpa using Nat.pow_le_pow_right (show 1≤T by omega) (by decide : 1≤3)
      have hp₂ : T^2≤T^3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hp₀ : 1≤T^3 := Nat.pow_pos (by omega)
      change _≤500*T^3
      nlinarith

noncomputable def leadTree : InvariantProgram leadingPlan.kernel :=
  .thenDo (.thenDo (.infer _) (CSRLeadingEvents.cachedTree.first LeadSaved)) (.infer _)
noncomputable def scanTree : InvariantProgram scanPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.thenDo (.infer _) (ResetPrefixScan.cachedTree.first ScanSaved))) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo leadTree scanTree

set_option maxHeartbeats 8000000 in
-- Keep the checked reset scan and index expansion as separate cached regions.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.StoragePrefix

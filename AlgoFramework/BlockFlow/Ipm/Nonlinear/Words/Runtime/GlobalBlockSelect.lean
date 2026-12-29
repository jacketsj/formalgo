import BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTable
import Engine.PlanAllocation
import MachineKit.VerifiedWord

/-! # Executable selector for one flat global block
Four indexed fills extract just the selected member, header, local
row-end and incidence-payload intervals. Every length is clamped to
the retained array. No other block or global payload is traversed. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTable
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

private theorem slice_cells {A : Type} [Inhabited A] (z : List Nat × List A) (i : Nat) :
    (List.range (Segments.rowLength z i)).map (fun j => Storage.read z.2 (Segments.start z i+j)) =
      Segments.slice z i := by
  rw [Segments.slice_eq_items]
  change _=(List.range (Segments.rowLength z i)).map (fun j=>Segments.entry z i j default)
  apply List.map_congr_left
  intro j hj
  unfold Segments.entry
  rw [if_pos (List.mem_range.mp hj)]
  rfl

-- Use the indexed-read primitive for both prefix offsets.
def sliceStart (ends : List Nat) (i : Nat) : Nat :=
  if i=0 then 0 else Storage.read ends (i-1)

def sliceCount {A : Type} (z : List Nat × List A) (i : Nat) : Nat :=
  min (Storage.read z.1 i-sliceStart z.1 i) (z.2.length-sliceStart z.1 i)

theorem sliceStart_eq {A : Type} (z : List Nat × List A) (i : Nat) :
    sliceStart z.1 i=Segments.start z i := rfl

theorem sliceCount_eq {A : Type} (z : List Nat × List A) (i : Nat) :
    sliceCount z i=Segments.rowLength z i := rfl

-- A reusable source plan for any fixed-width indexed slice. The
-- caller's concrete layout supplies the checked physical lowering.
def slicePlan {X A : Type} [Inhabited A] (segment : X → List Nat × List A) (index : X → Nat) :
    Algorithm (fun x => (x,Segments.slice (segment x) (index x))) :=
  (((Algorithm.act (fun x : X => (x,sliceStart (segment x).1 (index x),sliceCount (segment x) (index x)))).thenDo
    (Algorithm.fillRows (fun z : X × Nat × Nat => z.2.2)
      (fun z j => Storage.read (segment z.1).2 (z.2.1+j)))).map (fun y => (y.1.1,y.2))).congr
      (fun x => Prod.ext rfl (slice_cells (segment x) (index x)))

theorem slicePlan_cost {X A : Type} [Inhabited A] (segment : X → List Nat × List A) (index : X → Nat)
    (x : X) : (slicePlan segment index).cost x=3*Segments.rowLength (segment x) (index x)+6 := by
  change 1+(Segments.rowLength (segment x) (index x)+1+(2*Segments.rowLength (segment x) (index x)+3))+1=_
  omega

abbrev MemberFrame := Input × List Members.Member
abbrev HeaderFrame := MemberFrame × List (Nat × Nat)
abbrev EndFrame := HeaderFrame × List Nat

def memberPlan := slicePlan (fun x : Input => members x.1) Prod.snd

def headerPlan := slicePlan (fun x : MemberFrame => headers x.1.1) (fun x => x.1.2)

def endPlan := slicePlan (fun x : HeaderFrame => ends x.1.1.1) (fun x => x.1.1.2)

def rowPlan := slicePlan (fun x : EndFrame => payload x.1.1.1.1) (fun x => x.1.1.1.2)

def plan : Algorithm (fun x : Input => (x,output x)) :=
  (((memberPlan.thenDo headerPlan).thenDo endPlan).thenDo rowPlan).map
    (fun x => (x.1.1.1.1,x.1.1.1.2,x.1.1.2,x.1.2,x.2))

def memberCount (x : Input) : Nat := Segments.rowLength (members x.1) x.2

def headerCount (x : Input) : Nat := Segments.rowLength (headers x.1) x.2

def endCount (x : Input) : Nat := Segments.rowLength (ends x.1) x.2

def rowCount (x : Input) : Nat := Segments.rowLength (payload x.1) x.2

def work (x : Input) : Nat := 3*(memberCount x+headerCount x+endCount x+rowCount x)+25

theorem plan_cost (x : Input) : plan.cost x=work x := by
  change memberPlan.cost x+headerPlan.cost (x,(output x).1)+
    endPlan.cost ((x,(output x).1),(output x).2.1)+
    rowPlan.cost (((x,(output x).1),(output x).2.1),(output x).2.2.1)+1=_
  unfold memberPlan headerPlan endPlan rowPlan
  rw [slicePlan_cost,slicePlan_cost,slicePlan_cost,slicePlan_cost]
  change 3*memberCount x+6+(3*headerCount x+6)+(3*endCount x+6)+(3*rowCount x+6)+1=_
  unfold work
  omega

instance : Growth memberCount := by
  letI : Growth (fun x : Input => (members x.1).2.length) := by unfold members; exact Growth.projectedLength _
  exact Growth.of_le (g := fun x : Input => (members x.1).2.length) (fun _ => Segments.rowLength_le_payload _ _)
instance : Growth headerCount := by
  letI : Growth (fun x : Input => (headers x.1).2.length) := by unfold headers; exact Growth.projectedLength _
  exact Growth.of_le (g := fun x : Input => (headers x.1).2.length) (fun _ => Segments.rowLength_le_payload _ _)
instance : Growth endCount := by
  letI : Growth (fun x : Input => (ends x.1).2.length) := by unfold ends; exact Growth.projectedLength _
  exact Growth.of_le (g := fun x : Input => (ends x.1).2.length) (fun _ => Segments.rowLength_le_payload _ _)
instance : Growth rowCount := by
  letI : Growth (fun x : Input => (payload x.1).2.length) := by unfold payload; exact Growth.projectedLength _
  exact Growth.of_le (g := fun x : Input => (payload x.1).2.length) (fun _ => Segments.rowLength_le_payload _ _)
instance : Growth work := by unfold work; infer_instance

set_option maxHeartbeats 4000000 in
-- The four allocations copy only the selected compact intervals.
noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  verified_bounded(plan,work,fun x => (plan_cost x).le)

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × Local) => y=(x,output x)⟩ (fun x => C*total work x) := region.word
#machine_check word

theorem work_eq (x : Input) : work x=3*((output x).1.length+(output x).2.1.length+
    (output x).2.2.1.length+(output x).2.2.2.length)+25 := by
  simp [work,memberCount,headerCount,endCount,rowCount,output]

theorem work_of (rows : List LocalBlock.Data) {i : Nat} (hi : i<rows.length) :
    work (pack rows,i) = 3*(rows[i].1.length+2*rows[i].2.length+
      (rows[i].2.map (fun c=>c.2.2.length)).sum)+25 := by
  rw [work_eq,output_of rows hi]
  simp [IncidentWords.tableOf,List.map_map,Function.comp_def]
  omega

theorem work_invalid (rows : List LocalBlock.Data) {i : Nat} (hi : rows.length ≤ i) :
    work (pack rows,i)=25 := by rw [work_eq,output_invalid rows hi]; rfl

end BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTable

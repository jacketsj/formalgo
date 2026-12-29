import Engine.Wide.BankConvert
import Engine.CallRange
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Capped scan of the physical VM output packets

Only payload slots are read. The output extent is bounded by the
available bank length, with room for the five scalar/header cells of
the empty result. Each visited word is read and decoded by the checked
binary bank regions. The immutable bank is retained across the scan.
-/
namespace BlockFlow.MaxFlow.Public.Read

open Engine Engine.Wide MachineKit.Control

abbrev Input := Nat × Nat × Nat × List Nat

def width (x : Input) := x.1
def inputLength (x : Input) := x.2.1
def cap (x : Input) := x.2.2.1
def bank (x : Input) := x.2.2.2

/-- A finite upper bound on the number of output packet payloads.
The minimum five cells also totalize the zero-width case. -/
def count (x : Input) := max 5 ((bank x).length / max 1 (width x))

def slot (x : Input) (j : Nat) := 16+(3+3*inputLength x+3*j+1)

def readRequest (v : Input × Nat) : Bank.ReadInput × Nat :=
  ((width v.1,slot v.1 v.2,bank v.1),cap v.1)

def decodeRequest (z : Bank.ReadOutput × Nat) : Bank.DecodeInput := (z.2,z.1.1)

/-- One physical output payload, capped during Horner decoding. -/
def cell (x : Input) (j : Nat) : Nat :=
  (Bank.decodeCapped (decodeRequest (Bank.read (readRequest (x,j)).1,(readRequest (x,j)).2))).1

def readWordPlan : Algorithm (fun v : Input × Nat => cell v.1 v.2) :=
  ((((Bank.readPlan.first Nat).prepare readRequest).thenDo
    (Bank.decodePlan.prepare decodeRequest)).map Prod.fst)

theorem readWord_cost (v : Input × Nat) : readWordPlan.cost v=5*width v.1+14 := by
  change 1+Bank.readPlan.cost (readRequest v).1+
    (1+Bank.decodePlan.cost (decodeRequest (Bank.read (readRequest v).1,(readRequest v).2)))+1=_
  rw [Bank.read_cost,Bank.decode_cost]
  change 1+(3*width v.1+5)+(1+(2*(Bank.read (readRequest v).1).1.length+6))+1=_
  have h : (Bank.read (readRequest v).1).1.length=width v.1 := by
    simp [Bank.read,readRequest]
  rw [h]
  omega

abbrev Visit := Input × List Nat × Nat

def step (x : Input) (s : List Nat) (i : Nat) := s.set i (cell x i)

def stepPlan : Algorithm (fun v : Visit => step v.1 v.2.1 v.2.2) :=
  ((readWordPlan.first (List Nat × Nat)).prepare
    (fun v : Visit => ((v.1,v.2.2),v.2.1,v.2.2))).map
    (fun z => z.2.1.set z.2.2 z.1)

theorem step_cost (v : Visit) : stepPlan.cost v=5*width v.1+16 := by
  change 1+readWordPlan.cost (v.1,v.2.2)+1=_
  rw [readWord_cost]
  change 1+(5*width v.1+14)+1=_
  omega

def scan (x : Input) : List Nat := Coordinates.tabulate (count x) (cell x)

-- Sketch: The fixed-size output array contains the visited prefix
-- followed by untouched zero cells. The scan changes only one new
-- destination per visit.
private theorem scan_prefix (x : Input) (k : Nat) (hk : k ≤ count x) :
    (List.range k).foldl (step x) (List.replicate (count x) 0)=
      Coordinates.tabulate k (cell x)++List.replicate (count x-k) 0 := by
  induction k with
  | zero => simp [Coordinates.tabulate]
  | succ k ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih (by omega)]
    unfold step Coordinates.tabulate
    have hsub : count x-k=(count x-(k+1))+1 := by omega
    rw [hsub,List.replicate_succ,List.set_append_right _ _ (by simp)]
    simp [List.range_succ,List.append_assoc]

def scanPlan : Algorithm scan :=
  (((Algorithm.appendRowsNat count (fun _=>0)).thenDo
    (Algorithm.rangeCalls count step stepPlan)).map Prod.snd).congr (by
      intro x
      change (List.range (count x)).foldl (step x) (List.replicate (count x) 0)=_
      rw [scan_prefix x (count x) le_rfl]
      simp [scan])

def scanWork (x : Input) := (5*width x+20)*count x+5

theorem scan_cost (x : Input) : scanPlan.cost x ≤ scanWork x := by
  have h := Algorithm.rangeCalls_cost_le count step stepPlan (fun x _=>5*width x+16)
    (fun v=>(step_cost v).le) (x,List.replicate (count x) 0)
  simp only [List.map_const',List.length_range,List.sum_replicate,nsmul_eq_mul] at h
  change (Algorithm.rangeCalls count step stepPlan).cost (x,List.replicate (count x) 0) ≤ count x*(5*width x+16+3)+3 at h
  change count x+1+(Algorithm.rangeCalls count step stepPlan).cost
    (x,List.replicate (count x) 0)+1 ≤ _
  unfold scanWork
  have he : (5*width x+20)*count x=count x*(5*width x+16+3)+count x := by ring
  rw [he]
  omega

theorem count_le (x : Input) : count x ≤ (bank x).length+5 := by
  unfold count
  exact max_le (by omega) ((Nat.div_le_self _ _).trans (by omega))

instance : Growth count := by
  letI : Growth (fun x : Input=>(bank x).length+5) := by unfold bank; infer_instance
  exact Growth.of_le (g:=fun x : Input=>(bank x).length+5) count_le

instance : Growth scanWork := by unfold scanWork width; infer_instance

set_option maxHeartbeats 4000000 in
-- Both indexed loops use the standard compiler. The environment
-- bank is read-only and the only growing output is allocated once.
noncomputable def scanRegion : VerifiedRegion scan := verified_bounded(scanPlan,scanWork,scan_cost)

theorem scan_region_work (x : Input) : scanRegion.plan.cost x=scanWork x := rfl

theorem scan_length (x : Input) : (scan x).length=count x := Coordinates.length_tabulate _ _

end BlockFlow.MaxFlow.Public.Read

import Engine.Wide.BitsShift
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Binary schoolbook multiplication. For every multiplier digit
the controller fills one masked addend, adds it to the accumulator
and shifts the original addend left in place value. All columns
have the original width, so every visit costs linear work. -/
namespace Engine.Wide.Bits.Mul
open Engine MachineKit.Control
open Engine.Wide.Bits

abbrev Env := List Nat × Nat
abbrev State := Pair
abbrev Visit := Env × State × Nat

def len (p : Env) := p.2
def bit (p : Env) (i : Nat) := min 1 (Coordinates.read p.1 i)
def maskCell (v : Visit) (j : Nat) := bit v.1 v.2.2 * min 1 (Coordinates.read v.2.1.1 j)
def selected (v : Visit) := (List.range v.2.1.1.length).map (maskCell v)
def step (p : Env) (z : State) (i : Nat) : State := (shift (0,z.1),add (z.2,selected (p,z,i)))

def selectPlan := Algorithm.fillRows (fun v : Visit=>v.2.1.1.length) maskCell
def addPlan : Algorithm add := ((Ripple.plan.bound Ripple.work Ripple.cost_le).prepare (fun z : Pair=>(0,z))).map Prod.fst
def addStage : Algorithm (fun v : Visit => (add (v.2.1.2,selected v),v.2.1.1)) :=
  (selectPlan.map (fun z => ((z.1.2.1.2,z.2),z.1.2.1.1))).thenDo (addPlan.first (List Nat))

def stepPlan : Algorithm (fun v : Visit=>step v.1 v.2.1 v.2.2) :=
  addStage.thenDo ((shiftPlan.first (List Nat)).prepare (fun z : List Nat × List Nat=>((0,z.2),z.1)))

def env (x : Pair) : Env := (x.2,x.1.length)
def start (x : Pair) : State := (x.1,List.replicate x.1.length 0)
def scanned (x : Pair) (i : Nat) := (List.range i).foldl (step (env x)) (start x)
def output (x : Pair) := (scanned x x.1.length).2

def startPlan := (Algorithm.appendRowsNat (fun x : Pair=>x.1.length) (fun _=>0)).map
  (fun z => (env z.1,z.1.1,z.2))
def scanPlan := Algorithm.rangeCalls len step stepPlan
def plan : Algorithm output := (startPlan.thenDo scanPlan).map (fun z=>z.2.2)

-- Sketch: Both evolving columns retain the original width on every
-- visit. The selected column always has the width of the addend.
theorem scanned_shape (x : Pair) (i : Nat) :
    (scanned x i).1.length=x.1.length ∧ (scanned x i).2.length=x.1.length := by
  induction i with
  | zero => simp [scanned,start]
  | succ i ih =>
    unfold scanned
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (shift (0,(scanned x i).1)).length=x.1.length ∧
      (add ((scanned x i).2,selected (env x,scanned x i,i))).length=x.1.length
    rw [shift_length,add_length]
    exact ih

-- Sketch: Charge each filled mask, ripple call and shift separately.
theorem visit_cost (v : Visit) :
    stepPlan.cost v≤6*v.2.1.1.length+3*v.2.1.2.length+22 := by
  change ((v.2.1.1.length+1+(2*v.2.1.1.length+3)+1)+(1+3*v.2.1.2.length+7+1))+
    (1+(v.2.1.1.length+1+(2*v.2.1.1.length+3)+1))≤_
  omega

def work (x : Pair) := 40*(x.1.length+1)^2

theorem cost_le (x : Pair) : plan.cost x≤work x := by
  let L := x.1.length
  have hsum : ((List.range L).map (Algorithm.rangeCallFee step stepPlan (env x,start x))).sum≤L*(9*L+25) := by
    calc
      _ ≤ ((List.range L).map (fun _=>9*L+25)).sum := by
        apply List.sum_le_sum
        intro a ha
        unfold Algorithm.rangeCallFee
        have hs := scanned_shape x a
        have h := visit_cost (env x,scanned x a,a)
        change stepPlan.cost (env x,scanned x a,a)+3≤_
        rw [hs.1,hs.2] at h
        omega
      _ = _ := by simp [List.map_const',nsmul_eq_mul]
  change L+1+1+(((List.range L).map (Algorithm.rangeCallFee step stepPlan (env x,start x))).sum+3)+1≤_
  unfold work
  change _≤40*(L+1)^2
  nlinarith

instance : Growth work := by unfold work; infer_instance
noncomputable def region : VerifiedRegion output := verified_bounded(plan,work,cost_le)

end Engine.Wide.Bits.Mul

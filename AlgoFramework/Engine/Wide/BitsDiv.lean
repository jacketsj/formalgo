import Engine.Wide.BitsRetain
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Restoring binary division reads the dividend most significant
bit first. The remainder has one extra place to accommodate a
doubling. One subtraction tests each possible quotient digit.
A zero divisor disables all committed quotient digits. -/
namespace Engine.Wide.Bits.Div
open Engine MachineKit.Control
open Engine.Wide.Bits

abbrev Env := List Nat × List Nat × Nat
abbrev State := Pair
abbrev Visit := Env × State × Nat

def width (p : Env) := p.1.length
def pos (p : Env) (i : Nat) := width p-1-i
def bit (p : Env) (i : Nat) := min 1 (Coordinates.read p.1 (pos p i))
def shifted (v : Visit) := shift (bit v.1 v.2.2,v.2.1.1)
def trial (v : Visit) : Ripple.Input := (1,shifted v,v.1.2.1)

abbrev Saved := Nat × List Nat × Nat
abbrev Shifted := List Nat × List Nat × Saved
abbrev Tried := (Ripple.Input × Ripple.State) × Saved

def saved (v : Visit) : Saved := (v.1.2.2,v.2.1.2,pos v.1 v.2.2)
def shiftStage (v : Visit) : Shifted := (shifted v,v.1.2.1,saved v)
def shiftCall : Algorithm shiftStage :=
  (shiftPlan.first (List Nat × Saved)).prepare (fun v : Visit=>((bit v.1 v.2.2,v.2.1.1),v.1.2.1,saved v))

def trialStage (z : Shifted) : Tried := (Ripple.keep (1,z.1,z.2.1),z.2.2)
def trialCall : Algorithm trialStage :=
  ((Ripple.keepPlan.bound Ripple.keepWork Ripple.keep_cost).first Saved).prepare
    (fun z : Shifted=>((1,z.1,z.2.1),z.2.2))

def succeeds (z : Tried) : Prop := 0<z.2.1 ∧ z.1.2.2=1
instance (z : Tried) : Decidable (succeeds z) := inferInstanceAs (Decidable (_ ∧ _))
def accept (z : Tried) : State := (z.1.2.1,z.2.2.1.set z.2.2.2 1)
def reject (z : Tried) : State := (z.1.1.2.1,z.2.2.1.set z.2.2.2 0)
def finish (z : Tried) := if succeeds z then accept z else reject z
def finishPlan : Algorithm finish := Algorithm.branchMetered succeeds (Algorithm.act accept) (Algorithm.act reject)

def step (p : Env) (s : State) (i : Nat) := finish (trialStage (shiftStage (p,s,i)))
def stepPlan : Algorithm (fun v : Visit=>step v.1 v.2.1 v.2.2) :=
  (shiftCall.thenDo trialCall).thenDo finishPlan

def env (x : Pair) : Env := (x.1,pad x.2,mass (pad x.2))
def start (x : Pair) : State := (List.replicate (x.1.length+1) 0,List.replicate x.1.length 0)
def scanned (x : Pair) (i : Nat) := (List.range i).foldl (step (env x)) (start x)
def output (x : Pair) := (scanned x x.1.length).2

def padStage : Algorithm (fun x : Pair => (pad x.2,x.1)) := (padPlan.first (List Nat)).prepare Prod.swap
def massStage : Algorithm (fun z : List Nat × List Nat => (z.2,z.1,mass z.1)) :=
  (massPlan.first (List Nat)).map (fun z=>(z.2,z.1.1,z.1.2))
def envPlan : Algorithm env := padStage.thenDo massStage
def startPlan : Algorithm (fun x : Pair => (env x,start x)) :=
  ((envPlan.thenDo (Algorithm.appendRowsNat (fun p : Env=>width p+1) (fun _=>0))).thenDo
    (Algorithm.appendRowsNat (fun z : Env × List Nat=>width z.1) (fun _=>0))).map
      (fun z => (z.1.1,z.1.2,z.2))
def scanPlan := Algorithm.rangeCalls width step stepPlan
def plan : Algorithm output := (startPlan.thenDo scanPlan).map (fun z=>z.2.2)

-- Sketch: Show the exact committed state without re-evaluating
-- any call. Both conditional branches write one quotient cell.
theorem step_eq (p : Env) (s : State) (i : Nat) :
    let r := shift (bit p i,s.1)
    let z := subCarry (r,p.2.1)
    step p s i=(if 0<p.2.2 ∧ z.2=1 then z.1 else r,
      s.2.set (pos p i) (if 0<p.2.2 ∧ z.2=1 then 1 else 0)) := by
  unfold step finish succeeds accept reject trialStage shiftStage saved shifted Ripple.keep subCarry
  dsimp only
  split <;> rfl

-- Sketch: Shifting and subtracting both preserve the extra-place
-- remainder width; setting one quotient bit preserves its length.
theorem scanned_shape (x : Pair) (i : Nat) :
    (scanned x i).1.length=x.1.length+1 ∧ (scanned x i).2.length=x.1.length := by
  induction i with
  | zero => simp [scanned,start]
  | succ i ih =>
    unfold scanned
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (step (env x) (scanned x i) i).1.length=_ ∧ (step (env x) (scanned x i) i).2.length=_
    rw [step_eq]
    dsimp only
    split <;> simp [subCarry,Ripple.output_length,Ripple.width,shift_length,ih.1,ih.2]

-- Sketch: The extra-place shift and the retained ripple each
-- visit a single column. Branching changes only constant overhead.
theorem visit_cost (v : Visit) : stepPlan.cost v≤6*v.2.1.1.length+18 := by
  unfold stepPlan
  change (1+(v.2.1.1.length+1+(2*v.2.1.1.length+3)+1))+
    (1+(3*(shifted v).length+7))+
    (1+(if succeeds (trialStage (shiftStage v)) then 1 else 1))≤_
  rw [show (shifted v).length=v.2.1.1.length from shift_length _]
  split <;> omega

def work (x : Pair) := 60*(x.1.length+x.2.length+1)^2

theorem start_cost (x : Pair) : startPlan.cost x≤2*x.1.length+5*x.2.length+24 := by
  change (1+(x.2.length+1+1+(2*(x.2.length+1)+3)+1)+(1+(2*(pad x.2).length+3+1)+1))+
    (x.1.length+1+1)+(x.1.length+1)+1≤_
  rw [pad_length]
  omega

-- Sketch: Initialization costs a divisor copy and zero scan.
-- The outer loop visits each dividend digit and charges both
-- linear-width subcalls at every reached state.
theorem cost_le (x : Pair) : plan.cost x≤work x := by
  let L := x.1.length
  have hsum : ((List.range L).map (Algorithm.rangeCallFee step stepPlan (env x,start x))).sum≤L*(6*L+27) := by
    calc
      _ ≤ ((List.range L).map fun _=>6*L+27).sum := by
        apply List.sum_le_sum
        intro i _
        have hs := scanned_shape x i
        have h := visit_cost (env x,scanned x i,i)
        change stepPlan.cost (env x,scanned x i,i)+3≤_
        change stepPlan.cost (env x,scanned x i,i)≤6*(scanned x i).1.length+18 at h
        rw [hs.1] at h
        omega
      _ = _ := by simp [List.map_const']
  change startPlan.cost x+(((List.range L).map (Algorithm.rangeCallFee step stepPlan (env x,start x))).sum+3)+1≤_
  have h := start_cost x
  unfold work
  change _≤60*(L+x.2.length+1)^2
  nlinarith [Nat.zero_le (L*x.2.length)]

instance : Growth work := by unfold work; infer_instance
noncomputable def region : VerifiedRegion output := verified_bounded(plan,work,cost_le)

end Engine.Wide.Bits.Div

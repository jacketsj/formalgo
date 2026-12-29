import BlockFlow.MaxFlow.Public.WriteLayout
import Engine.Iterate
import Engine.Tabulate
import MachineKit.VerifiedRegion
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Allocate the complete binary bank once. Each cell independently
reads a constant number of packet fields, then divides an ordinary
small natural by two at most L times. At the exponent slot it writes
the indicated binary digit instead of reading an ordinary value. -/
namespace BlockFlow.MaxFlow.Public.Write
open Engine MachineKit.Control

abbrev Visit := Data × Nat

def slot (v : Visit) := v.2/L v.1.2
def digit (v : Visit) := v.2%L v.1.2
def quotient (v : Nat) (d : Nat) := (List.range d).foldl (fun q _=>q/2) v
def selector (v : Visit) :=
  if capWord v.1.2 (slot v) then (if digit v=W v.1.2 then 2 else 1) else 0
def visitPrepare (v : Visit) : (Nat × Nat) × Nat :=
  ((digit v,scalarWord v.1 (slot v)),selector v)
def finishCell (z : Nat × Nat) := if z.2=0 then z.1%2 else z.2-1
def cell (x : Data) (i : Nat) :=
  finishCell (quotient (scalarWord x (slot (x,i))) (digit (x,i)),selector (x,i))

def visitPlan : Algorithm (fun v : Visit=>cell v.1 v.2) :=
  (((Algorithm.rangeFold (fun (q : Nat) (_ : Nat)=>q/2)).first Nat).prepare visitPrepare).map finishCell

def cellFee (v : Visit) := 2*digit v+6

-- Sketch: One fixed-depth coordinate lookup and one quotient loop.
theorem visit_cost (v : Visit) : visitPlan.cost v=cellFee v := by
  change 1+(2*digit v+3+1)+1=_
  unfold cellFee
  omega

def bank (x : Data) := (List.range (size x.2)).map (cell x)
def bankPlan : Algorithm bank := Algorithm.tabulate (fun x : Data=>size x.2) cell visitPlan
def bankWork (x : Data) := size x.2*(2*L x.2+12)+5

-- Sketch: Only initialized cells are visited, so their inner loop
-- has at most L iterations. This includes the empty width case.
theorem bank_cost (x : Data) : bankPlan.cost x≤bankWork x := by
  change ((List.range (size x.2)).map (fun i=>visitPlan.cost (x,i)+5)).sum+size x.2+5≤_
  have hs : ((List.range (size x.2)).map (fun i=>visitPlan.cost (x,i)+5)).sum ≤ size x.2*(2*L x.2+11) := by
    calc
      _ ≤ ((List.range (size x.2)).map (fun _=>2*L x.2+11)).sum := by
        apply List.sum_le_sum
        intro i hi
        have hi' := List.mem_range.mp hi
        have hL : 0<L x.2 := by
          by_contra! hn
          have hz : L x.2=0 := by omega
          simp [size,hz] at hi'
        have hd : digit (x,i)<L x.2 := Nat.mod_lt _ hL
        rw [visit_cost]
        unfold cellFee
        omega
      _ = _ := by simp [List.map_const']
  unfold bankWork
  rw [Nat.mul_add _ _ 12,Nat.mul_add _ _ 11] at *
  omega

instance : Growth bankWork := by unfold bankWork size L T; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 4000000 in
noncomputable def bankRegion : VerifiedRegion bank := verified_bounded(bankPlan,bankWork,bank_cost)

-- Sketch: The slots and all L binary cells are explicitly charged.
theorem bankWork_bound (x : Data) : bankWork x≤300*(L x.2+1)^2*(T x.2+1) := by
  unfold bankWork size
  nlinarith [Nat.zero_le (L x.2*L x.2*T x.2),Nat.zero_le (L x.2*T x.2)]

end BlockFlow.MaxFlow.Public.Write

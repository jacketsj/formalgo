import Engine.FixedGridFlatTrial
import Engine.FixedGridSelectedMetric

/-!
# Uniform work on reachable flat-tape prefixes

The selected-step compiler has a bit-sensitive local cost. A complete
trial uses the same sparse support and bit bound at every reachable
prefix. The bound on the actual tape iteration avoids any comparison
with states downstream of a malformed header.
-/

namespace Engine.FixedGrid.Storage
open Formalgo Formalgo.Lib.IR

def flatPrefix (x : FlatTrialInput) (i : Nat) : Mutable :=
  (List.range i).foldl (flatStep (flatFrame x).1) x.2

def trialFee (e : TrialEnv) (s b : Nat) : Nat :=
  let h := e.2.2.1.2.2.1
  let H := e.2.2.2.2.1.2.2
  let bis := e.2.1.2.2.2.2.2.2.2.2
  s*(12*b+93+4*(h+1))+(bis+1)*(12*b+31)+14*b+152+6*(h+1)+2*h+2*H

/-- The bit bound is on the actual selected input after reading the
sampler, while the support bound refers to that selected block. -/
theorem tickWork_le_fee (z : TickInput) {s b : Nat}
    (hbits : inputMetric (selectedInput z.1 z.2.1 z.2.2) ≤ 2^b)
    (hs : rowCount z.1.1 (selectedBlock (selectedInput z.1 z.2.1 z.2.2)) ≤ s) :
    tickWork z ≤ trialFee z.1 s b := by
  have he := selectedWork_le_bits (selectedInput z.1 z.2.1 z.2.2) hbits
  have hm := Nat.mul_le_mul_right (12*b+93+4*(z.1.2.2.1.2.2.1+1)) hs
  change selectedWork (selectedInput z.1 z.2.1 z.2.2) ≤
    rowCount z.1.1 (selectedBlock (selectedInput z.1 z.2.1 z.2.2)) *
      (12*b+93+4*(z.1.2.2.1.2.2.1+1)) +
    (z.1.2.1.2.2.2.2.2.2.2.2+1)*(12*b+31)+14*b+130+
      6*(z.1.2.2.1.2.2.1+1) at he
  change 2*z.1.2.2.1.2.2.1+2*z.1.2.2.2.2.1.2.2+19+
    selectedWork (selectedInput z.1 z.2.1 z.2.2)+3 ≤ _
  unfold trialFee
  dsimp only
  omega

/-- Price the actual flat program from a uniform local charge bound
on its precise reachable prefixes. -/
theorem flatTrialPlan_cost_le (x : FlatTrialInput) (fee : Nat)
    (hf : ∀ i : Nat, i<x.1.1.length/2 →
      tickWork (x.1.2,flatPrefix x i,drawAt x.1.1 i) ≤ fee) :
    flatTrialPlan.cost x ≤ (x.1.1.length/2)*(fee+4)+5 := by
  let frame := flatFrame x
  have hstep (i : Nat) (hi : i ∈ List.range (x.1.1.length/2)) :
      Algorithm.rangeCallFee flatStep flatTickPlan frame i ≤ fee+4 := by
    unfold Algorithm.rangeCallFee
    change 1+tickPlan.cost (x.1.2,flatPrefix x i,drawAt x.1.1 i)+3 ≤ _
    have h := tickPlan_cost_le (x.1.2,flatPrefix x i,drawAt x.1.1 i)
    have h' := hf i (List.mem_range.mp hi)
    omega
  have hsum (is : List Nat) (hi : ∀ i∈is, i ∈ List.range (x.1.1.length/2)) :
      (is.map (Algorithm.rangeCallFee flatStep flatTickPlan frame)).sum ≤ is.length*(fee+4) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have h₁ := hstep i (hi i (by simp))
      have h₂ := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  change 1+(((List.range (x.1.1.length/2)).map
    (Algorithm.rangeCallFee flatStep flatTickPlan frame)).sum+3)+1 ≤ _
  have h := hsum (List.range (x.1.1.length/2)) (fun _ hi => hi)
  rw [List.length_range] at h
  omega

end Engine.FixedGrid.Storage

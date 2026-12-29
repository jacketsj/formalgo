import BlockFlow.MaxFlow.Problem

/-!
# L7: cut capacity and flow value

For a cut containing the source and excluding the sink, the net
outgoing flow equals the integral flow's value. This follows
from the graph pairing identity and conservation. Consequently
each cut capacity is an upper bound on any feasible flow value,
with equality when forward edges are saturated and backward
edges carry zero flow.
-/

namespace BlockFlow.MaxFlow.Input

open Finset

variable (P : Input)

/-- A directed source/sink cut is represented by its source side. -/
def IsCut (S : Finset (Fin P.n)) : Prop := P.s ∈ S ∧ P.t ∉ S

/-- Total capacity on edges directed out of the source side. -/
def cutCapacity (S : Finset (Fin P.n)) : ℕ :=
  ∑ e, if P.G.tail e ∈ S ∧ P.G.head e ∉ S then P.cap e else 0

/-- A minimum source/sink cut. -/
def IsMinCut (S : Finset (Fin P.n)) : Prop :=
  P.IsCut S ∧ ∀ T, P.IsCut T → P.cutCapacity S ≤ P.cutCapacity T

/-- Flow value equals the net flow crossing a source/sink cut. -/
-- Sketch: Pair the inflow with the indicator of the complement.
-- Conservation leaves only the sink value; the gradient of the
-- indicator is +1 on outgoing edges and −1 on incoming edges.
theorem cut_balance {f : Fin P.m → ℕ} (hf : P.IsFlow f) {S : Finset (Fin P.n)}
    (hS : P.IsCut S) :
    P.value f = ∑ e, ((if P.G.tail e ∈ S ∧ P.G.head e ∉ S then (f e : ℤ) else 0) -
      (if P.G.head e ∈ S ∧ P.G.tail e ∉ S then (f e : ℤ) else 0)) := by
  let p : Fin P.n → ℤ := fun v => if v ∈ S then 0 else 1
  have hs : p P.s = 0 := by simp [p, hS.1]
  have ht : p P.t = 1 := by simp [p, hS.2]
  have hsum : ∑ v, p v * P.G.inflow (fun e => (f e : ℤ)) v = P.value f := by
    rw [sum_eq_single P.t]
    · simp [ht, Input.value]
    · intro v _ hvt
      by_cases hvs : v = P.s
      · subst v
        simp [hs]
      · rw [hf.2 v hvs hvt, mul_zero]
    · simp
  rw [P.G.sum_mul_inflow] at hsum
  rw [← hsum]
  apply sum_congr rfl
  intro e _
  by_cases htail : P.G.tail e ∈ S <;> by_cases hhead : P.G.head e ∈ S <;>
    simp [Digraph.grad, p, htail, hhead]

/-- The capacity of every source/sink cut bounds every integral flow value. -/
-- Sketch: Replace outgoing flow by its capacity and discard the
-- nonpositive incoming contribution termwise.
theorem value_le_cutCapacity {f : Fin P.m → ℕ} (hf : P.IsFlow f) {S : Finset (Fin P.n)}
    (hS : P.IsCut S) : P.value f ≤ P.cutCapacity S := by
  rw [P.cut_balance hf hS, cutCapacity]
  push_cast
  apply sum_le_sum
  intro e _
  have hcap : (f e : ℤ) ≤ P.cap e := by exact_mod_cast hf.1 e
  by_cases htail : P.G.tail e ∈ S <;> by_cases hhead : P.G.head e ∈ S <;>
    simp [htail, hhead, hcap]

/-- Forward saturation and zero incoming flow imply equality of
the cut capacity and the flow value. -/
-- Sketch: Substitute the saturation equalities termwise in cut_balance.
theorem value_eq_cutCapacity {f : Fin P.m → ℕ} (hf : P.IsFlow f) {S : Finset (Fin P.n)}
    (hS : P.IsCut S)
    (hout : ∀ e, P.G.tail e ∈ S → P.G.head e ∉ S → f e = P.cap e)
    (hin : ∀ e, P.G.head e ∈ S → P.G.tail e ∉ S → f e = 0) :
    P.value f = P.cutCapacity S := by
  rw [P.cut_balance hf hS, cutCapacity]
  push_cast
  apply sum_congr rfl
  intro e _
  by_cases ht : P.G.tail e ∈ S <;> by_cases hh : P.G.head e ∈ S <;>
    simp [ht, hh, hout, hin]

end BlockFlow.MaxFlow.Input

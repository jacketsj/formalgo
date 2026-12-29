import BlockFlow.Impl.Fair.RoutingGrowth
import BlockFlow.Impl.Fair.RoutingSize
import Engine.RationalSparseMaxQuotientCost

/-! # Cost of initializing and running a directed routing call

Boundary lists enter only the initialization charge. Separating
the two volumes avoids paying for all crossing edges every round.
-/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable {n m L d l v r k : ℕ} {j : Data n m L}

def setupSize (j : Data n m L) := Solve.volume j.job + j.rows.edgeSize

namespace Bounds
variable (h : Bounds j d l v r k)
include h

theorem setup_le :
    total setupPrice (j.input k) ≤ 400 * (j.W+1) * setupSize j := by
  let g := Guard.work (2^j.W,0,zero,zero)
  have hg : g = 24*(j.W+1)+71 := by
    unfold g
    have := BalanceWords.guard_work j.W
    omega
  have hc : count (j.input k).2.1 = m := List.length_ofFn
  have hl : (j.input k).2.2.2.length = m := List.length_ofFn
  have ha : Guard.work (RoutingWords.rate (j.input k)) = g := rfl
  have hb : HalfSum.work (widths (j.input k).2.1) = m*(2*g+11)+13 := by
    change count (j.input k).2.1 * (2*g+11)+13 = _
    rw [hc]
  let x := SparseMaxQuotient.pack j.vs j.es j.demand j.values (2^j.W) (encode (1/3))
  have hx : (prepare (j.input k)).1 = x := by rw [h.prepare_eq]; rfl
  have hs : SparseMaxQuotient.work x ≤ total SparseMaxQuotient.work x :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have ht := SparseMaxQuotient.total_eq j.vs j.es j.demand j.values (2^j.W) (encode (1/3))
  rw [count_vs,count_es] at ht
  have hu := hs.trans ht.le
  change setupPrice (j.input k) + (Code.encode (Value := Nat) (j.input k)).length + 1 ≤ _
  rw [input_length,setupPrice,hx]
  simp only [steps,hc,hl,ha,hb]
  simp only [setupSize,Solve.volume,Data.job]
  unfold g at *
  rw [hg] at hu ⊢
  nlinarith only [hu]

theorem time_le :
    total work (j.input k) ≤ 400 * (j.W+1) * setupSize j +
      1200 * (k+1) * (j.W+1) * Solve.volume j.job := by
  refine le_trans ?_ (Nat.add_le_add h.setup_le (Solve.time_le h.valid k))
  have ht : Solve.work (k,layout j.job) ≤ total Solve.work (k,layout j.job) :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  unfold total work at *
  rw [h.initialized]
  omega

end Bounds

end BlockFlow.Impl.Fair.RoutingWords

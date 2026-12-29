import BlockFlow.Impl.Fair.FinalizeWords.Exact

/-! # Finalization work from the original dimensions and postorder

Only the bounded contraction prefix depends on the sparse family.
The endpoint, parameter and rescaling passes have explicit prices.
-/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open CMGPrep.EndpointCells

open MachineKit.Control
variable {n m L d w l r : ℕ} {p : Data n m L} {a : IterationData ℚ n m}

variable (t : Postorder n m)

namespace Data

def scanCap (p : Data n m L) :=
  n+1+(2*n+3)+1+2+((2*m+n)*(24*(p.W+1)+75)+8*m+6*n+28)
def fee (W : ℕ) := 24*(W+1)+74
def prepCap (p : Data n m L) :=
  p.scanCap+(1+(1+(fee p.W+fee p.W)+1+fee p.W+1))+(n+1+(m+1+(2*m+3)))+1
def budget (p : Data n m L) :=
  p.prepCap+(CorrectionWords.Full.budget t p.corr (depth m)+
    (1+(1+Rescale.price (2^p.W) m+1)))

theorem fee_eq (W : ℕ) : FinalizeWords.fee (2^W) = fee W := by
  unfold FinalizeWords.fee fee
  have := BalanceWords.guard_work W
  omega

end Data

namespace Valid
variable (h : Valid p a d w l r)
include h

theorem scan_le : BalancePass.work (p.input t a).1 ≤ p.scanCap := by
  unfold BalancePass.work
  simp only [Data.input,BalancePass.request_eq]
  obtain ⟨_,hw,_⟩ := h.room
  have hs := h.space
  unfold Trace.errBits at hw
  exact Nat.add_le_add_left
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (BalanceWords.total_le p.G (BalancePass.demand p.s p.t a.value) a.flow
        h.common_size h.edges
        (by unfold Trace.errBits; omega : p.B+Trace.errBits l p.B+1 ≤ p.W))) _

theorem prep_le : prepPrice (p.input t a) ≤ p.prepCap := by
  simp only [prepPrice,vertex_count,edge_count]
  have he : (p.input t a).1.2.2.2.1.length = m := List.length_ofFn
  have hp : Params.work (p.input t a).2.1.1 =
      1+(Data.fee p.W+Data.fee p.W)+1+Data.fee p.W+1 := by
    simp only [Params.work,Data.input,Data.side,Data.config,Data.fee_eq]
  rw [he,hp]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (h.scan_le t) _) _) _

theorem work_le : work (p.input t a) ≤ p.budget t := by
  obtain ⟨b,hb,hi⟩ := h.ready_eq t
  rw [work,hi,resultPrice,Data.budget]
  apply Nat.add_le_add (h.prep_le t)
  apply Nat.add_le_add (CorrectionWords.Full.work_le t (h.corr_room hb) h.corr_valid)
  refine (finish_le _).trans ?_
  simp only [afterCap,Data.prepared,Data.held,List.length_ofFn]
  exact le_rfl

end Valid

end BlockFlow.Impl.Fair.FinalizeWords

import BlockFlow.Impl.Fair.WeightSize
import BlockFlow.Impl.Fair.ResponseTime

/-!
# Uniform time bound for the initialized weighted solver

The charge is linear in the number of rounds, the arithmetic bit
budget and the stored graph and incidence volume. It applies also
when a response terminates the loop with a cut.
-/

namespace BlockFlow.Impl.Fair.WeightLoop.Solve
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open MachineKit.Control Formalgo Formalgo.Lib.IR

variable {n m L d l v r B : ℕ} (j : Job n m L)

def volume := m+n+L+Buckets.size j.transpose+j.rows.vertexSize+1

-- Sketch: Discard the input code term of the separately packaged
-- update. This call receives its columns from the preceding pass.
theorem update_price :
    UpdateWords.work (updateShape (layout j)) ≤
      j.rows.vertexSize * (24*(j.W+1)+76) + L * (7*(24*(j.W+1)+71)+71) + 3*n + 53 := by
  let u := UpdateWords.pack j.rows (fun _ => (0,0)) j.inv (fun _ => 0) j.rate (2^j.W)
  have hu : UpdateWords.work (updateShape (layout j)) = UpdateWords.work u := rfl
  have hg : Guard.work (2^j.W,0,zero,zero) = 24*(j.W+1)+71 := by
    have := BalanceWords.guard_work j.W
    omega
  rw [hu]
  refine le_trans (show UpdateWords.work u ≤ total UpdateWords.work u from
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) ?_
  unfold u
  simp only [UpdateWords.total_eq,hg]
  exact le_rfl

variable {j} (h : Valid j d l v r B)
include h

theorem response_price :
    ResponseWords.work (responseShape (layout j)) ≤
      360 * (j.W+1) * (m+n+L+Buckets.size j.transpose+1) := by
  let x := ResponseWords.input j.graph j.box j.demand j.transpose (fun _ => (0,0)) j.inv
    j.D j.w j.W
  have hs : ResponseWords.work (responseShape (layout j)) = ResponseWords.work x := rfl
  rw [hs]
  refine le_trans ?_ (ResponseWords.total_le j.graph j.box j.demand j.transpose
    (fun _ => (0,0)) j.inv h.grid h.edges h.residual)
  change ResponseWords.work x ≤ ResponseWords.work x + _ + 1
  omega

theorem fee_le : fee (layout j) + 2 ≤ 1200 * (j.W+1) * volume j := by
  have hm : (layout j).1.1.1.length = m := List.length_ofFn
  have hc : cap (layout j) = 2^j.W := rfl
  rw [fee,copy_price,sumPrice,hm,hc,BalanceWords.guard_work,volume]
  nlinarith [update_price j,response_price h]

theorem time_le (k : ℕ) :
    total work (k,layout j) ≤ 1200 * (k+1) * (j.W+1) * volume j := by
  have hm : (layout j).1.1.1.length = m := List.length_ofFn
  have hc : cap (layout j) = 2^j.W := rfl
  have hl : rowCount (layout j) = L := rfl
  have ht := Nat.mul_le_mul_left k (fee_le h)
  change work (k,layout j) + (Code.encode (Value := Nat) (k,layout j)).length + 1 ≤ _
  rw [code_length]
  simp only [work,sumPrice,hm,hc,hl,BalanceWords.guard_work]
  unfold volume at ht ⊢
  nlinarith

end BlockFlow.Impl.Fair.WeightLoop.Solve

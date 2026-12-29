import BlockFlow.Ipm.Nonlinear.Native.Sampler.SelectTop
import Engine.NativeRealCopy

/-!
# Actual indexed loading of one compact column descriptor

Multiply the selected column index by its fixed six-word record
width, add the retained table base, and copy exactly that record
into the inner workspace. The native copy scan preserves every
unselected descriptor and all real payload arrays.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram

/-- Source and destination addresses for the six-word record.
The copy controls occupy slots ten through fourteen. -/
def prepareRow (r : Nat) : Lines :=
  [.literal 13 6, .binary 10 .mul 10 13, .binary 10 .add 9 10,
   .literal 11 ((r+16:Nat):ℝ), .binary 12 .add 10 13, .literal 13 1]

def readRow (r : Nat) : Engine.NativeReal.Code :=
  (emit (prepareRow r) r).thenDo (Copy.code (r+10))

-- Sketch: Address computation uses one fixed record width.
-- The actual copy is six scalar loads/stores with cursor advances.
theorem readRow_runs (r : Nat) {p : Nat} (a : Columns p) (j : Fin p)
    (s : Control) (t : Memory) (hbase : s 9=(a.table:ℝ)) (hindex : s 10=(j.val:ℝ))
    (ht : (workspace r).Rep s t) (ho : r+32≤a.table) :
    ∃ u, (readRow r).Runs sem t u 37 ∧
      (∀ k<6, u.read (r+16+k)=t.read (rowAddr a j+k)) ∧
      (∀ k : Fin 32, k.val<10 → u.read (r+k.val)=s k) ∧
      PreservesOutside t u (workspace r).contains := by
  obtain ⟨v,hv,hstate,hframe⟩ := emit_runs (prepareRow r) s r t ht
  let A := rowAddr a j
  have h10 : v.read (r+10)=(A:ℝ) := (hstate (10:Fin 32)).trans (by
    simp +decide [prepareRow,read_step,Step.target,Step.value,evalOp,hbase,hindex,
      A,rowAddr,Nat.cast_add,Nat.cast_mul,mul_comm])
  have h11 : v.read (r+11)=((r+16:Nat):ℝ) := (hstate (11:Fin 32)).trans (by
    simp +decide [prepareRow,read_step,Step.target,Step.value])
  have h12 : v.read (r+12)=((A+6:Nat):ℝ) := (hstate (12:Fin 32)).trans (by
    simp +decide [prepareRow,read_step,Step.target,Step.value,evalOp,hbase,hindex,
      A,rowAddr,Nat.cast_add,Nat.cast_mul,mul_comm,add_assoc])
  have h13 : v.read (r+13)=1 := (hstate (13:Fin 32)).trans (by
    simp +decide [prepareRow,read_step,Step.target,Step.value])
  have hA : r+32≤A := by unfold A rowAddr; omega
  obtain ⟨u,hu,_,_,_,_,hvals,hrest⟩ := Copy.runs (r+10) A (r+16) 6 v h10 h11 h12 h13
    (by intro k hk _; unfold Copy.reserved; omega)
    (by intro k hk _; unfold Copy.reserved; omega) (.inr (by omega))
  refine ⟨u,hv.thenDo hu,?_,?_,?_⟩
  · intro k hk
    exact (hvals k hk).trans (hframe _ (outside r _ (by omega)))
  · intro k hk
    have hne10 : k≠10 := by intro h; have := congrArg Fin.val h; omega
    have hne11 : k≠11 := by intro h; have := congrArg Fin.val h; omega
    have hne12 : k≠12 := by intro h; have := congrArg Fin.val h; omega
    have hne13 : k≠13 := by intro h; have := congrArg Fin.val h; omega
    rw [hrest _ (by unfold Copy.reserved; omega)]
    exact (hstate k).trans (by simp [prepareRow,read_step,Step.target,hne10,hne11,hne12,hne13])
  · intro k hk
    exact (hrest k (by
      intro h
      apply hk
      change r≤k ∧ k<r+32
      unfold Copy.reserved at h
      omega)).trans (hframe k hk)

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection

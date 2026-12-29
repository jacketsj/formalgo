import MachineKit.RealExpanded.Control
import MachineKit.Blocks

/-!
# Entire natural execution on the expanded real RAM

Each source step's exact successor is represented by the checked
native fragment. Composing those fragment traces preserves the
entire natural register, heap and tape state. The instruction fee
is constant except for natural quotient, whose actual doubling
and descending comparison loops cost logarithmically in the cap.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal
open MachineKit.Portable (regAddr reals)

/-- Exact native run with the same logical terminal state and a
uniform price for every source step of the bounded natural run. -/
def Simulates (p : NatProg) (B W : Nat) (s f : NatState) (k : Nat) : Prop :=
  ∀ t, Rep B s t → ∃ u n, Rep B f u ∧ PreservesOutside t u (structuralCell B) ∧ n ≤ instructionFee W*k ∧
    (program p).run sem n ⟨start p s.pc,t⟩ = .halted ⟨start p f.pc,u⟩

-- Sketch: A nonbranching fragment transfers to the represented next
-- source state. Its finite execution cost and the suffix allowance
-- add, so each source step consumes at most one instruction fee.
private theorem prepend {p : NatProg} {B W : Nat} {s f s' : NatState} {i : NatInstr} {k : Nat}
    (hf : p[s.pc]? = some i) (hdest : ∀ b, destination s.pc i b = s'.pc)
    (tail : Simulates p B W s' f k)
    (step : ∀ t, Rep B s t → ∃ u n, (lower i).Runs sem t u n ∧ n ≤ instructionFee W ∧ Rep B s' u ∧ PreservesOutside t u (structuralCell B)) :
    Simulates p B W s f (k+1) := by
  intro t ht
  obtain ⟨u,n,hu,hn,hrep,hfr⟩ := step t ht
  obtain ⟨v,m,hv,hfr',hm,hrun⟩ := tail u hrep
  refine ⟨v,n+m,hv,structural_trans hfr hfr',?_,(advance hf hu hdest m).trans hrun⟩
  rw [Nat.mul_succ]
  omega

-- Sketch: The natural-run induction selects the actual native
-- instruction lowering. Each branch has one native comparison,
-- and the quotient case uses the established variable-length
-- region. No instruction is simulated solely by an arithmetic
-- postcondition without a physical trace.
theorem simulate {p : NatProg} {B W maxMem maxTape k : Nat} {s f : NatState}
    (run : NatRun p W maxMem maxTape s f k) : Simulates p B W s f k := by
  induction run with
  | halt s h =>
    exact fun t ht => ⟨t,1,ht,(fun _ _ => rfl),by unfold instructionFee; omega,stop h t⟩
  | const hf _ _ ih =>
    refine prepend hf (fun _ => rfl) ih fun t ht => ?_
    obtain ⟨u,hu,hr,hfr⟩ := constant_step ht _ _
    exact ⟨u,1,hu,by unfold instructionFee; omega,hr,hfr⟩
  | copy hf _ ih =>
    refine prepend hf (fun _ => rfl) ih fun t ht => ?_
    obtain ⟨u,hu,hr,hfr⟩ := copy_step ht _ _
    exact ⟨u,1,hu,by unfold instructionFee; omega,hr,hfr⟩
  | bin hf hv _ ih =>
    exact prepend hf (fun _ => rfl) ih fun t ht => binary_step ht _ _ _ _ hv
  | loadMem hf _ _ _ ih =>
    refine prepend hf (fun _ => rfl) ih fun t ht => ?_
    obtain ⟨u,hu,hr,hfr⟩ := loadMem_step ht _ _
    exact ⟨u,6,hu,by unfold instructionFee; omega,hr,hfr⟩
  | storeMem hf _ _ ih =>
    refine prepend hf (fun _ => rfl) ih fun t ht => ?_
    obtain ⟨u,hu,hr,hfr⟩ := storeMem_step ht _ _
    exact ⟨u,6,hu,by unfold instructionFee; omega,hr,hfr⟩
  | loadTape hf _ _ _ ih =>
    refine prepend hf (fun _ => rfl) ih fun t ht => ?_
    obtain ⟨u,hu,hr,hfr⟩ := loadTape_step ht _ _
    exact ⟨u,6,hu,by unfold instructionFee; omega,hr,hfr⟩
  | storeTape hf _ _ _ ih =>
    refine prepend hf (fun _ => rfl) ih fun t ht => ?_
    obtain ⟨u,hu,hr,hfr⟩ := storeTape_step ht _ _
    exact ⟨u,6,hu,by unfold instructionFee; omega,hr,hfr⟩
  | @branchTrue l r yes no s f k hf he _ ih =>
    intro t ht
    obtain ⟨v,n,hv,hfr,hn,hrun⟩ := ih t (ht.atPC yes)
    have hb : sem.exec (equal (regAddr l) (regAddr r)) t = (some true,t) := by
      simpa only [he,decide_true] using branch_step ht l r
    have hstep := advance_single hf (equal (regAddr l) (regAddr r)) rfl t t true hb n
    refine ⟨v,n+1,hv,hfr,?_,?_⟩
    · rw [Nat.mul_succ]
      unfold instructionFee at *
      omega
    · exact hstep.trans hrun
  | @branchFalse l r yes no s f k hf he _ ih =>
    intro t ht
    obtain ⟨v,n,hv,hfr,hn,hrun⟩ := ih t (ht.atPC no)
    have hb : sem.exec (equal (regAddr l) (regAddr r)) t = (some false,t) := by
      simpa only [he,decide_false] using branch_step ht l r
    have hstep := advance_single hf (equal (regAddr l) (regAddr r)) rfl t t false hb n
    refine ⟨v,n+1,hv,hfr,?_,?_⟩
    · rw [Nat.mul_succ]
      unfold instructionFee at *
      omega
    · exact hstep.trans hrun
  | jump hf _ ih =>
    refine prepend hf (fun _ => rfl) ih fun t ht => ?_
    exact ⟨t,1,CodeFragment.runs_single (reals.skip t),by unfold instructionFee; omega,ht.atPC _,fun _ _ => rfl⟩

end MachineKit.RealExpanded

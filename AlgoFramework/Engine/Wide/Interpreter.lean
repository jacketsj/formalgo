import Engine.Wide.TransitionCode
import MachineKit.VerifiedCountdown

/-! # Preserve the small-word interpreter layout on every execution

The bank never changes length, and fresh values stored in it
are bits. All successor counters come from the unchanged
instruction table. The invariant works even for a malformed
table, regardless of the meaning of any opcode.
-/
namespace Engine.Wide.VM
open MachineKit.Control

variable (a : Arithmetic)

theorem live {m : Nat} (hm : 1 < m) (x : State) (hx : SizeOK m x) :
    SizeOK m (step a x) := by
  let r := instruction x.1
  let args := arguments x
  let z := a.out args.1
  let w := (width x.1,args.2.2.1,z.1,x.2)
  change SizeOK m ((fuel x-1,stopped r,advance r z.2,width x.1,extent x.1,
    program x.1),Bank.write w)
  rcases SizeOK.pair_iff.mp hx with ⟨hh,hb⟩
  rcases SizeOK.pair_iff.mp hh with ⟨hf,h₁⟩
  rcases SizeOK.pair_iff.mp h₁ with ⟨_,h₂⟩
  rcases SizeOK.pair_iff.mp h₂ with ⟨_,ht⟩
  have hp : SizeOK m (program x.1) := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp ht).2).2
  have hr := fetch_scalar hp (by omega) (pc x.1)
  refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ?_,
    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ?_,SizeOK.pair_iff.mpr
      ⟨SizeOK.nat_iff.mpr ?_,ht⟩⟩⟩,?_⟩
  · exact (Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hf)
  · unfold stopped
    split <;> omega
  · unfold advance
    split
    · exact hr.1
    · exact hr.2
  · have h := SizeOK.list_iff.mp hb
    have hs := Bank.write_safe w m (fun v hv => (a.safe args.1 v hv).trans_lt hm)
      h.2 (by omega)
    exact SizeOK.list_iff.mpr ⟨hs.1.trans_lt h.1,hs.2⟩

noncomputable def stable : IterationBound (Kernel.call (step a) (stepCode a).plan.cost) where
  cap := Envelope.stable
  inv m _ x := 1 < m → SizeOK m x
  start h _ := h
  step := by
    intro m k x y j h he hm
    obtain ⟨rfl,_⟩ := he
    exact live a hm x (h hm)
  fits hm h := h hm

instance : Growth fuel := by unfold fuel; infer_instance

noncomputable def more := compile_checked_probe(Countdown.more fuel flag)

def run := Countdown.output fuel flag (step a)

noncomputable def region : VerifiedRegion (run a) :=
  VerifiedRegion.countdown fuel flag (step a) (stepCode a) more
    (fun x _ => step_fuel a x) (stable a)

end Engine.Wide.VM

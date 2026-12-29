import BlockFlow.Applications.Circuit.Local.RawCall
import BlockFlow.Applications.Circuit.Local.Final.Raw
import BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup.Program
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed.Public

/-! # Raw circuit programs for stored replay
Compute the settings directly from the given cuts. In particular,
failed hierarchy replies need no block validity witness to run.
-/
namespace BlockFlow.Applications.Circuit.Local.Stored.RawCall
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
    (C : ∀ B,BlockCost P.block B) (p : Prepared P.block C)
    (d : Problem (problem P N C)) (a : ℕ)

noncomputable def program {s : IpmState (problem P N C)} (h : Raw.Ready d s)
    (cs : Raw.Cuts (problem P N C)) : Program :=
  let S := Raw.saddle d a h cs
  let n := RawSetup.denominator d a h cs
  let ε := (RawSetup.numbers d a h cs).halfTolerance / 4
  RawSetup.program d a h cs (CallSetup.slots S)
    (CallSetup.answer S n (run P N C p d a h cs))
    (Final.rawProvider P N C p d a h cs (bound P C) n ε)

set_option maxHeartbeats 1000000 in
theorem program_good (c : Work.ActiveJob d a) :
    program P N C p d a (Raw.ready d c.active) c.cuts =
      ((family P N C p d a).provide c.toCall).program := by
  rfl

noncomputable def programs : Programs (family P N C p d a) where
  build h cs _ := program P N C p d a h cs
  good := program_good P N C p d a

end BlockFlow.Applications.Circuit.Local.Stored.RawCall

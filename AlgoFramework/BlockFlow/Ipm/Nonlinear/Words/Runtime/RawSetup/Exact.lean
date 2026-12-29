import BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup.Program
import BlockFlow.Ipm.Nonlinear.Words.Runtime.RawAnswer
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed.Raw
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Exact

/-! # Actual raw program for the exact-derivative family

For any raw numerical input, use the proof-independent common
grid, the guarded exact local derivative observation, and the
ordinary-grid F estimates. The builder does not construct a Call,
an exact solution witness, or a cut-quality certificate. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Ipm.Nonlinear.Raw BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed
open BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {I : BlockInstance} (d : Problem I) (a : Nat)
  {s : IpmState I} (h : Ready d s) (cs : Cuts I)

/-- The raw local callback has the same guarded search tolerance
and precision as the installed exact-derivative family. -/
noncomputable def response : Response (saddle d a h cs) :=
  oracleResponse d a h cs (storedTolerance d a h cs) (margin d a h cs)
    (responseBits d a h cs) (radius d a h cs)

-- Sketch: the raw controls agree with the valid call controls,
-- and the designated guarded oracle is the family's exact local one.
theorem response_good (c : Work.ActiveJob d a) :
    response d a (ready d c.active) c.cuts=exactLocal c.toCall (width I) :=
  oracleResponse_good d a c

/-- Raw packed program for arbitrary numerically ready stage and cuts.
All non-oracle arrays are prepared by RawSetup.program. -/
noncomputable def exactProgram : Program :=
  let S := saddle d a h cs
  let n := denominator d a h cs
  program d a h cs (slots S) (answer S n (response d a h cs)) (Exact.evaluate S n)

-- Sketch: the raw builder uses the same numerical grid, slots,
-- local callback, final F estimates and generic sparse program as
-- the exact family mounted on a genuine call.
theorem exactProgram_good {L : ℝ} (hc : I.SmoothCosts L) (c : Work.ActiveJob d a) :
    exactProgram d a (ready d c.active) c.cuts=((Exact.family d hc a).provide c.toCall).program := by
  rfl

/-- The raw exact-derivative packed provider, independent of cut
quality and active-state proofs on its runtime branch. The good
equation supplies all hypotheses of the installed shared tape. -/
noncomputable def exactPrograms {L : ℝ} (hc : I.SmoothCosts L) :
    Programs (Exact.family d hc a) where
  build h cs _ := exactProgram d a h cs
  good c := exactProgram_good d a hc c

end BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup

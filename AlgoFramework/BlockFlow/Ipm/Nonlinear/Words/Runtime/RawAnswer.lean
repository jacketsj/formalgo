import BlockFlow.Ipm.Nonlinear.Cache.Live.ExactLocal
import BlockFlow.Ipm.Nonlinear.Tape.TrialRaw

/-! # Guarded local response from the raw numerical stage
Only the stage and actual cut list determine the saddle data and
local gradient oracle. The agreement proof uses a valid driver job.
-/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Gen.Curvature BlockFlow.Ipm.Nonlinear.Cache

variable {I : BlockInstance} (d : Problem I) (a : ℕ)
    {s : IpmState I} (h : Raw.Ready d s) (cs : Raw.Cuts I)

noncomputable def oracleResponse (ω ρ : ℝ) (B : Fin (Raw.saddle d a h cs).q → ℕ)
    (R : ℝ) : Response (Raw.saddle d a h cs) :=
  let S := Raw.saddle d a h cs
  let hyp := Raw.safe d h (Raw.qualityCert d a) cs
  fun r v i =>
    let idx := Oracle.fiberIndex S i
    let g := Oracle.localCost (y:=s.y) hyp h.scale i idx
    let src := Oracle.sourceData (y:=s.y) hyp h.scale i idx
    let f := Oracle.blockMapM idx src (fun z => pure (costGrad g z))
    ((evalExact (responseM ((Data.canonical S).guarded ρ)
        (State.canonical S r v) (axisIndex S i) f R (ω/2) (B i) (B i+B i))).map Prod.snd).getD r

theorem oracleResponse_good (c : Work.ActiveJob d a) :
    oracleResponse d a (Raw.ready d c.active) c.cuts (Live.storedTolerance c.toCall (Raw.width I))
      (Live.margin c.toCall (Raw.width I))
      (fun i => Live.bitsAt c.toCall (Raw.width I) i (Live.storedTolerance c.toCall (Raw.width I))) (Live.R c.toCall) =
      Live.exactLocal c.toCall (Raw.width I) := by
  rfl

end BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup

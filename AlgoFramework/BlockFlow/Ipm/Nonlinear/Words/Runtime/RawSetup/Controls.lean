import BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup.Numbers
import BlockFlow.Ipm.Nonlinear.Raw.Budget

/-! # Stored solver controls from raw input

The raw stage and its actual cut list determine the stored trial
settings. The input needs only Ready, which gives the numerical
saddle parameters. On a genuine call every control agrees with the
already verified installed trial. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup
open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Nonlinear.Raw
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Rbcd.BlockSolver BlockFlow.Rbcd.BlockSolver.GridResponse

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {I : BlockInstance} (d : Problem I) (a : Nat)
  {s : IpmState I} (h : Ready d s) (cs : Cuts I)

noncomputable def numbers : Numbers :=
  let u := config d a h cs
  let p := params d s (cutQuality d.R a) cs
  let LF := Local.lip I p.alpha d.L (p.alpha*p.h^2*(3*u.initial^2)) (200*I.m/d.ε)
  ⟨u.initial,2*cutOverlap d.R+1,width I,width I*(2*cutOverlap d.R+1),
    LF,p.eta,u.b.gap,u.b.K⟩

noncomputable def radius : ℝ := responseBound (config d a h cs).initial
noncomputable def margin : ℝ := (config d a h cs).radius/2
noncomputable def rootTolerance : ℝ :=
  rootError (config d a h cs).initial (width I) (config d a h cs).b

noncomputable def storedTolerance : ℝ :=
  solveTolerance (radius d a h cs) (width I) (config d a h cs).radius
    (config d a h cs).lip (rootTolerance d a h cs)

noncomputable def storedBits : Nat :=
  GridResponse.gridBits (config d a h cs).radius (config d a h cs).lip (rootTolerance d a h cs)

noncomputable def responseBits (i : Fin (saddle d a h cs).q) : Nat :=
  BlockSolver.bits (saddle d a h cs) i (radius d a h cs) (storedTolerance d a h cs/3)
    (margin d a h cs) (config d a h cs).lip+1

noncomputable def denominator : Nat :=
  2^max (max (storedBits d a h cs) ((numbers d a h cs).gridBits (saddle d a h cs)))
    ((numbers d a h cs).correctionBits (saddle d a h cs))

variable {d a} (c : Work.ActiveJob d a)

-- Sketch: the raw settings reproduce the numerical fields of the
-- certified trial, independent of its response and proof objects.
theorem numbers_eq (u : Response c.toCall.saddle) (hu : CallApprox c.toCall (width I) u) (hk : BlockWidth I (width I)) :
    numbers d a (ready d c.active) c.cuts=Numbers.ofTrial (ofCall c.toCall (width I) hk u hu) := rfl

-- Sketch: both calculations use the same raw initial bound,
-- selected block regularity and tightened root tolerance.
theorem radius_eq : radius d a (ready d c.active) c.cuts=BlockFlow.Ipm.Nonlinear.Cache.Live.R c.toCall := rfl

theorem margin_eq : margin d a (ready d c.active) c.cuts=BlockFlow.Ipm.Nonlinear.Cache.Live.margin c.toCall (width I) := rfl

theorem storedTolerance_eq :
    storedTolerance d a (ready d c.active) c.cuts=BlockFlow.Ipm.Nonlinear.Cache.Live.storedTolerance c.toCall (width I) := rfl

theorem responseBits_eq (i : Fin c.toCall.saddle.q) :
    responseBits d a (ready d c.active) c.cuts i=bitsAt c.toCall (width I) i (BlockFlow.Ipm.Nonlinear.Cache.Live.storedTolerance c.toCall (width I)) := rfl

-- Sketch: the common grid takes exactly the installed maxima over
-- the sampler, response, residual, predictor and correction bits.
theorem denominator_eq (hk : BlockWidth I (width I)) :
    denominator d a (ready d c.active) c.cuts=CallSetup.denominator c.toCall hk := rfl

end BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup

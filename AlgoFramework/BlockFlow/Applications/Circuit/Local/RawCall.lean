import BlockFlow.Applications.Circuit.Local.Stored
import BlockFlow.Ipm.Nonlinear.Words.Runtime.RawAnswer
import BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup.Controls

/-! # Circuit response on a raw refinement
The integer precision for a circuit probe uses the actual block rate
and raw settings. The installed family uses these same values on
valid reference jobs. No output quality predicate is evaluated.
-/
namespace BlockFlow.Applications.Circuit.Local.Stored.RawCall
open Engine BlockFlow.Spec BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.CostTable BlockFlow.Ipm.Nonlinear.Cache
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd SaddleSystem BlockSolver Inexact Budget Oracle.ScaledProbe
open Precision Precision.FloatWords Precision.FloatWords.Ratio Precision.Rational
open BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

section
variable {I : BlockInstance} (d : Problem I) (a : ℕ)
    {s : IpmState I} (h : Raw.Ready d s) (cs : Raw.Cuts I)

local notation "sys" => Raw.saddle d a h cs
local notation "hyp" => Raw.safe d h (Raw.qualityCert d a) cs

noncomputable def accuracy {l : ℕ} (i : Fin (sys).q) (idx : Fiber sys i ≃ Fin l)
    (ω : ℝ) (r : Fin (sys).N → ℝ) (v : Fin (sys).p → ℝ) : ℝ :=
  let u := Raw.config d a h cs
  let p := Raw.params d s (cutQuality d.R a) cs
  let R := radius d a h cs
  let ρ := margin d a h cs
  let base := 200 * I.m / d.ε
  let P := (5*d.L+1)*base + (I.m+1) + p.alpha*p.h*u.initial
  let src := Oracle.sourceData (y:=s.y) hyp h.scale i idx
  let A := l * absFee src ((sys).blockRate r v i) R ρ base base P (I.m+1)
    (R+(2*cutOverlap d.R+3)*R) 1
  let D := l * relFee src R ρ 1
  min (ω/6) (retained sys i R (ω/3) ρ u.lip * ω/(12*R)) / (1+A+D*(ω/3))

noncomputable def observeAt {l : ℕ} (i : Fin (sys).q) (idx : Fiber sys i ≃ Fin l)
    (r : Fin (sys).N → ℝ) (v : Fin (sys).p → ℝ) (cost : Oracle.CostCall ℝ l) :=
  let f := Oracle.blockMapM idx (Oracle.sourceData (y:=s.y) hyp h.scale i idx) cost
  let b := responseBits d a h cs i
  ((evalExact (responseM ((Data.canonical sys).guarded (margin d a h cs))
    (State.canonical sys r v) (axisIndex sys i) f (radius d a h cs)
    (storedTolerance d a h cs/2) b (b+b))).map Prod.snd).getD r

end

variable {n m J K : ℕ} (P : Partition m J K) (N : Network n m)
    (C : ∀ B,BlockCost P.block B) (p : Prepared P.block C)
    (d : Problem (problem P N C)) (a : ℕ)
    {s : IpmState (problem P N C)} (h : Raw.Ready d s) (cs : Raw.Cuts (problem P N C))

noncomputable def run : Response (Raw.saddle d a h cs) := fun r v i =>
  let H := Raw.safe d h (Raw.qualityCert d a) cs
  match Oracle.blockAt (y:=s.y) H h.scale i with
  | .inr (.inr B) =>
    let b := loadBlock (y:=s.y) H h.scale B
    let idx := loadFiberIndex (y:=s.y) H h.scale p.valid p.ranks p.rank_valid B
    let bits := precisionBits (bound P C) (accuracy d a h cs b idx (storedTolerance d a h cs) r v)
    observeAt d a h cs b idx r v (fun z => pure fun j =>
      signedReal bits (finiteService bits (p.table.get B) (literalRound bits)
        (fun j => literalRound bits (z j))).gradient[j.val])
  | _ => observeAt d a h cs i (Oracle.fiberIndex _ i) r v (fun _ => pure fun _ => 0)

theorem run_good (c : Work.ActiveJob d a) :
    run P N C p d a (Raw.ready d c.active) c.cuts =
      response P N C p c.toCall (Raw.width (problem P N C)) := by
  rfl

end BlockFlow.Applications.Circuit.Local.Stored.RawCall

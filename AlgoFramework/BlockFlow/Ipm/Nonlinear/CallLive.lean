import BlockFlow.Ipm.Nonlinear.Call
import BlockFlow.Word.Controller

/-! # A refinement call at the finite controller's trimmed cursor

The controller runs the certified schedule `scheduleAt d τ` and trims a rounded
point, so its calls are not of the exact-trim form `Call.ofActive`. Every fact of
`Call` still follows from `Live` and `TrimReady`. The schedule facts used here are
those of the frozen `Word/Rounding` interface.
-/
namespace BlockFlow.Ipm.Nonlinear.Call

open BlockFlow.Word BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Gen
open BlockFlow.Impl.Finite.Outer

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}

/-- The call at a live cursor of the block controller and its ready trimmed point. -/
noncomputable def ofLive {τ : ℝ} (hτ : StartTau I d.f0 d.L d.R τ) {C S : ℕ}
    {c : BlockCursor I} {p : PointData I.n I.m I.J} (live : Live d τ C S c)
    (ready : TrimReady d τ C S c p) (quality : 0 ≤ q)
    (reply : SparseCutReply I
      (p.model S ((scheduleAt d τ).stage c.phase) (5 * (scheduleAt d τ).gamma c.left)).X
      q overlap) :
    Call d q overlap where
  t := p.model S ((scheduleAt d τ).stage c.phase) (5 * (scheduleAt d τ).gamma c.left)
  trimmedInv := ready.trimmed
  centerCost Xs hXs :=
    (stageFacts_at d.feasible d.curvature d.edges d.data hτ d.eps_pos d.eps_le
      d.delta_pos).center_cost c.phase live.active.valid live.active.scale Xs hXs
  range :=
    scheduled_point_bounds_at d.feasible d.curvature d.edges d.data hτ c.phase
      live.active.valid ready.trimmed.pos fun Xs hXs =>
        (ready.trimmed.progress Xs hXs).trans ready.trimmed.gamma_le
  gammaLower := by
    have h : 1 / dyadicScale d.R ^ 169 ≤ (scheduleAt d τ).gamma c.left :=
      (chosen_gamma_bounds_at (I := I) (f0 := d.f0) (τ := τ) d.data.two_le d.edges c.left).1
    have h0 : (0 : ℝ) ≤ 1 / dyadicScale d.R ^ 169 := by
      have hB : 0 < dyadicScale d.R := by linarith [d.data.two_le.trans (le_dyadicScale d.R)]
      positivity
    change _ ≤ 5 * (scheduleAt d τ).gamma c.left
    linarith
  quality := quality
  reply := reply

end BlockFlow.Ipm.Nonlinear.Call

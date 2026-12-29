import BlockFlow.Ipm.Nonlinear.Cap.Amplify
import BlockFlow.Ipm.Nonlinear.Refine.Rounded

/-! # The residual failure probability of a single planned trial -/
namespace BlockFlow.Ipm.Nonlinear.Cap

open Refine Engine Engine.Independent Engine.Stochastic Rbcd Rbcd.Budget Saddle Spec

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (k : ℕ)

noncomputable def top := rate (initialBound c) ((2 * overlap + 1 : ℝ) * k)

abbrev Draw := Fin (callPlan c k).D × Fin (callPlan c k).D

noncomputable def process (resp : Response c.saddle) : Process (Draw c k) (Iter c.saddle) :=
  c.saddle.genProcess (c.saddle.sel2 (top c k) (callPlan c k).D)
    resp (cutoff (initialBound c))

-- Sketch: Apply the trial bound before charging for the block solves.
-- The rate, gap, precision and sample alphabet all come from the plan.
theorem trial (hk : BlockWidth I k) (resp : Response c.saddle) (ha : CallApprox c k resp) :
    (Law.uniform (Fin (callPlan c k).K → Draw c k)).event
      (fun g => ¬ Algo.Passes c.saddle c.params.eta
        ((process c k resp).run (List.ofFn g) (0,0))) ≤ 1 / 4 := by
  obtain ⟨rs,vs,hsol,hu⟩ := call_initial c
  have ht := c.active.ipm.1.tau_pos.le
  have hd := system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp ht hk
  have hsup := system_block_support_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp ht hk c.reply.property.overlap
  have hr := (system_rowSupport_with c.reply.property.overlap :
      c.saddle.RowSupport _)
  have reg := approx_region_chosen hu hd hk.1 (callResponse_spec c) (callRadius_pos c)
    c.valid.eta_pos (callLip_nonneg c) (by positivity) ha (call_local c hsol hu)
  have h := attempt_quarter hsol (callResponse_spec c) hu
    (fun j => by have m := hr.mass j; push_cast at m; exact m) (by positivity)
    (fun i => by exact_mod_cast hd i) (by positivity) hsup reg (callPlan_budget c k)
  refine le_trans (Law.event_mono _ ?_) h
  intro g hg
  unfold Refine.attempt
  exact if_neg hg

end BlockFlow.Ipm.Nonlinear.Cap

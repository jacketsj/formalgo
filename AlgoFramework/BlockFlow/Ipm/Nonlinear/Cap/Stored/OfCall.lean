import BlockFlow.Ipm.Nonlinear.Cap.Stored.Grid
import BlockFlow.Ipm.Nonlinear.Cap.Stored.Retry
import BlockFlow.Ipm.Nonlinear.Cap.Trial

/-! # The same stored trial for every live nonlinear call -/
namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (k : ℕ)

/-- The reference solution occurs only in proof data. All external
settings come from the existing nonlinear call plan. -/
noncomputable def ofCall (hk : BlockWidth I k) (resp : Response c.saddle)
    (ha : CallApprox c k resp) : Trial c.saddle (callPlan c k).D (callPlan c k).K := by
  have hsol := (call_initial c).choose_spec.choose_spec.1
  have hu := (call_initial c).choose_spec.choose_spec.2
  have ht := c.active.ipm.1.tau_pos.le
  have hd := system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp ht hk
  have hsup := system_block_support_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I c.cuts.length)
      (eB := Ipm.Saddle.blockNum I) c.s.y c.s.st c.hyp ht hk c.reply.property.overlap
  have hr := (system_rowSupport_with c.reply.property.overlap :
      c.saddle.RowSupport _)
  have reg := approx_region_chosen hu hd hk.1 (callResponse_spec c) (callRadius_pos c)
    c.valid.eta_pos (callLip_nonneg c) (by positivity) ha (call_local c hsol hu)
  exact {
    rs := (call_initial c).choose
    vs := (call_initial c).choose_spec.choose
    U := initialBound c
    s := 2 * overlap + 1
    k := k
    Lc := k * (2 * overlap + 1)
    radius := callRadius c
    LF := callLip c
    η := c.params.eta
    ζ := (callPlan c k).gap
    ε := (callPlan c k).error
    resp := callResponse c
    approx := resp
    solution := hsol
    initial := hu
    rows := fun j => by have m := hr.mass j; push_cast at m; exact m
    hs := by simp
    dim := fun i => by exact_mod_cast hd i
    hk := by exact_mod_cast hk.1
    support := hsup
    exact_response := callResponse_spec c
    region := reg
    budget := callPlan_budget c k }

theorem ofCall_data (hk : BlockWidth I k) (resp : Response c.saddle)
    (ha : CallApprox c k resp) :
    (ofCall c k hk resp ha).approx = resp ∧ (ofCall c k hk resp ha).η = c.params.eta ∧
    (ofCall c k hk resp ha).U = initialBound c ∧ (ofCall c k hk resp ha).k = k :=
  ⟨rfl,rfl,rfl,rfl⟩

end BlockFlow.Ipm.Nonlinear.Cap.Stored

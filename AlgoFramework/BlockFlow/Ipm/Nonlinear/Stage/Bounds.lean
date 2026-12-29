import BlockFlow.Ipm.Nonlinear.Stage.Controller

/-!
# Public phase-index bound for stage pricing

The raw controller may be observed outside the invariant, so the
stage arithmetic is priced for any phase index. A public bound on
that index yields a uniform logarithmic power bill.
-/
namespace BlockFlow.Ipm.Nonlinear.Stage
open Engine BlockFlow.Spec Driver Loop BlockFlow.Applications.Power.Arithmetic
open Concrete

-- Sketch: The next penalty phase either increments its index or
-- resets to objective index zero.
theorem nextPenalty_index (h k : ℕ) : phaseIndex (nextPenalty h k) ≤ k+1 := by
  unfold nextPenalty
  split <;> simp [phaseIndex]

/-- Uniform stage fee given a bound on all incoming phase indices. -/
def controllerCap (I : BlockInstance) (K T : ℕ) : ℕ :=
  exitFee I.n I.m+statusFee I.n I.m T+(1+I.n+I.m+I.J)+(5+2*bits (K+1)+2*I.m+I.J)

-- Sketch: Either phase's newly constructed index is at most K+1.
-- Monotonicity of the bit length bounds the reconstruction fee.
theorem controllerFee_le (I : BlockInstance) (h T K : ℕ) (p : Phase) (hp : phaseIndex p ≤ K) :
    controllerFee I h T p ≤ controllerCap I K T := by
  have hb (q : Phase) (hq : phaseIndex q ≤ K+1) : stageAtFee I q+1 ≤ 5+2*bits (K+1)+2*I.m+I.J := by
    have he : bits (phaseIndex q) ≤ bits (K+1) := Nat.clog_mono_right _ (by omega)
    unfold stageAtFee
    omega
  cases p with
  | penalty k =>
    have hk : k ≤ K := hp
    have hnext := (nextPenalty_index h k).trans (Nat.succ_le_succ hk)
    have hh := hb (nextPenalty h k) hnext
    simp only [controllerFee,controllerCap]
    omega
  | objective k =>
    have hk : k ≤ K := hp
    have hh := hb (.objective (k+1)) (Nat.succ_le_succ hk)
    simp only [controllerFee,controllerCap]
    omega

-- Sketch: An exact starting point retains precisely the initial
-- numerical stage fields that later phase resets need.
theorem startM_initial {I : BlockInstance} {L : CostTable.Layout I.J I.K}
    (d : Problem I) (hl : CostTable.Valid L I.block) (ranks : Vector Nat I.J)
    (hr : CostTable.RankRep L ranks) (calls : CostTable.Calls L ℝ)
    (hc : CostTable.LocalSpec I hl ranks hr calls) :
    (evalExact (startM d calls)).st = Params.ofReal d.schedule.initial := by
  have h := startM_eval d hl ranks hr calls hc
  have hs := congrArg IpmState.st h
  change (evalExact (startM d calls)).st.real = d.schedule.stage (.penalty 0) at hs
  rw [Schedule.stage_initial] at hs
  exact congrArg Params.ofReal hs

end BlockFlow.Ipm.Nonlinear.Stage

import BlockFlow.Ipm.Nonlinear.Execution.Exact
import BlockFlow.Ipm.Nonlinear.Parameters.Precision
import BlockFlow.Ipm.Nonlinear.Parameters.Dispatch.Source
import BlockFlow.Ipm.Nonlinear.Adaptive.Kernel

/-! # Scalar settings used by the cached numerical program -/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec Driver Loop Gen BinaryReplay Raw Adaptive Tape.Installed

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

open Parameters Rbcd BlockSolver Rbcd.Budget

structure Controls (V : Type) (q : ℕ) where
  rate : V
  cutoff : V
  scales : ResponseScales V
  bits : Fin q → ℕ

variable {V : Type} {q : ℕ}

def rateFormula (u : V) (b k : ℕ) : Expr V :=
  200 * (800 + 300 * ((2 * Expr.lit (b:ℚ) + 1) * Expr.lit (k:ℚ))) * Expr.val u

def controlsM (u : SettingsOutput V) (b k fuel : ℕ) (axis : Fin q → ℕ) :
    Method (OpRet V) (Controls V q) := do
  let r ← (rateFormula u.initial b k).run
  let c ← (260 * Expr.val u.initial).run
  let s ← responseScalesM u k
  let digits ← Method.gather fun i => precisionM s (axis i) fuel
  pure ⟨r,c,s,fun i => (digits i).getD 0⟩

def controlsFee (q fuel : ℕ) := 50 + q * (2 * fuel + 70)

-- Sketch: A fixed formula for the rate, threshold and response
-- scales is followed by one bounded precision search per block.
theorem controls_within (u : SettingsOutput V) (b k fuel : ℕ) (axis : Fin q → ℕ)
    (hCost : ℕ) :
    (controlsM u b k fuel axis).Within (opFee hCost) (controlsFee q fuel) := by
  unfold controlsM controlsFee
  refine ((Expr.run_within (rateFormula u.initial b k) hCost).bind
    (m := 2 + (30 + q * (2 * fuel + 70))) ?_).mono ?_
  · intro r
    refine (Expr.run_within (260 * Expr.val u.initial) hCost).bind
      (m := 30 + q * (2 * fuel + 70)) ?_
    intro c
    refine (responseScalesM_within u k hCost).bind ?_
    intro s
    have hg := Impl.Fair.gather_within_sum (fee := fun _ => 2 * fuel + 70)
      (fun i => precisionM_within s (axis i) fuel hCost)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hg
    exact hg.bind (m := 0) fun _ => Method.within_pure _ _
  · have h : (rateFormula u.initial b k).fee ≤ 18 := by exact of_decide_eq_true rfl
    omega

variable (j : Job d a)
local notation "sys" => saddle d a j.ok j.cuts
local notation "cfg" => config d a j.ok j.cuts

noncomputable def axes (i : Fin (sys).q) := Fintype.card (Axis sys i)

noncomputable def settings : Controls ℝ (sys).q :=
  ⟨rate (cfg).initial ((2 * cutOverlap d.R + 1 : ℝ) * width I), cutoff (cfg).initial,
   ⟨Refine.responseBound (cfg).initial, Refine.rootError (cfg).initial (width I) (cfg).b,
     (cfg).radius, (cfg).lip⟩, (cfg).precision (width I) sys⟩

-- Sketch: The previous guard guarantees success of every search.
-- Thus the default for an exhausted search is unreachable here.
theorem controls_eval (u : SettingsOutput ℝ) (hu : u.raw = cfg) :
    evalExact (controlsM u (cutOverlap d.R) (width I) (Work.bitBudget d a) (axes j)) =
      settings j := by
  have h (i : Fin (sys).q) := precisionM_raw u (width I) sys i (Work.bitBudget d a)
  simp only [evalExact_bind, responseScalesM_eval, hu, if_pos (j.fits.precision _)] at h
  unfold controlsM
  simp only [evalExact_bind, evalExact_pure, eval_gather, responseScalesM_eval,
    axes, h, Option.getD_some]
  unfold settings
  rw [← hu]
  norm_num [Expr.run_eval, rateFormula, Expr.model, rate, cutoff, SettingsOutput.raw,
    OfNat.ofNat]

end BlockFlow.Ipm.Nonlinear.Execution

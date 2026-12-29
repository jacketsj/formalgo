import BlockFlow.MaxFlow.GridRoundDecision
import BlockFlow.Ipm.Driver.SupportInvariant

/-!
# L6/L7: mathematical driver with the actual grid stage end

The deterministic stage action uses the exact interpretation of the
represented exit service. Its passing flag is exactly the inequality
used by the IPM Dynamics. Each accepted flow has its actual integer
numerator on the common grid.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.Curvature BlockFlow.Gen.GridCertificate
open BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Certificate

variable (P : Input)

/-- Representability on the uniform common-denominator grid. -/
def GridRepresentation {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    (b : ℕ) (out : ExitResult (P.reduced F hcap)) : Prop :=
  ∃ N : Vector ℤ P.redEdges, ∀ e,
    out.flow e = ((vectorFn N e : ℤ) : ℝ) / 2 ^ b

/-- A finished state carries both the margin and the integer grid. -/
def StateGrid {F : ℕ} {hcap : ∀ e, 0 < P.cap e}
    (b : ℕ) : State (P.reduced F hcap) → Prop
  | .active _ _ _ => True
  | .finished out => Margin (exitMargin P.decisionScale) out ∧ P.GridRepresentation b out

/-- The mathematical interpretation of the actual exact-grid attempt. -/
noncomputable def gridModelAttempt (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (data : P.ExactGridData) (ell : ℕ) (s : IpmState (P.reduced F hcap)) : P.GridAttempt :=
  (evalExact (P.roundGridAttemptM data ell (Scalars.ofState s P.s))).value

/-- The grid attempt's certificate retains the exact input denominator. -/
-- Sketch: Evaluate the rounded words, then inspect gridCertPlan's fields.
theorem gridModelAttempt_denom (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (data : P.ExactGridData) (ell : ℕ) (s : IpmState (P.reduced F hcap)) :
    (P.gridModelAttempt F hcap data ell s).cert.denom = data.denom := by
  unfold gridModelAttempt
  rw [P.roundGridAttemptM_eval, P.gridAttemptPlan_cert, P.gridCertPlan_value]

/-- The mathematical output interpreted by the attempt's certificate. -/
noncomputable def gridModelOut (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (data : P.ExactGridData) (s : IpmState (P.reduced F hcap)) : ExitResult (P.reduced F hcap) :=
  (P.decisionGridInput F hcap s).result (gridSpanningForest data.graph)

/-- The actual stopping flag is the mathematical certificate inequality. -/
-- Sketch: The exact integer excess comparison is equivalent to its
-- real counterpart by positivity of the retained common denominator.
theorem gridModelAttempt_passes (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (data : P.ExactGridData) (ell : ℕ) (s : IpmState (P.reduced F hcap))
    (hr : P.DecisionTestRep F hcap (P.gridModelAttempt F hcap data ell s).cert
      (P.gridModelOut F hcap data s))
    (ht : (P.gridModelAttempt F hcap data ell s).test =
      (testPlan (P.gridModelAttempt F hcap data ell s).cert).value) :
    (P.gridModelAttempt F hcap data ell s).test.passes = true ↔
      Passes (costGrad (P.reduced F hcap).totalCost) 1 (1 / 4) (P.gridModelOut F hcap data s) := by
  rw [ht, testPlan_passes_iff _ hr.denom_pos, DecisionTestRep.excess_eq P hr]
  unfold certificateExcess Passes
  constructor <;> intro h <;> linarith

/-- The actual flag specifies the objective-phase stage transition. -/
noncomputable def gridObjectiveState (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (data : P.ExactGridData) (ell k : ℕ)
    (s : IpmState (P.reduced F hcap)) : State (P.reduced F hcap) :=
  let d := P.thresholdProblem F hF hcap
  if (P.gridModelAttempt F hcap data ell s).test.passes then
    .finished (P.gridModelOut F hcap data s)
  else
    .active (.objective (k + 1)) d.schedule.refinements
      (enterStage d.schedule (.objective (k + 1)) s.X (fun i => 2 * s.y i))

/-- An objective-stage transition determined by the actual grid
service is legal and preserves the additional grid invariant. -/
-- Sketch: The attempt represents a margin-preserving exact exit.
-- Acceptance returns its numerator; failure is the ordinary failed
-- certificate test and is impossible at the scheduled cap.
theorem gridObjectiveState_valid (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (data : P.ExactGridData) (ell : ℕ)
    (hell : ell = scaleBits P.decisionScale) (hd : ExactGridData.Rep P F (100 * ell) data)
    {k : ℕ} {s : IpmState (P.reduced F hcap)}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0 s) :
    Move (P.thresholdProblem F hF hcap).schedule (costGrad (P.reduced F hcap).totalCost)
      1 (1 / 4) (.active (.objective k) 0 s) (P.gridObjectiveState F hF hcap data ell k s) ∧
      P.StateGrid (100 * ell) (P.gridObjectiveState F hF hcap data ell k s) := by
  let d := P.thresholdProblem F hF hcap
  let a := P.gridModelAttempt F hcap data ell s
  let out := P.gridModelOut F hcap data s
  obtain ⟨hr, ht, hout, hmargin, _⟩ :=
    P.roundGridAttemptM_correct F hF hcap hs data ell hell hd
      (Scalars.ofState s P.s) (Scalars.ofState_rep s P.s)
  change P.DecisionTestRep F hcap a.cert out at hr
  have hpass := P.gridModelAttempt_passes F hcap data ell s hr ht
  unfold gridObjectiveState
  split
  next hp =>
    refine ⟨.finish k s out hout (hpass.mp hp), hmargin, a.cert.flow, ?_⟩
    intro e
    have h := congrFun hr.flow e
    change ((vectorFn a.cert.flow e : ℤ) : ℝ) / a.cert.denom = out.flow e at h
    have hden : a.cert.denom = 2 ^ (100 * ell) :=
      (P.gridModelAttempt_denom F hcap data ell s).trans hd.denom
    rw [hden] at h
    simpa using h.symm
  next hn =>
    have hfail := fun h => hn (hpass.mpr h)
    have hlt : k < d.schedule.doublings := by
      by_contra! hnot
      have hk : k ≤ d.schedule.doublings := hs.valid
      have heq := Nat.le_antisymm hk hnot
      have hcap' : 8 * (P.reduced F hcap).m ≤ s.st.tau * (1 / 4) := by
        rw [hs.stage_eq, heq]
        exact d.bounds.cap_scale
      exact hfail (passes_at_cap (by norm_num) le_rfl (by norm_num) hs.ipm.1.tau_pos hout hcap')
    exact ⟨.double k hlt s out hout hfail, trivial⟩

/-- The stage-end provider uses the schedule for the penalty
phase and the interpreted grid decision in the objective phase. -/
noncomputable def gridStageEnd (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (data : P.ExactGridData) (ell : ℕ)
    (hell : ell = scaleBits P.decisionScale) (hd : ExactGridData.Rep P F (100 * ell) data)
    (p : Phase) (s : IpmState (P.reduced F hcap))
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 p 0 s) :
    {t : State (P.reduced F hcap) //
      Move (P.thresholdProblem F hF hcap).schedule (costGrad (P.reduced F hcap).totalCost)
        1 (1 / 4) (.active p 0 s) t ∧ P.StateGrid (100 * ell) t} := by
  let d := P.thresholdProblem F hF hcap
  cases p with
  | penalty k =>
    have hk : k ≤ d.schedule.halvings := hs.valid
    by_cases hlt : k < d.schedule.halvings
    · exact ⟨_, .halve k hlt s, trivial⟩
    · have heq : k = d.schedule.halvings := by omega
      subst k
      exact ⟨_, .drop s, trivial⟩
  | objective k =>
    exact ⟨_, P.gridObjectiveState_valid F hF hcap data ell hell hd hs⟩

end BlockFlow.MaxFlow.Input

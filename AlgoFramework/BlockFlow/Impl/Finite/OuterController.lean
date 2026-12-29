import BlockFlow.Impl.Finite.OuterControllerBoundary
import BlockFlow.Impl.Finite.OuterMeterLoop

/-! Complete finite threshold controller. The open numerical
refinement receives the actual result of the singleton word trim.
Every other action, including the exact exit, is deterministic.
The three work counters and fair-request budget are independent
of the conditional local correctness law. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer
open scoped ENNReal

variable (P : Input) {Q : Type} {R : Q → Type}

/-- Uniform charged integer work for any completed-stage action. -/
def finiteBoundaryBill (ell : ℕ) : ℕ := 40*(P.n+P.redEdges+1)+P.gridDecisionBudget (100*ell)

/-- Actual stage boundaries fit the fixed integer budget
independently of the current numerical words. -/
-- Sketch: Add the exact exit work and at most one price/scale
-- doubling, or a linear penalty update.
theorem finiteBoundary_work (orig : Euler.Input P.n P.m) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) : (P.finiteBoundaryPlan orig b S c).cost ≤ P.finiteBoundaryBill b.ell := by
  cases hp : c.phase with
  | penalty k =>
    simp only [finiteBoundaryPlan,hp,finiteBoundaryBill,finitePenaltyPlan]
    by_cases hk : k < 8*b.ell
    · rw [if_pos hk,Charged.thenDo_cost,Charged.pay_cost,StageData.halve_cost]; omega
    · rw [if_neg hk,Charged.thenDo_cost,Charged.pay_cost,StageData.drop_cost]; omega
  | objective k =>
    have ho := P.finiteExitPlan_cost orig b.data b.ell S c.point c.stage.tau
    simp only [finiteBoundaryPlan,hp,finiteBoundaryBill,gridDecisionBudget,finiteObjectivePlan,Charged.thenDo_cost]
    cases hy : (P.finiteExitPlan orig b.data b.ell S c.point c.stage.tau).value with
    | no => simp only [Charged.pay_cost]; omega
    | yes f => simp only [Charged.pay_cost]; omega
    | retry =>
      by_cases hk : k < 12*b.ell
      · rw [if_pos hk,Charged.thenDo_cost,Charged.thenDo_cost,Charged.pay_cost,
          PointData.doublePricesPlan_cost,StageData.double_cost]; omega
      · rw [if_neg hk,Charged.pay_cost]; omega

/-- Include the actual trim and deterministic boundary allowances
in the numerical callback's uniform three-counter budget. -/
def finiteActionBill (ell : ℕ) (B : FiniteWork) : FiniteWork :=
  ⟨2,0,1380*P.redEdges*ell+20+P.finiteBoundaryBill ell⟩ + B

/-- One executable finite action. At a refinement, the actual
checked singleton trim precedes the open numerical callback.
A failed service response stops immediately. -/
def finiteStep (orig : Euler.Input P.n P.m) (b : P.Setup) (S : ℕ)
    (call : P.FiniteRefine R) (c : P.FiniteCursor) : Method R (FiniteMeter P.FiniteMove) :=
  match c.left with
  | 0 =>
    let z := P.finiteBoundaryPlan orig b S c
    pure ⟨z.value,⟨1,0,z.cost⟩⟩
  | r+1 => do
    let t := singletonTrimPlan c.point S (75*b.ell+3)
    match t.value with
    | none => pure ⟨.inr none,⟨1,0,t.cost⟩⟩
    | some q =>
      let z ← call c q
      pure ((z.map (fun out => match out with
        | none => .inr none
        | some p => .inl (FiniteCursor.advance P c r p))).prepend ⟨2,0,t.cost⟩)

variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
variable (a g S : ℕ)

/-- Good local refinement actions or deterministic boundaries
preserve the live ranked controller, with conditional risk at
most that of the one numerical callback. -/
-- Sketch: A represented live trim succeeds deterministically.
-- Map the callback's success law through the cursor update.
theorem finiteStep_almost (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : Setup.Rep P F b) (hS : BlockFlow.Ipm.GridTrim.sharpGrid P.decisionScale ≤ S)
    (call : P.FiniteRefine R) (provide : ∀ q, PMF (R q)) {risk : ℝ≥0∞}
    (hc : FiniteRefine.Correct P F hF hcap a g S call provide risk)
    (c : P.FiniteCursor) (hs : P.FiniteLive F hF hcap a g S c) :
    Almost ((P.finiteStep orig b S call c).interpret provide)
      (fun z => StopTape.progress (P.FiniteLive F hF hcap a g S) (P.finiteRank F hF hcap)
        (P.finiteGoal F) c z.value) risk := by
  cases hl : c.left with
  | zero =>
    have hp := P.finiteBoundary_correct F hF hcap a g S orig ho b hb
      ((BlockFlow.Ipm.GridTrim.sharpGrid_pos _).trans_le hS) c hl hs
    simp only [finiteStep,hl]
    change Almost (PMF.pure ⟨(P.finiteBoundaryPlan orig b S c).value,
      ⟨1,0,(P.finiteBoundaryPlan orig b S c).cost⟩⟩ : PMF (FiniteMeter P.FiniteMove)) _ _
    apply Almost.pure_of
    exact hp
  | succ r =>
    obtain ⟨q,hq,hready⟩ := P.finiteTrim_ready F hF hcap a g S b hb hS c hs
    simp only [finiteStep,hl,hq,Method.interpret_bind]
    have hgood := hc c q r hl hs hready
    apply Almost.map
    apply hgood.monoOn
    intro z _ hz
    obtain ⟨p,hp,ht⟩ := hz
    simp only [FiniteMeter.prepend,FiniteMeter.map,hp,StopTape.progress]
    refine ⟨ht,?_⟩
    unfold finiteRank FiniteCursor.advance
    rw [hl]
    exact Nat.lt_of_succ_le ((P.thresholdProblem F hF hcap).schedule.rank_refine c.phase r).le

include hF hcap

/-- Every complete path of the action pays its exact trim or
boundary work plus the actual callback meter, bounded by B. -/
-- Sketch: All three work fields accumulate independently and
-- the callback bound holds on all replies including bad states.
theorem finiteStep_work (orig : Euler.Input P.n P.m) (b : P.Setup) (hb : Setup.Rep P F b)
    (call : P.FiniteRefine R) (B : FiniteWork) (hcall : FiniteRefine.Bounded P call B)
    (c : P.FiniteCursor) :
    (P.finiteStep orig b S call c).Ensures (fun z => z.work ≤ P.finiteActionBill b.ell B) := by
  have hbound := P.finiteBoundary_work orig b S c
  have he : 75*b.ell+3=BlockFlow.Ipm.GridTrim.depth P.decisionScale := by rw [hb.bits]; rfl
  have ht := P.singletonTrim_cost F hcap hF c.point S
  rw [←he,←hb.bits] at ht
  let t := singletonTrimPlan c.point S (75*b.ell+3)
  have ht' : t.cost ≤ 1380*P.redEdges*b.ell+20 := ht
  have hb' : (⟨1,0,(P.finiteBoundaryPlan orig b S c).cost⟩ : FiniteWork) ≤ P.finiteActionBill b.ell B := by
    refine ⟨?_,?_,?_⟩
    · change 1 ≤ 2+B.structural; omega
    · exact Nat.zero_le _
    · change (P.finiteBoundaryPlan orig b S c).cost ≤ 1380*P.redEdges*b.ell+20+P.finiteBoundaryBill b.ell+B.integer
      omega
  have hf' : (⟨1,0,t.cost⟩ : FiniteWork) ≤ P.finiteActionBill b.ell B := by
    refine ⟨?_,?_,?_⟩
    · change 1 ≤ 2+B.structural; omega
    · exact Nat.zero_le _
    · change t.cost ≤ 1380*P.redEdges*b.ell+20+P.finiteBoundaryBill b.ell+B.integer
      omega
  cases hl : c.left with
  | zero =>
    simp only [finiteStep,hl,Method.ensures_pure]
    exact hb'
  | succ r =>
    cases hq : (singletonTrimPlan c.point S (75*b.ell+3)).value with
    | none =>
      simp only [finiteStep,hl,hq,Method.ensures_pure]
      exact hf'
    | some q =>
      simp only [finiteStep,hl,hq,Method.ensures_bind,Method.ensures_pure]
      refine (hcall c q).weaken ?_
      intro z hz
      apply FiniteWork.add_le_add _ hz
      exact ⟨le_rfl,le_rfl,by change t.cost ≤ 1380*P.redEdges*b.ell+20+P.finiteBoundaryBill b.ell; omega⟩

omit hF hcap

/-- Only the open callback consumes random requests. -/
-- Sketch: All deterministic trim, boundary and readout operations
-- are pure, so the actual callback allowance suffices.
theorem finiteStep_within (orig : Euler.Input P.n P.m) (b : P.Setup) (S : ℕ)
    (call : P.FiniteRefine R) (price : Q → ℕ) (B : ℕ)
    (hcall : ∀ c q, (call c q).Within price B) (c : P.FiniteCursor) :
    (P.finiteStep orig b S call c).Within price B := by
  cases hl : c.left with
  | zero => simp only [finiteStep,hl]; exact Method.within_pure _ _
  | succ r =>
    cases hq : (singletonTrimPlan c.point S (75*b.ell+3)).value with
    | none => simp only [finiteStep,hl,hq]; exact Method.within_pure _ _
    | some q => simp only [finiteStep,hl,hq]; exact (hcall c q).bind (m:=0) (fun _ => Method.within_pure _ _)

end BlockFlow.MaxFlow.Input

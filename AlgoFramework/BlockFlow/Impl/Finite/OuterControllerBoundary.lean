import BlockFlow.Impl.Finite.OuterCursor
import BlockFlow.Impl.Finite.OuterExit

/-! Deterministic completed-stage actions of the finite controller.
The exact penalty/scale words change at the prescribed boundaries;
the point stays on its common grid throughout. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer

variable (P : Input)

/-- A penalty boundary retains every coordinate of the finite
point and resets the public countdown. -/
def finitePenaltyPlan (ell k : ℕ) (p : PointData P.n P.redEdges P.redEdges)
    (st : StageData P.redEdges) : Charged P.FiniteMove :=
  if k < 8*ell then
    st.halve.thenDo fun z => Charged.pay 1 (.inl ⟨.penalty (k+1),169*ell,p,z⟩)
  else st.drop.thenDo fun z => Charged.pay 1 (.inl ⟨.objective 0,169*ell,p,z⟩)

/-- Objective boundary performs the exact directed-rounding grid
exit. A legal retry doubles both tau and the three price arrays;
public cap prevents uncontrolled retries on arbitrary input. -/
def finiteObjectivePlan (orig : Euler.Input P.n P.m) (b : P.Setup) (S k : ℕ)
    (p : PointData P.n P.redEdges P.redEdges) (st : StageData P.redEdges) : Charged P.FiniteMove :=
  (P.finiteExitPlan orig b.data b.ell S p st.tau).thenDo fun y =>
    match y with
    | .no => Charged.pay 1 (.inr (some none))
    | .yes f => Charged.pay 1 (.inr (some (some f)))
    | .retry =>
      if k < 12*b.ell then
        p.doublePricesPlan.thenDo fun q =>
        st.double.thenDo fun z => Charged.pay 2 (.inl ⟨.objective (k+1),169*b.ell,q,z⟩)
      else Charged.pay 1 (.inr none)

/-- Dispatcher for a completed stage. -/
def finiteBoundaryPlan (orig : Euler.Input P.n P.m) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) : Charged P.FiniteMove :=
  match c.phase with
  | .penalty k => P.finitePenaltyPlan b.ell k c.point c.stage
  | .objective k => P.finiteObjectivePlan orig b S k c.point c.stage

variable (F : ℕ) (hF : F  ≤  P.capSum) (hcap : ∀ e, 0 < P.cap e)
variable (a g S : ℕ)

/-- Each penalty boundary remains live and strictly decreases rank. -/
-- Sketch: Halve or drop using the original stage invariant,
-- exact represented parameter change and monotone price reserve.
theorem finitePenalty_correct (b : P.Setup) (hb : Setup.Rep P F b) (k : ℕ)
    (p : PointData P.n P.redEdges P.redEdges) (st : StageData P.redEdges)
    (hs : P.FiniteLive F hF hcap a g S ⟨.penalty k,0,p,st⟩) :
    StopTape.progress (P.FiniteLive F hF hcap a g S) (P.finiteRank F hF hcap)
      (P.finiteGoal F) ⟨.penalty k,0,p,st⟩ (P.finitePenaltyPlan b.ell k p st).value := by
  let d := P.thresholdProblem F hF hcap
  let C := publicIncrement a (scaleBits d.R) g
  have he : 169*b.ell=d.schedule.refinements := by rw [hb.bits]; rfl
  have hhalf : 8*b.ell=d.schedule.halvings := by rw [hb.bits]; rfl
  have hv := hs.1.valid
  unfold finitePenaltyPlan
  rw [he,hhalf]
  split
  · rename_i hk
    refine ⟨⟨?_,P.stageRep_halve F hF hcap st k hs.2.1,?_⟩,?_⟩
    · change ActiveInv d.schedule (costGrad (P.reduced F hcap).totalCost) 1 (.penalty (k+1))
        d.schedule.refinements (p.model S (d.schedule.stage (.penalty (k+1))) (d.schedule.gamma d.schedule.refinements))
      rw [d.schedule.gamma_initial]
      exact halve_active d p S k hk hs.1
    · intro i
      exact (hs.2.2 i).trans (priceAllowance_halve d.schedule C k hk)
    · exact Nat.lt_of_succ_le (d.schedule.rank_change (.halve k hk)).le
  · rename_i hk
    have hk' : k=d.schedule.halvings := by change k ≤ d.schedule.halvings at hv; omega
    subst k
    refine ⟨⟨?_,P.stageRep_drop F hF hcap st hs.2.1,?_⟩,?_⟩
    · change ActiveInv d.schedule (costGrad (P.reduced F hcap).totalCost) 1 (.objective 0)
        d.schedule.refinements (p.model S (d.schedule.stage (.objective 0)) (d.schedule.gamma d.schedule.refinements))
      rw [d.schedule.gamma_initial]
      exact drop_active d p S hs.1
    · intro i
      exact (hs.2.2 i).trans (priceAllowance_drop d.schedule C)
    · exact Nat.lt_of_succ_le (d.schedule.rank_change .drop).le

/-- Each objective boundary either certifies a terminal answer
or gives a live lower-rank doubled-stage cursor. -/
-- Sketch: The checked integer-grid exit supplies a legal retry
-- or valid answer. A legal retry pays exact doubling and rank.
theorem finiteObjective_correct (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : Setup.Rep P F b) (hS : 0 < S) (k : ℕ)
    (p : PointData P.n P.redEdges P.redEdges) (st : StageData P.redEdges)
    (hs : P.FiniteLive F hF hcap a g S ⟨.objective k,0,p,st⟩) :
    StopTape.progress (P.FiniteLive F hF hcap a g S) (P.finiteRank F hF hcap)
      (P.finiteGoal F) ⟨.objective k,0,p,st⟩ (P.finiteObjectivePlan orig b S k p st).value := by
  let d := P.thresholdProblem F hF hcap
  let C := publicIncrement a (scaleBits d.R) g
  have he : 169*b.ell=d.schedule.refinements := by rw [hb.bits]; rfl
  have hdouble : 12*b.ell=d.schedule.doublings := by rw [hb.bits]; rfl
  have hout := P.finiteExitPlan_correct F hF hcap p S hS hs.1 orig ho b.data b.ell hb.bits hb.grid st.tau hs.2.1.1
  unfold finiteObjectivePlan
  rw [Charged.thenDo_value]
  cases hey : (P.finiteExitPlan orig b.data b.ell S p st.tau).value with
  | no => rw [hey] at hout; exact ⟨none,rfl,hout⟩
  | yes f => rw [hey] at hout; exact ⟨some f,rfl,hout⟩
  | retry =>
    rw [hey] at hout
    obtain ⟨hk,hn⟩ := hout
    rw [hdouble,if_pos hk,he]
    refine ⟨⟨?_,P.stageRep_double F hF hcap st k hs.2.1,?_⟩,?_⟩
    · change ActiveInv d.schedule (costGrad (P.reduced F hcap).totalCost) 1 (.objective (k+1))
        d.schedule.refinements (p.doublePricesPlan.value.model S (d.schedule.stage (.objective (k+1)))
          (d.schedule.gamma d.schedule.refinements))
      rw [d.schedule.gamma_initial]
      exact double_active d p S k hn
    · intro i
      exact (doublePrices_bound p hs.2.2 i).trans (priceAllowance_double d.schedule C k hk)
    · exact Nat.lt_of_succ_le (d.schedule.rank_change (.double k hk)).le

/-- Every completed finite stage has a sound deterministic action. -/
-- Sketch: Dispatch the two phase-specific boundary proofs.
theorem finiteBoundary_correct (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (b : P.Setup) (hb : Setup.Rep P F b) (hS : 0 < S) (c : P.FiniteCursor)
    (hc : c.left=0) (hs : P.FiniteLive F hF hcap a g S c) :
    StopTape.progress (P.FiniteLive F hF hcap a g S) (P.finiteRank F hF hcap)
      (P.finiteGoal F) c (P.finiteBoundaryPlan orig b S c).value := by
  rcases c with ⟨phase,left,p,st⟩
  change left=0 at hc
  subst left
  cases phase with
  | penalty k => exact P.finitePenalty_correct F hF hcap a g S b hb k p st hs
  | objective k => exact P.finiteObjective_correct F hF hcap a g S orig ho b hb hS k p st hs

end BlockFlow.MaxFlow.Input

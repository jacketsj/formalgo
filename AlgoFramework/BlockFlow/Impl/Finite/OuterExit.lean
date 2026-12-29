import BlockFlow.Impl.Finite.OuterExitWords
import BlockFlow.Impl.Finite.OuterStage

/-! The complete finite-grid exit uses no opaque scalar requests.
The two directed integer quotient vectors feed the existing exact
spanning repair, outward certificate test and integral recovery.
The failed test supplies the mathematical next-stage invariant,
which is then realized by exact doubling of the stored prices. -/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop
open BlockFlow.Gen.Curvature BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings

variable (P : Input)

/-- Exact finite exit on the represented point and retained
integral setup. No direct scalar knowledge beyond the exact
rational objective stage scale is used. -/
def finiteExitPlan (orig : Euler.Input P.n P.m) (data : P.ExactGridData) (ell S : ℕ)
    (p : PointData P.n P.redEdges P.redEdges) (tau : Fraction) : Charged P.GridReply :=
  (exitWordsPlan p data.denom S tau P.s data.upper).thenDo fun w =>
    P.gridDecisionPlan orig (100*ell) data w.blend w.price

/-- The finite exit is correct at every valid completed objective
stage on the exact decoded finite point. -/
-- Sketch: Identify the two directed integer quotient vectors
-- with the existing exact grid input floors, then consume the
-- checked integer repair and outward certificate test.
theorem finiteExitPlan_correct (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (p : PointData P.n P.redEdges P.redEdges) (S : ℕ) (hS : 0 < S) {k : ℕ}
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (.objective k) 0
      (p.model S ((P.thresholdProblem F hF hcap).schedule.stage (.objective k))
        ((P.thresholdProblem F hF hcap).schedule.gamma 0)))
    (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (data : P.ExactGridData) (ell : ℕ) (hell : ell=scaleBits P.decisionScale)
    (hd : ExactGridData.Rep P F (100*ell) data) (tau : Fraction)
    (hτ : tau.model=((P.thresholdProblem F hF hcap).schedule.stage (.objective k)).tau) :
    P.GridReplyOK F hF hcap k
      (p.model S ((P.thresholdProblem F hF hcap).schedule.stage (.objective k))
        ((P.thresholdProblem F hF hcap).schedule.gamma 0))
      (P.finiteExitPlan orig data ell S p tau).value := by
  let d := P.thresholdProblem F hF hcap
  let I := P.reduced F hcap
  let s := p.model (I:=I) S (d.schedule.stage (.objective k)) (d.schedule.gamma 0)
  let w := (exitWordsPlan p data.denom S tau P.s data.upper).value
  let input := P.decisionGridInput F hcap s
  have hμ : input.denom=2^(100*ell) := by rw [hell]; rfl
  have hU (e : Fin P.redEdges) : ((data.upper[e.val]:ℤ):ℝ)=I.cap e := by
    have he := congrFun hd.upper e
    change data.upper[e.val]=P.redHi F e at he
    rw [he]
    change (P.redHi F e:ℝ)=I.upper e-0
    rw [sub_zero,P.reduced_upper_int F hcap]
  have hm : vectorFn w.blend=input.blendNum := by
    funext e
    have he := exitWordsPlan_blend (I:=I) p data.denom S hS tau P.s data.upper hU e
    change w.blend[e.val]=_
    refine he.trans ?_
    change ⌊BlockFlow.Ipm.Exit.blend (I:=I) (p.primal S) e * (data.denom:ℝ)⌋ =
      ⌊BlockFlow.Ipm.Exit.blend (I:=I) (p.primal S) e * 2^exitGridBits P.decisionScale⌋
    rw [hd.denom,hell]
    push_cast
    rfl
  have hq : vectorFn w.price=input.priceNum := by
    funext v
    have he := exitWordsPlan_price (I:=I) p data.denom S hS tau P.s data.upper v
    change w.price[v.val]=_
    refine he.trans ?_
    change ⌊(BlockFlow.Ipm.CenterGap.vertexPrices I (p.prices S) tau.model v-
       BlockFlow.Ipm.CenterGap.vertexPrices I (p.prices S) tau.model P.s)*(data.denom:ℝ)⌋ =
      ⌊(BlockFlow.Ipm.CenterGap.vertexPrices I (p.prices S) s.st.tau v-
       BlockFlow.Ipm.CenterGap.vertexPrices I (p.prices S) s.st.tau P.s)*2^exitGridBits P.decisionScale⌋
    rw [hd.denom,hell,hτ]
    push_cast
    rfl
  exact P.gridDecisionPlan_correct F hF hcap hs orig ho (100*ell) data hd input hμ
    w.blend w.price hm hq

/-- The finite exit charges the two linear quotient passes
plus the existing integer-repair/decision budget. -/
-- Sketch: The finishing decision already includes any integral
-- recovery; the added pass materializes only the two vectors.
theorem finiteExitPlan_cost (orig : Euler.Input P.n P.m) (data : P.ExactGridData)
    (ell S : ℕ) (p : PointData P.n P.redEdges P.redEdges) (tau : Fraction) :
    (P.finiteExitPlan orig data ell S p tau).cost  ≤
      14*P.redEdges+18*P.n+6+P.gridAttemptBudget+P.gridIntegralBudget (100*ell)+3 := by
  let w := (exitWordsPlan p data.denom S tau P.s data.upper).value
  have hd := P.gridDecisionPlan_cost orig (100*ell) data w.blend w.price
  simp only [finiteExitPlan,Charged.thenDo_cost,exitWordsPlan_cost]
  change 14*P.redEdges+18*P.n+6+(P.gridDecisionPlan orig (100*ell) data w.blend w.price).cost ≤ _
  unfold gridDecisionBudget at hd
  omega

end BlockFlow.MaxFlow.Input

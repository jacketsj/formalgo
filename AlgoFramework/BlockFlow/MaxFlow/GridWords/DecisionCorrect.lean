import BlockFlow.MaxFlow.GridWords.Decision
import BlockFlow.MaxFlow.GridWords.AttemptCorrect
import BlockFlow.MaxFlow.GridWords.IntegralCorrect
import BlockFlow.MaxFlow.GridDecisionPlan

/-! Exact physical grid-decision correspondence. The observed
integer flag pair agrees with the source stopping and positivity
tests. On the positive branch the actual binary recovery returns
the same original-edge integral vector. -/

namespace BlockFlow.MaxFlow.GridWords.Decision
open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Ipm.Driver

variable (P : BlockFlow.MaxFlow.Input)

/-- Primitive reply encoding used by the physical stage controller. -/
def replyWords : P.GridReply → Result
  | .retry => (0,[])
  | .no => (1,[])
  | .yes f => (2,List.ofFn (fun e : Fin P.m => f[e.val]))

/-- Canonical physical input packed from the represented
reduced data and the two actual directed quotient vectors. -/
def sourceInput (data : P.ExactGridData) (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n)
    (cap b : ℕ) : Input :=
  (GridWords.source P data M Q cap,(b,P.m))

/-- Exact complete physical integer decision. The source
cap condition is discharged by the actual safe cap scan or
any larger public represented bound. -/
-- Sketch: The source and physical attempts return the same
-- exact certificate flags. Two short branches have the same
-- reply code. The accepted positive branch uses the retained
-- graph/flow/cost representation for exact integral recovery.
theorem source_output (F b : ℕ) (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (data : P.ExactGridData) (hd : BlockFlow.MaxFlow.Input.ExactGridData.Rep P F b data)
    (M : Vector ℤ P.redEdges) (Q : Vector ℤ P.n) (cap : ℕ)
    (hb : 2*absMass (residualPlan data.graph M data.demand).value≤(cap:ℤ)) :
    output (sourceInput P data M Q cap b)=replyWords P (P.gridDecisionPlan orig b data M Q).value := by
  let z := GridWords.output (GridWords.source P data M Q cap)
  let a := (P.gridAttemptPlan data M Q).value
  have ⟨ha,hr⟩ := GridWords.source_output P data M Q cap hb
  have hp := hr.2.2.2.1
  have hpos := hr.2.2.2.2
  change z.2.2.2.2.1=(if a.test.passes then 1 else 0) at hp
  change z.2.2.2.2.2=(if a.test.positive then 1 else 0) at hpos
  change finish (z,(b,P.m))=replyWords P (P.finishGridAttemptPlan orig b a).value
  unfold finish passes positive
  rw [hp,hpos]
  unfold BlockFlow.MaxFlow.Input.finishGridAttemptPlan
  simp only [Charged.thenDo_value,Charged.pay_value]
  cases hpass : a.test.passes with
  | false => simp [hpass,replyWords]
  | true =>
    cases hpositive : a.test.positive with
    | false => simp [hpass,hpositive,replyWords]
    | true =>
      simp only [hpass,hpositive,if_true,if_false,Nat.one_ne_zero,replyWords]
      apply congrArg (fun f => (2,f))
      exact Integral.integral_output P b z.1 a.cert ha orig ho hd.graph hd.cost

end BlockFlow.MaxFlow.GridWords.Decision

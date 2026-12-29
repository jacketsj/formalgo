import Engine.FixedGridDotPlan
import Engine.FixedGridDyadicPlan

/-! Finite scalar rate, predicted price, and block-price correction.
The rate and residual use exact squared-grid accumulators. One quotient
rounds their ratio, and H is evaluated once per selected coordinate.
The inverse power cap is an explicit input with a separate adequacy
premise in the real interpretation. -/

namespace Engine.FixedGrid.Price

/-- Grid denominator, base coordinate, zero-coordinate offset, and µ. -/
abbrev Header := Nat × Parts × Parts × Parts
abbrev LocalInput := List Dot.Row × Header
abbrev Prepared := Header × Dot.Totals × Parts
abbrev PredictInput := Nat × LocalInput
/-- Grid, power cap, current price, matrix coefficient, old primal
coordinate, new primal coordinate, and rate. -/
abbrev CorrectionInput := Nat × Nat × Parts × Parts × Parts × Parts × Parts

def prepare (x : LocalInput) : Prepared :=
  (x.2,Dot.totals x.2.1 x.1,Dyadic.forward x.2.1 x.2.2.1)

/-- Exact unscaled rate numerator on the squared grid. -/
def rateRaw (h : Header) (z : Dot.Totals) : Nat :=
  200 * (h.1 * (h.1 + magnitude (normalize h.2.1) + magnitude (normalize h.2.2.1)) + z.2)

def rate (p : Prepared) : Parts := (rateRaw p.1 p.2.1 / p.1.1,0)

def predictionNumerator (p : Prepared) : Parts :=
  add (add (scale p.1.1 p.1.2.2.1) p.2.1.1) (rawMul p.1.2.2.2 p.2.2)

def rhsNumerator (p : Prepared) : Parts := sub p.2.1.1 (rawMul p.1.2.2.2 p.2.2)

def predictionExponent (p : Prepared) : Parts :=
  sub p.2.2 (div p.1.1 (predictionNumerator p) (rateRaw p.1 p.2.1,0))

def rhsExponent (p : Prepared) : Parts :=
  add p.2.2 (div p.1.1 (rhsNumerator p) (rateRaw p.1 p.2.1,0))

def predict (x : PredictInput) : Parts :=
  Dyadic.inverse x.2.2.1 x.1 (predictionExponent (prepare x.2))

def responseData (x : LocalInput) : Parts × Parts :=
  let p := prepare x
  (rate p,rhsExponent p)

/-- One signed rational correction of the price exponent. -/
def correctionExponent (x : CorrectionInput) : Parts :=
  sub (Dyadic.forward x.1 x.2.2.1)
    (div x.1 (rawMul x.2.2.2.1 (sub x.2.2.2.2.2.1 x.2.2.2.2.1))
      (scale x.1 x.2.2.2.2.2.2))

def correctPrice (x : CorrectionInput) : Parts :=
  Dyadic.inverse x.1 x.2.1 (correctionExponent x)

/-- Uniform upper price for H on a header's represented numerator. -/
def hWork (S : Nat) (v : Parts) : Nat := 4 * (v.1 + v.2 + S).log2 + 9

theorem hWork_bound (S : Nat) (v : Parts) : Dyadic.forwardPlan.cost (S,v) ≤ hWork S v := by
  rw [Dyadic.forwardPlan_cost]
  have h := Library.ratioLength_le (magnitude (normalize v) + S) S
  have hlog : (magnitude (normalize v) + S).log2 ≤ (v.1 + v.2 + S).log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.add_le_add_right (normalize_magnitude v) S)
  have hlevel : Dyadic.level S (magnitude (normalize v)) ≤ (v.1 + v.2 + S).log2 :=
    h.trans ((Nat.sub_le _ _).trans hlog)
  change 4 * Dyadic.level S (magnitude (normalize v)) + 9 ≤ 4 * (v.1 + v.2 + S).log2 + 9
  omega

/-- Save the scalar header while folding the sparse rows, then evaluate
H of its base coordinate. The sparse rows do not need to be copied into
the output of the fold. -/
def preparedPlan : Algorithm prepare :=
  let init := (Dot.plan.first Header).prepare (fun x : LocalInput => ((x.2.1,x.1),x.2))
  let h := (Dyadic.forwardPlan.first (Dot.Totals × Header)).prepare
    (fun z : Dot.Totals × Header => ((z.2.1,z.2.2.1),z))
  let plan : Algorithm prepare := (init.thenDo h).map (fun z => (z.2.2,z.2.1,z.1))
  plan.bound (fun x => x.1.length + hWork x.2.1 x.2.2.1 + 7) (by
    intro x
    change 1 + Dot.plan.cost (x.2.1,x.1) + (1 + Dyadic.forwardPlan.cost (x.2.1,x.2.2.1)) + 1 ≤ _
    rw [Dot.plan_cost]
    have h := hWork_bound x.2.1 x.2.2.1
    change 1 + (x.1.length + 4) + (1 + Dyadic.forwardPlan.cost (x.2.1,x.2.2.1)) + 1 ≤
      x.1.length + hWork x.2.1 x.2.2.1 + 7
    omega)

@[simp] theorem preparedPlan_cost (x : LocalInput) :
    preparedPlan.cost x = x.1.length + hWork x.2.1 x.2.2.1 + 7 := rfl

/-- Compute the finite predictor, using the capped inverse on its
computed exponent. -/
def predictPlan : Algorithm predict :=
  let prep := (preparedPlan.first Nat).prepare (fun x : PredictInput => (x.2,x.1))
  (prep.map (fun z => (z.1.1.1,z.2,predictionExponent z.1))).thenDo Dyadic.inversePlan

def predictWork (x : PredictInput) : Nat :=
  x.2.1.length + hWork x.2.2.1 x.2.2.2.1 + 2 * (x.1.log2 + 1) + 15

theorem predictPlan_cost (x : PredictInput) : predictPlan.cost x = predictWork x := by
  change 1 + preparedPlan.cost x.2 + 1 +
    Dyadic.inversePlan.cost (x.2.2.1,x.1,predictionExponent (prepare x.2)) = _
  rw [preparedPlan_cost,Dyadic.inversePlan_cost]
  change 1 + (x.2.1.length + hWork x.2.2.1 x.2.2.2.1 + 7) + 1 +
    (2 * (x.1.log2 + 1) + 6) = x.2.1.length + hWork x.2.2.1 x.2.2.2.1 +
      2 * (x.1.log2 + 1) + 15
  omega

/-- The right side and rate for the scalar block equation, where the
observed values in the sparse rows are the predicted prices and the
current values are those used in the block rate. -/
def responsePlan : Algorithm responseData := preparedPlan.map (fun p => (rate p,rhsExponent p))

theorem responsePlan_cost (x : LocalInput) :
    responsePlan.cost x = x.1.length + hWork x.2.1 x.2.2.1 + 8 := by
  change preparedPlan.cost x + 1 = _
  rw [preparedPlan_cost]

def correctionPlan : Algorithm correctPrice :=
  let init := (Dyadic.forwardPlan.first CorrectionInput).prepare
    (fun x : CorrectionInput => ((x.1,x.2.2.1),x))
  let tail := init.map (fun z =>
    (z.2.1,z.2.2.1,sub z.1 (div z.2.1 (rawMul z.2.2.2.2.1
      (sub z.2.2.2.2.2.2.1 z.2.2.2.2.2.1)) (scale z.2.1 z.2.2.2.2.2.2.2))))
  tail.thenDo Dyadic.inversePlan

def correctionWork (x : CorrectionInput) : Nat :=
  hWork x.1 x.2.2.1 + 2 * (x.2.1.log2 + 1) + 8

theorem correctionPlan_cost_le (x : CorrectionInput) :
    correctionPlan.cost x ≤ correctionWork x := by
  change 1 + Dyadic.forwardPlan.cost (x.1,x.2.2.1) + 1 +
    Dyadic.inversePlan.cost (x.1,x.2.1,correctionExponent x) ≤ _
  rw [Dyadic.inversePlan_cost]
  have h := hWork_bound x.1 x.2.2.1
  change 1 + Dyadic.forwardPlan.cost (x.1,x.2.2.1) + 1 +
    (2 * (x.2.1.log2+1) + 6) ≤ hWork x.1 x.2.2.1 + 2*(x.2.1.log2+1) + 8
  omega

theorem predictSolves : predictPlan.kernel.Solves (fun x y => y = predict x) predictWork := by
  exact predictPlan.correct.bound (fun x => (predictPlan_cost x).le)

theorem responseSolves : responsePlan.kernel.Solves (fun x y => y = responseData x)
    (fun x => x.1.length + hWork x.2.1 x.2.2.1 + 8) := by
  simpa only [← responsePlan_cost] using responsePlan.correct

theorem correctionSolves : correctionPlan.kernel.Solves (fun x y => y = correctPrice x)
    correctionWork :=
  correctionPlan.correct.bound correctionPlan_cost_le

set_option maxHeartbeats 3000000 in
-- Expand the captured sparse reduction and the two dyadic scalar calls.
build_word predictCompiled from predictSolves
set_option maxHeartbeats 3000000 in
-- Expand the signed weighted reduction and forward dyadic evaluator.
build_word responseCompiled from responseSolves
set_option maxHeartbeats 3000000 in
-- Expand the signed correction and both dyadic calls.
build_word correctionCompiled from correctionSolves

end Engine.FixedGrid.Price

import BlockFlow.Impl.GridExit.Gather

/-!
# D12: blend and anchored-price grid numerators

Use the opaque scalar operations for the blended flow
u f/(f+s), and for the anchored balance price
(y_v-y_root)/τ. The exact common-grid floor is then
computed by the fixed integer-bracket search. The input
flow, slack and balance-row scalar tables are indexed vectors;
capacity values are the integral upper data of the reduction.
Both output vectors have explicitly metered allocations
and writes.
-/

namespace BlockFlow.Impl.GridExit

open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- A common integer grid and symmetric floor-search bracket. -/
structure RoundSettings where
  denom : ℕ
  radius : ℕ
  steps : ℕ

/-- The positive denominator and initial integer bracket have
the exact width required by the fixed binary search. -/
structure RoundSettings.Valid (r : RoundSettings) : Prop where
  denom_pos : 0 < r.denom
  width : (r.radius : ℤ) - (-(r.radius : ℤ)) = (2 : ℤ) ^ r.steps

/-- Run the charged floor search on the common symmetric bracket. -/
def roundScalarM {V : Type} (r : RoundSettings) (x : V) :
    Method (OpRet V) (Charged ℤ) :=
  floorPlanM r.denom x r.steps (-(r.radius : ℤ)) (r.radius : ℤ)

/-- A common-grid floor has two opaque requests per search bit. -/
-- Sketch: Instantiate the bracket method's request bound.
theorem roundScalarM_within {V : Type} (r : RoundSettings) (x : V) (hCost : ℕ) :
    (roundScalarM r x).Within (opFee hCost) (2 * r.steps) :=
  floorPlanM_within _ _ _ _ _ _

/-- Every common-grid floor path records its fixed local work. -/
-- Sketch: Instantiate the metered bracket work theorem.
theorem roundScalarM_work {V : Type} (r : RoundSettings) (x : V) :
    (roundScalarM r x).Ensures (fun z => z.cost = 8 * r.steps + 1) :=
  floorPlanM_work _ _ _ _ _

/-- On exact replies and within the bracket, the scalar
rounding returns the mathematical common-grid floor. -/
-- Sketch: Use the absolute range to establish the initial
-- lower and strict upper endpoint facts.
theorem roundScalarM_eval (r : RoundSettings) (hr : r.Valid) (x : ℝ)
    (hx : |(r.denom : ℝ) * x| < (r.radius : ℝ)) :
    (evalExact (roundScalarM r x)).value = ⌊(r.denom : ℝ) * x⌋ := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
  apply floorPlanM_eval _ _ _ _ _ hr.denom_pos _ _ hr.width
  · push_cast
    exact hlo.le
  · exact_mod_cast hhi

/-- Compute the blended flow on an integral-capacity edge using
four opaque operations, including the exact capacity constant. -/
def blendScalarM {V : Type} (cap : ℤ) (f s : V) : Method (OpRet V) V := do
  let c ← Method.ask (R := OpRet V) (.const cap)
  let den ← Method.ask (R := OpRet V) (.add f s)
  let num ← Method.ask (R := OpRet V) (.mul c f)
  Method.ask (R := OpRet V) (.div num den)

/-- The opaque blend evaluation uses four scalar operations. -/
-- Sketch: Charge the constant, addition, multiplication and division.
theorem blendScalarM_within {V : Type} (cap : ℤ) (f s : V) (hCost : ℕ) :
    (blendScalarM cap f s).Within (opFee hCost) 4 := by
  unfold blendScalarM
  refine (Method.within_ask _ _).bind (m := 3) ?_
  intro c
  refine (Method.within_ask _ _).bind (m := 2) ?_
  intro den
  refine (Method.within_ask _ _).bind (m := 1) ?_
  intro num
  exact Method.within_ask _ _

/-- The exact blend is the mathematical capacity-weighted ratio. -/
-- Sketch: Evaluate the four exact service replies.
@[simp] theorem blendScalarM_eval (cap : ℤ) (f s : ℝ) :
    evalExact (blendScalarM cap f s) = (cap : ℝ) * f / (f + s) := by
  simp only [blendScalarM, evalExact_bind, evalExact_ask, evalOp]
  change ((cap : ℚ) : ℝ) * f / (f + s) = _
  rw [Rat.cast_intCast]

/-- Compute an anchored price by subtracting the root's balance
row value before dividing by the common barrier scale. -/
def anchoredPriceM {V : Type} (y root τ : V) : Method (OpRet V) V := do
  let diff ← Method.ask (R := OpRet V) (.sub y root)
  Method.ask (R := OpRet V) (.div diff τ)

/-- The anchored price uses one subtraction and one division. -/
-- Sketch: Charge both opaque requests.
theorem anchoredPriceM_within {V : Type} (y root τ : V) (hCost : ℕ) :
    (anchoredPriceM y root τ).Within (opFee hCost) 2 := by
  unfold anchoredPriceM
  exact (Method.within_ask _ _).bind (m := 1) (fun _ => Method.within_ask _ _)

/-- The exact anchored price equals the difference of the two
unanchored prices. -/
-- Sketch: Divide the balance-row difference by τ and use sub_div.
@[simp] theorem anchoredPriceM_eval (y root τ : ℝ) :
    evalExact (anchoredPriceM y root τ) = y / τ - root / τ := by
  simp only [anchoredPriceM, evalExact_bind, evalExact_ask, evalOp]
  change (y - root) / τ = _
  exact sub_div _ _ _

/-- Represented scalar input from the active point and balance
row of the current dual vector. -/
structure Scalars (V : Type) (n m : ℕ) where
  flow : Vector V m
  slack : Vector V m
  balance : Vector V n
  tau : V
  anchor : Fin n

/-- Compute and round one represented blend entry. -/
def blendAtM {V : Type} (r : RoundSettings) (U : Vector ℤ m) (s : Scalars V n m)
    (e : Fin m) : Method (OpRet V) (Charged ℤ) := do
  let entries := Charged.pay 3 (vectorFn U e, vectorFn s.flow e, vectorFn s.slack e)
  let x ← blendScalarM entries.value.1 entries.value.2.1 entries.value.2.2
  let z ← roundScalarM r x
  pure (entries.thenDo fun _ => z)

/-- Compute and round one represented anchor-relative price entry. -/
def priceAtM {V : Type} (r : RoundSettings) (s : Scalars V n m)
    (v : Fin n) : Method (OpRet V) (Charged ℤ) := do
  let entries := Charged.pay 3 (vectorFn s.balance v, vectorFn s.balance s.anchor, s.tau)
  let x ← anchoredPriceM entries.value.1 entries.value.2.1 entries.value.2.2
  let z ← roundScalarM r x
  pure (entries.thenDo fun _ => z)

/-- One blend floor costs four ratio requests and its search requests. -/
-- Sketch: Compose the two allowance bounds.
theorem blendAtM_within {V : Type} (r : RoundSettings) (U : Vector ℤ m) (s : Scalars V n m)
    (e : Fin m) (hCost : ℕ) :
    (blendAtM r U s e).Within (opFee hCost) (4 + 2 * r.steps) := by
  unfold blendAtM
  exact (blendScalarM_within _ _ _ _).bind (m := 2 * r.steps) fun x =>
    (roundScalarM_within r x hCost).bind (m := 0) (fun _ => Method.within_pure _ _)

/-- One anchored-price floor costs two price requests and its search requests. -/
-- Sketch: Compose the two allowance bounds.
theorem priceAtM_within {V : Type} (r : RoundSettings) (s : Scalars V n m)
    (v : Fin n) (hCost : ℕ) :
    (priceAtM r s v).Within (opFee hCost) (2 + 2 * r.steps) := by
  unfold priceAtM
  exact (anchoredPriceM_within _ _ _ _).bind (m := 2 * r.steps) fun x =>
    (roundScalarM_within r x hCost).bind (m := 0) (fun _ => Method.within_pure _ _)

/-- Blend-entry work counts the three indexed reads and the
metered integer floor on every reply path. -/
-- Sketch: The scalar ratio has no pure scalar arithmetic;
-- the subsequent floor's recorded cost is fixed.
theorem blendAtM_work {V : Type} (r : RoundSettings) (U : Vector ℤ m) (s : Scalars V n m)
    (e : Fin m) : (blendAtM r U s e).Ensures (fun z => z.cost ≤ 8 * r.steps + 4) := by
  simp only [blendAtM, Method.ensures_bind, Method.ensures_pure]
  refine Method.any_reply _ _ ?_
  intro x
  exact (roundScalarM_work r x).weaken (fun z hz => by
    simp only [Charged.thenDo_cost, Charged.pay_cost, hz]
    omega)

/-- Price-entry work counts the direct data reads and integer floor
on every reply path, independently of scalar answers. -/
-- Sketch: Compose the charged reads and the floor's recorded work.
theorem priceAtM_work {V : Type} (r : RoundSettings) (s : Scalars V n m) (v : Fin n) :
    (priceAtM r s v).Ensures (fun z => z.cost ≤ 8 * r.steps + 4) := by
  simp only [priceAtM, Method.ensures_bind, Method.ensures_pure]
  refine Method.any_reply _ _ ?_
  intro x
  exact (roundScalarM_work r x).weaken (fun z hz => by
    simp only [Charged.thenDo_cost, Charged.pay_cost, hz]
    omega)

/-- The exact evaluated rounded blend entry. -/
-- Sketch: Evaluate the opaque blend operations and use the
-- common-grid floor theorem under its certified range.
theorem blendAtM_eval (r : RoundSettings) (hr : r.Valid) (U : Vector ℤ m)
    (s : Scalars ℝ n m) (e : Fin m)
    (hbound : |(r.denom : ℝ) * (((vectorFn U e : ℤ) : ℝ) * vectorFn s.flow e /
      (vectorFn s.flow e + vectorFn s.slack e))| < (r.radius : ℝ)) :
    (evalExact (blendAtM r U s e)).value =
      ⌊(r.denom : ℝ) * (((vectorFn U e : ℤ) : ℝ) * vectorFn s.flow e /
        (vectorFn s.flow e + vectorFn s.slack e))⌋ := by
  simp only [blendAtM, evalExact_bind, evalExact_pure, Charged.pay_value, Charged.thenDo_value,
    blendScalarM_eval]
  exact roundScalarM_eval r hr _ hbound

/-- The exact evaluated rounded anchored price entry. -/
-- Sketch: Evaluate the anchored price then apply the exact floor.
theorem priceAtM_eval (r : RoundSettings) (hr : r.Valid)
    (s : Scalars ℝ n m) (v : Fin n)
    (hbound : |(r.denom : ℝ) * (vectorFn s.balance v / s.tau -
      vectorFn s.balance s.anchor / s.tau)| < (r.radius : ℝ)) :
    (evalExact (priceAtM r s v)).value =
      ⌊(r.denom : ℝ) * (vectorFn s.balance v / s.tau -
        vectorFn s.balance s.anchor / s.tau)⌋ := by
  simp only [priceAtM, evalExact_bind, evalExact_pure, Charged.pay_value, Charged.thenDo_value,
    anchoredPriceM_eval]
  exact roundScalarM_eval r hr _ hbound

/-- The two grid numerator vectors produced by the D12 rounding service. -/
structure RoundWords (n m : ℕ) where
  blend : Vector ℤ m
  price : Vector ℤ n

/-- The complete represented blend and anchored-price rounding method. -/
def roundVectorsM {V : Type} (r : RoundSettings) (U : Vector ℤ m)
    (s : Scalars V n m) : Method (OpRet V) (Charged (RoundWords n m)) := do
  let M ← gatherPlanM (blendAtM r U s)
  let Q ← gatherPlanM (priceAtM r s)
  pure (M.thenDo fun a => Q.thenDo fun b => Charged.pay 1 ⟨a, b⟩)

/-- Every path uses logarithmic-in-the-bracket scalar work per
represented edge and vertex. -/
-- Sketch: Charge the two indexed gather schedules with the
-- uniform per-entry allowance.
theorem roundVectorsM_within {V : Type} (r : RoundSettings) (U : Vector ℤ m)
    (s : Scalars V n m) (hCost : ℕ) :
    (roundVectorsM r U s).Within (opFee hCost)
      (m * (4 + 2 * r.steps) + n * (2 + 2 * r.steps)) := by
  rw [Nat.mul_comm m (4 + 2 * r.steps)]
  unfold roundVectorsM
  refine (gatherPlanM_within _ hCost (4 + 2 * r.steps)
    (fun e => blendAtM_within r U s e hCost)).bind (m := n * (2 + 2 * r.steps)) ?_
  intro a
  have hh := (gatherPlanM_within _ hCost (2 + 2 * r.steps)
    (fun v => priceAtM_within r s v hCost)).bind (m := 0) (fun b =>
      Method.within_pure (a.thenDo fun x => b.thenDo fun y => Charged.pay 1 (RoundWords.mk x y)) _)
  simpa only [Nat.add_zero, Nat.mul_comm (2 + 2 * r.steps) n] using hh

/-- Every reply path records the exact integer/storage work
under the advertised per-entry budget. -/
-- Sketch: Include both vector allocations, all indexed writes,
-- recorded per-entry integer work and the result record.
theorem roundVectorsM_work {V : Type} (r : RoundSettings) (U : Vector ℤ m)
    (s : Scalars V n m) :
    (roundVectorsM r U s).Ensures (fun z =>
      z.cost ≤ (8 * r.steps + 7) * (m + n) + 1) := by
  simp only [roundVectorsM, Method.ensures_bind, Method.ensures_pure]
  refine (gatherPlanM_work _ _ (fun e => blendAtM_work r U s e)).weaken ?_
  intro a ha
  refine (gatherPlanM_work _ _ (fun v => priceAtM_work r s v)).weaken ?_
  intro b hb
  simp only [Charged.thenDo_cost, Charged.pay_cost]
  have ha' : a.cost ≤ (8 * r.steps + 7) * m := ha.trans_eq (by ring)
  have hb' : b.cost ≤ (8 * r.steps + 7) * n := hb.trans_eq (by ring)
  rw [Nat.mul_add]
  omega

/-- On exact replies, the two actual stored vectors contain
exactly the common-grid floors of all blend and anchored-price values. -/
-- Sketch: Apply the charged gather evaluation and the two
-- per-entry floor theorems.
theorem roundVectorsM_eval (r : RoundSettings) (hr : r.Valid) (U : Vector ℤ m)
    (s : Scalars ℝ n m)
    (hblend : ∀ e, |(r.denom : ℝ) * (((vectorFn U e : ℤ) : ℝ) * vectorFn s.flow e /
      (vectorFn s.flow e + vectorFn s.slack e))| < (r.radius : ℝ))
    (hprice : ∀ v, |(r.denom : ℝ) * (vectorFn s.balance v / s.tau -
      vectorFn s.balance s.anchor / s.tau)| < (r.radius : ℝ)) :
    let a := (evalExact (roundVectorsM r U s)).value
    (∀ e, vectorFn a.blend e =
      ⌊(r.denom : ℝ) * (((vectorFn U e : ℤ) : ℝ) * vectorFn s.flow e /
        (vectorFn s.flow e + vectorFn s.slack e))⌋) ∧
      (∀ v, vectorFn a.price v =
        ⌊(r.denom : ℝ) * (vectorFn s.balance v / s.tau -
          vectorFn s.balance s.anchor / s.tau)⌋) := by
  simp only [roundVectorsM, evalExact_bind, evalExact_pure, Charged.thenDo_value,
    Charged.pay_value, gatherPlanM_eval]
  exact ⟨fun e => by
      simp only [vectorFn, Vector.getElem_ofFn]
      exact blendAtM_eval r hr U s e (hblend e),
    fun v => by
      simp only [vectorFn, Vector.getElem_ofFn]
      exact priceAtM_eval r hr s v (hprice v)⟩

end BlockFlow.Impl.GridExit

import BlockFlow.Gen.BinaryRounding.IntegerPlan

/-!
# G6b: executable binary rounding pass

Orient all odd edges of an even-inflow numerator. Its signed
net is zero. A single signed cost scan selects the orientation
or its global reversal with nonpositive cost change. Each odd
entry changes by one in the selected direction and becomes
even. It remains within its original even bounds. Divide
all entries by two to complete one binary pass. Every actual
scan is a charged exact-integer vector plan.
-/

namespace BlockFlow.Gen.BinaryRounding

open Engine Engine.Library Finset

variable {n m : ℕ}

/-- Signed adjustment chosen by the global reversal flag. -/
def adjustedEntry (N : Vector ℤ m) (marks : Euler.Marks m) (flip : Bool) (e : Fin m) : ℤ :=
  match marks[e.val] with
  | none => vectorFn N e
  | some b => if xor b flip then vectorFn N e + 1 else vectorFn N e - 1

/-- The executable entry adjustment agrees with the signed formula. -/
-- Sketch: Split the mark and reversal cases.
theorem adjustedEntry_eq (N : Vector ℤ m) (marks : Euler.Marks m) (flip : Bool) (e : Fin m) :
    adjustedEntry N marks flip e =
      vectorFn N e + (if flip then -1 else 1) * Euler.signed marks e := by
  unfold adjustedEntry Euler.signed
  cases h : marks[e.val] with
  | none => simp [Euler.markSign]
  | some dir => cases dir <;> cases flip <;> simp [Euler.markSign, sub_eq_add_neg]

/-- Apply the selected adjustment by one indexed integer pass. -/
def adjustmentPlan (N : Vector ℤ m) (marks : Euler.Marks m) (flip : Bool) :
    Charged (Vector ℤ m) :=
  vectorPlan (fun e => Charged.pay 6 (adjustedEntry N marks flip e)) 0

/-- The executable even-numerator adjustment after the odd-mask
orientation and its exact signed-cost scan. -/
def roundEvenPlan (x : Euler.Input n m) (cost : Vector ℤ m) (N : Vector ℤ m) :
    Charged (Vector ℤ m) :=
  (oddInputPlan x N).thenDo fun odd =>
    (orientationPlan odd).thenDo fun marks =>
      (signedCostPlan cost marks).thenDo fun delta =>
        (Charged.pay 1 (decide (0 < delta))).thenDo (adjustmentPlan N marks)

/-- The plan's value has exactly the selected signed adjustments. -/
-- Sketch: Substitute the charged mask, orientation and signed-cost scan equalities.
theorem roundEvenPlan_entry (x : Euler.Input n m) (cost : Vector ℤ m) (N : Vector ℤ m)
    (e : Fin m) :
    let marks := Euler.orient (oddInput x N)
    let flip := decide (0 < ∑ i, vectorFn cost i * Euler.signed marks i)
    vectorFn (roundEvenPlan x cost N).value e =
      vectorFn N e + (if flip then -1 else 1) * Euler.signed marks e := by
  simp [roundEvenPlan, adjustmentPlan, vectorPlan_value, vectorFn, adjustedEntry_eq]

/-- Work bound for orientation, signed-cost selection and applying the
even adjustment. -/
def roundEvenBudget (n m : ℕ) : ℕ := Euler.workBudget n m + 21 * m + 2

/-- The actual charged even-adjustment plan fits its linear budget. -/
-- Sketch: Add the mask, orientation, signed sum, one comparison,
-- and the charged adjustment scan.
theorem roundEvenPlan_cost (x : Euler.Input n m) (cost : Vector ℤ m) (N : Vector ℤ m) :
    (roundEvenPlan x cost N).cost ≤ roundEvenBudget n m := by
  let marks := Euler.orient (oddInput x N)
  let flip := decide (0 < ∑ i, vectorFn cost i * Euler.signed marks i)
  have hmask := oddInputPlan_cost x N
  have hsum := signedCostPlan_cost cost marks
  have happ := vectorPlan_cost_le (fun e => Charged.pay 6 (adjustedEntry N marks flip e))
    0 (fee := 6) (fun _ => le_rfl)
  simp only [roundEvenPlan, Charged.thenDo_cost, oddInputPlan_value, orientationPlan_value,
    orientationPlan_cost, signedCostPlan_value, Charged.pay_cost, Charged.pay_value]
  change (oddInputPlan x N).cost + (Euler.workBudget n m +
    ((signedCostPlan cost marks).cost + (1 + (adjustmentPlan N marks flip).cost))) ≤ _
  unfold adjustmentPlan roundEvenBudget
  omega

/-- The actual plan makes every numerator even while preserving
the input's even box bounds, net inflow and linear cost bound. -/
-- Sketch: The orientation marks exactly the odd entries and has
-- zero signed net. Reversal preserves that net and is chosen by
-- the signed sum to avoid increasing the cost. Odd entries are
-- strictly inside the even bounds, so either sign is feasible.
theorem roundEvenPlan_correct (x : Euler.Input n m) (cost : Vector ℤ m) (N : Vector ℤ m)
    (L H : Fin m → ℤ) (hlo : ∀ e, 2 * L e ≤ vectorFn N e)
    (hhi : ∀ e, vectorFn N e ≤ 2 * H e)
    (hin : ∀ v, Even ((storedGraph x).inflow (vectorFn N) v)) :
    let Y := vectorFn (roundEvenPlan x cost N).value
    (∀ e, Even (Y e)) ∧
      (∀ e, 2 * L e ≤ Y e ∧ Y e ≤ 2 * H e) ∧
      (storedGraph x).inflow Y = (storedGraph x).inflow (vectorFn N) ∧
      (∑ e, vectorFn cost e * Y e) ≤ ∑ e, vectorFn cost e * vectorFn N e := by
  let Y := vectorFn (roundEvenPlan x cost N).value
  let marks := Euler.orient (oddInput x N)
  let flip := decide (0 < ∑ i, vectorFn cost i * Euler.signed marks i)
  have horient := odd_orientation x N hin
  have hmark (e : Fin m) : marks[e.val] ≠ none ↔ Odd (vectorFn N e) :=
    (horient.1 e).trans (oddInput_use x N e)
  have hY (e : Fin m) :
      Y e = vectorFn N e + (if flip then -1 else 1) * Euler.signed marks e :=
    roundEvenPlan_entry x cost N e
  have hlocal : ∀ e, Even (Y e) ∧ 2 * L e ≤ Y e ∧ Y e ≤ 2 * H e := by
    intro e
    have hle := hlo e
    have hge := hhi e
    by_cases ho : Odd (vectorFn N e)
    · have hp := (hmark e).mpr ho
      obtain ⟨k, hk⟩ := ho
      have hchange : Y e = vectorFn N e + 1 ∨ Y e = vectorFn N e - 1 := by
        cases h : marks[e.val] with
        | none => exact False.elim (hp h)
        | some b =>
          cases b <;> cases hf : flip <;>
            simp [hY, Euler.signed, h, Euler.markSign, hf, sub_eq_add_neg]
      rcases hchange with hc | hc
      · exact ⟨⟨k + 1, by omega⟩, by omega, by omega⟩
      · exact ⟨⟨k, by omega⟩, by omega, by omega⟩
    · have hm : marks[e.val] = none := by
        by_contra h
        exact ho ((hmark e).mp h)
      have he : Y e = vectorFn N e := by simp [hY, Euler.signed, hm, Euler.markSign]
      rw [he]
      exact ⟨Int.not_odd_iff_even.mp ho, hle, hge⟩
  have hnet : (storedGraph x).inflow (Euler.signed marks) = fun _ => 0 := by
    funext v
    have hh := horient.2 v
    rw [oddInput_graph, stored_net_eq] at hh
    change -(storedGraph x).inflow (Euler.signed marks) v = 0 at hh
    omega
  have hfun : Y = vectorFn N + (if flip then -1 else 1 : ℤ) • Euler.signed marks := by
    funext e
    exact hY e
  have hbal : (storedGraph x).inflow Y = (storedGraph x).inflow (vectorFn N) := by
    funext v
    rw [hfun, (storedGraph x).inflow_add, (storedGraph x).inflow_smul, hnet]
    simp
  have hcost : (∑ e, vectorFn cost e * Y e) ≤ ∑ e, vectorFn cost e * vectorFn N e := by
    have heq : (∑ e, vectorFn cost e * Y e) =
        (∑ e, vectorFn cost e * vectorFn N e) +
          (if flip then -1 else 1) * ∑ e, vectorFn cost e * Euler.signed marks e := by
      calc
        _ = ∑ e, (vectorFn cost e * vectorFn N e +
            (if flip then -1 else 1) * (vectorFn cost e * Euler.signed marks e)) := by
          apply sum_congr rfl
          intro e _
          rw [hY]
          ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum]
    rw [heq]
    by_cases hd : 0 < ∑ e, vectorFn cost e * Euler.signed marks e
    · simp only [flip, hd, decide_true, if_true, neg_mul, one_mul]
      omega
    · simp only [flip, hd, decide_false, Bool.false_eq_true, if_false, one_mul]
      omega
  exact ⟨fun e => (hlocal e).1, fun e => (hlocal e).2, hbal, hcost⟩

/-- Divide each even integer numerator by two, in one charged scan. -/
def halvePlan (N : Vector ℤ m) : Charged (Vector ℤ m) :=
  vectorPlan (fun e => Charged.pay 2 (vectorFn N e / 2)) 0

/-- The division pass fits a linear integer-operation budget. -/
-- Sketch: Read and divide each entry once with vector traversal overhead.
theorem halvePlan_cost (N : Vector ℤ m) : (halvePlan N).cost ≤ 5 * m := by
  have h := vectorPlan_cost_le (fun e => Charged.pay 2 (vectorFn N e / 2))
    0 (fee := 2) (fun _ => le_rfl)
  unfold halvePlan
  omega

/-- One complete charged binary rounding pass. -/
def roundPassPlan (x : Euler.Input n m) (cost : Vector ℤ m)
    (N : Vector ℤ m) : Charged (Vector ℤ m) :=
  (roundEvenPlan x cost N).thenDo halvePlan

/-- Work allowance of one complete pass. -/
def roundPassBudget (n m : ℕ) : ℕ := roundEvenBudget n m + 5 * m

/-- The actual complete pass has linear work. -/
-- Sketch: Compose the two certified scan allowances.
theorem roundPassPlan_cost (x : Euler.Input n m) (cost : Vector ℤ m) (N : Vector ℤ m) :
    (roundPassPlan x cost N).cost ≤ roundPassBudget n m := by
  exact Nat.add_le_add (roundEvenPlan_cost x cost N) (halvePlan_cost _)

/-- After one pass the numerator has halved bounds and net inflow,
and at most half the original integer linear cost. -/
-- Sketch: The even adjustment preserves all bounds and inflow.
-- Its entries are even, so exact integer division by two gives
-- the scaled bounds, inflow and cost.
theorem roundPassPlan_correct (x : Euler.Input n m) (cost : Vector ℤ m) (N : Vector ℤ m)
    (L H : Fin m → ℤ) (hlo : ∀ e, 2 * L e ≤ vectorFn N e)
    (hhi : ∀ e, vectorFn N e ≤ 2 * H e)
    (hin : ∀ v, Even ((storedGraph x).inflow (vectorFn N) v)) :
    let Y := vectorFn (roundPassPlan x cost N).value
    (∀ e, L e ≤ Y e ∧ Y e ≤ H e) ∧
      (∀ v, 2 * (storedGraph x).inflow Y v = (storedGraph x).inflow (vectorFn N) v) ∧
      2 * (∑ e, vectorFn cost e * Y e) ≤ ∑ e, vectorFn cost e * vectorFn N e := by
  let Y := vectorFn (roundPassPlan x cost N).value
  let Z := vectorFn (roundEvenPlan x cost N).value
  obtain ⟨hEven, hbounds, hbal, hcost⟩ := roundEvenPlan_correct x cost N L H hlo hhi hin
  have hY (e : Fin m) : Y e = Z e / 2 := by
    simp [Y, Z, roundPassPlan, halvePlan, vectorPlan_value, vectorFn]
  have heq (e : Fin m) : 2 * Y e = Z e := by
    rw [hY e]
    obtain ⟨k, hk⟩ := hEven e
    change Z e = k + k at hk
    omega
  refine ⟨fun e => ?_, fun v => ?_, ?_⟩
  · have hb := hbounds e
    have hh := heq e
    change 2 * L e ≤ Z e ∧ Z e ≤ 2 * H e at hb
    change L e ≤ Y e ∧ Y e ≤ H e
    omega
  · have hfun : Z = (2 : ℤ) • Y := funext fun e => (heq e).symm
    change (storedGraph x).inflow Z = _ at hbal
    have hh := congr_fun hbal v
    rw [hfun, (storedGraph x).inflow_smul] at hh
    exact hh
  · have he : 2 * (∑ e, vectorFn cost e * Y e) = ∑ e, vectorFn cost e * Z e := by
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      rw [← heq e]
      ring
    rw [he]
    exact hcost

end BlockFlow.Gen.BinaryRounding

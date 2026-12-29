import BlockFlow.Gen.BinaryRounding.EulerMask
import Engine.Charged

/-!
# G6b: charged indexed and exact integer passes

The binary rounding client uses stored integer numerator and
cost vectors. Every new vector is initialized and then filled
by one charged indexed pass. Cost selection uses a single
signed sum: for a marked edge add or subtract one integer
cost, according to its direction. No opaque-scalar arithmetic
occurs in this exact-integer plan. The Euler orientation call
uses the actual charged preparation and traversal ticks.
-/

namespace BlockFlow.Gen.BinaryRounding

open Engine Engine.Library Finset

variable {n m : ℕ}

/-- Fill a fixed-size vector by indexed replacement, computing each
entry once per supplied index and charging the visit/write pair. -/
def vectorFill {A : Type} (f : Fin m → Charged A) :
    List (Fin m) → Vector A m → Charged (Vector A m)
  | [], v => Charged.free v
  | e :: es, v => (f e).thenDo fun a =>
      (Charged.pay 2 (v.set e.val a)).thenDo (vectorFill f es)

/-- Materialize a vector with explicit allocation and indexed
traversal charges. -/
def vectorPlan {A : Type} (f : Fin m → Charged A) (seed : A) : Charged (Vector A m) :=
  (Charged.pay m (Vector.replicate m seed)).thenDo (vectorFill f (List.finRange m))

/-- A filled index has its requested value; untouched indices retain
the input's entry. -/
-- Sketch: Induct on the index list, using Vector.getElem_set for
-- the selected entry.
theorem vectorFill_get {A : Type} (f : Fin m → Charged A)
    (es : List (Fin m)) (v : Vector A m) (e : Fin m) :
    (vectorFill f es v).value[e.val] =
      if e ∈ es then (f e).value else v[e.val] := by
  induction es generalizing v with
  | nil => simp [vectorFill]
  | cons j es ih =>
    simp only [vectorFill, Charged.thenDo_value, Charged.pay_value, ih]
    by_cases he : e ∈ es
    · simp [he]
    · by_cases hj : j = e
      · subst j
        simp [he]
      · simp [he, hj, Ne.symm hj, Fin.val_inj]

/-- The vector plan materializes exactly its per-index results. -/
-- Sketch: The finite enumeration covers every index.
theorem vectorPlan_value {A : Type} (f : Fin m → Charged A) (seed : A) :
    (vectorPlan f seed).value = Vector.ofFn (fun e => (f e).value) := by
  apply Vector.ext
  intro i hi
  change (vectorFill f (List.finRange m) (Vector.replicate m seed)).value[i] = _
  rw [vectorFill_get f _ _ ⟨i, hi⟩, Vector.getElem_ofFn]
  simp

/-- The fill charge sums the computation and structural write fee
over every visited index. -/
-- Sketch: Unfold the recursive charged composition.
theorem vectorFill_cost_le {A : Type} (f : Fin m → Charged A) (es : List (Fin m))
    (v : Vector A m) {fee : ℕ} (hf : ∀ e, (f e).cost ≤ fee) :
    (vectorFill f es v).cost ≤ (fee + 2) * es.length := by
  induction es generalizing v with
  | nil => simp [vectorFill]
  | cons e es ih =>
    simp only [vectorFill, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value,
      List.length_cons, Nat.mul_succ]
    have he := hf e
    have ht := ih (v.set e.val (f e).value)
    omega

/-- Allocation and one charged visit per finite index. -/
-- Sketch: Apply the fill charge with the edge enumeration length.
theorem vectorPlan_cost_le {A : Type} (f : Fin m → Charged A) (seed : A)
    {fee : ℕ} (hf : ∀ e, (f e).cost ≤ fee) :
    (vectorPlan f seed).cost ≤ m + (fee + 2) * m := by
  unfold vectorPlan
  simp only [Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value]
  have hh := vectorFill_cost_le f (List.finRange m) (Vector.replicate m seed) hf
  rw [List.length_finRange] at hh
  exact Nat.add_le_add_left hh _

/-- A charged odd-mask pass reads the integer numerator and performs
one remainder and one comparison per edge. -/
def oddInputPlan (x : Euler.Input n m) (N : Vector ℤ m) : Charged (Euler.Input n m) :=
  (vectorPlan (fun e => Charged.pay 3 (decide (vectorFn N e % 2 = 1))) false).thenDo
    fun mask => Charged.pay 1 { x with enabled := mask }

/-- The charged mask computes the mask used by the parity proof. -/
-- Sketch: Apply vectorPlan_value.
@[simp] theorem oddInputPlan_value (x : Euler.Input n m) (N : Vector ℤ m) :
    (oddInputPlan x N).value = oddInput x N := by
  simp [oddInputPlan, vectorPlan_value, oddInput]

/-- Mask construction has linear size cost. -/
-- Sketch: Charge allocation, each exact integer mask computation,
-- indexed writes and the input record update.
theorem oddInputPlan_cost (x : Euler.Input n m) (N : Vector ℤ m) :
    (oddInputPlan x N).cost ≤ 6 * m + 1 := by
  have hh := vectorPlan_cost_le (fun e => Charged.pay 3 (decide (vectorFn N e % 2 = 1)))
    false (fee := 3) (fun _ => le_rfl)
  simp [oddInputPlan]
  omega

/-- Executable bounded orientation ticks with an explicit charge
for the loop-control event at each tick. -/
def orientationTicks (x : Euler.Input n m) : ℕ → Euler.State n m → Charged (Euler.State n m)
  | 0, z => Charged.free z
  | k + 1, z =>
    (Charged.pay 1 z).thenDo fun z' =>
      (Euler.chargedAdvance x z').thenDo (orientationTicks x k)

/-- The charged ticks compute the same vector traversal. -/
-- Sketch: Induct on the fixed iteration count.
theorem orientationTicks_value (x : Euler.Input n m) (k : ℕ) (z : Euler.State n m) :
    (orientationTicks x k z).value = (Euler.advance x)^[k] z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp [orientationTicks, Euler.chargedAdvance, Function.iterate_succ_apply, ih]

/-- Every tick has its stated constant local and control charge. -/
-- Sketch: Sum the explicit fees over the recursion.
theorem orientationTicks_cost (x : Euler.Input n m) (k : ℕ) (z : Euler.State n m) :
    (orientationTicks x k z).cost = (Euler.tickCharge + 1) * k := by
  induction k generalizing z with
  | zero => simp [orientationTicks]
  | succ k ih =>
    simp [orientationTicks, Euler.chargedAdvance, ih, Nat.mul_succ]
    omega

/-- The orientation call executes the already charged row construction
and the charged bounded traversal, returning the orientation marks. -/
def orientationPlan (x : Euler.Input n m) : Charged (Euler.Marks m) :=
  (Euler.chargedStart x).thenDo fun z =>
    (orientationTicks x (Euler.tickBudget n m) z).map Euler.State.marks

/-- The composed charge yields exactly the generic executable orientation. -/
-- Sketch: Substitute the preparation and iteration equalities.
@[simp] theorem orientationPlan_value (x : Euler.Input n m) :
    (orientationPlan x).value = Euler.orient x := by
  simp [orientationPlan, orientationTicks_value, Euler.orient, Euler.run]

/-- The orientation's structural work is its original framework budget. -/
-- Sketch: Add the charged preparation and the bounded ticks.
@[simp] theorem orientationPlan_cost (x : Euler.Input n m) :
    (orientationPlan x).cost = Euler.workBudget n m := by
  simp [orientationPlan, orientationTicks_cost, Euler.workBudget]

/-- Add or subtract an integer cost according to the mark. A missing
mark contributes zero. The constant fee covers index/mark lookup,
cost lookup and one exact integer addition or subtraction. -/
def signedCostStep (cost : Vector ℤ m) (marks : Euler.Marks m) (e : Fin m)
    (acc : ℤ) : Charged ℤ :=
  match marks[e.val] with
  | none => Charged.pay 3 acc
  | some true => Charged.pay 6 (acc + vectorFn cost e)
  | some false => Charged.pay 6 (acc - vectorFn cost e)

/-- The contribution is exactly the signed linear cost. -/
-- Sketch: Split on the three mark cases.
theorem signedCostStep_value (cost : Vector ℤ m) (marks : Euler.Marks m)
    (e : Fin m) (acc : ℤ) :
    (signedCostStep cost marks e acc).value = acc + vectorFn cost e * Euler.signed marks e := by
  unfold signedCostStep Euler.signed
  cases h : marks[e.val] with
  | none => simp [Euler.markSign]
  | some dir => cases dir <;> simp [Euler.markSign, sub_eq_add_neg]

/-- The cost of a signed-cost accumulation step is at most six. -/
-- Sketch: Inspect the three fixed branches.
theorem signedCostStep_cost (cost : Vector ℤ m) (marks : Euler.Marks m)
    (e : Fin m) (acc : ℤ) : (signedCostStep cost marks e acc).cost ≤ 6 := by
  unfold signedCostStep
  split <;> simp

/-- One charged scan of the edge costs. -/
def signedCostFold (cost : Vector ℤ m) (marks : Euler.Marks m) :
    List (Fin m) → ℤ → Charged ℤ
  | [], acc => Charged.free acc
  | e :: es, acc => (signedCostStep cost marks e acc).thenDo (signedCostFold cost marks es)

/-- The cost sum calculated by the single scan. -/
-- Sketch: Induct on the edge list and substitute signedCostStep_value.
theorem signedCostFold_value (cost : Vector ℤ m) (marks : Euler.Marks m)
    (es : List (Fin m)) (acc : ℤ) :
    (signedCostFold cost marks es acc).value =
      acc + (es.map (fun e => vectorFn cost e * Euler.signed marks e)).sum := by
  induction es generalizing acc with
  | nil => simp [signedCostFold]
  | cons e es ih =>
    simp [signedCostFold, ih, signedCostStep_value, add_assoc]

/-- The accumulation needs at most six operations per scanned edge. -/
-- Sketch: Sum signedCostStep_cost over the recursion.
theorem signedCostFold_cost (cost : Vector ℤ m) (marks : Euler.Marks m)
    (es : List (Fin m)) (acc : ℤ) :
    (signedCostFold cost marks es acc).cost ≤ 6 * es.length := by
  induction es generalizing acc with
  | nil => simp [signedCostFold]
  | cons e es ih =>
    simp only [signedCostFold, Charged.thenDo_cost, List.length_cons, Nat.mul_succ]
    have h := signedCostStep_cost cost marks e acc
    have h' := ih (signedCostStep cost marks e acc).value
    omega

/-- Compute the full signed orientation cost by a single integer scan. -/
def signedCostPlan (cost : Vector ℤ m) (marks : Euler.Marks m) : Charged ℤ :=
  signedCostFold cost marks (List.finRange m) 0

/-- The integer scan gives the global reversal decision's exact cost. -/
-- Sketch: Rewrite the enumeration sum as the finite edge sum.
@[simp] theorem signedCostPlan_value (cost : Vector ℤ m) (marks : Euler.Marks m) :
    (signedCostPlan cost marks).value = ∑ e, vectorFn cost e * Euler.signed marks e := by
  rw [signedCostPlan, signedCostFold_value, zero_add, ← List.sum_toFinset _ (List.nodup_finRange m)]
  simp

/-- The complete cost scan has linear work. -/
-- Sketch: Evaluate signedCostFold_cost at finRange.
theorem signedCostPlan_cost (cost : Vector ℤ m) (marks : Euler.Marks m) :
    (signedCostPlan cost marks).cost ≤ 6 * m := by
  simpa [signedCostPlan] using signedCostFold_cost cost marks (List.finRange m) 0

end BlockFlow.Gen.BinaryRounding

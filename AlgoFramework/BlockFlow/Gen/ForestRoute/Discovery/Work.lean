import BlockFlow.Gen.ForestRoute.Discovery.Output

/-!
# Charged discovery of a represented forest

The row scatter uses the Euler library's charged construction.
The visited and parent vectors have n entries each. Each tick
does a bounded number of root, stack-head, row-head, mask and
indexed update operations. The final reverse postorder scan
is charged per list entry. All sizes and work follow from
the actual executable plans; realization of indexed vector
access and replacement is a separate storage obligation.
-/

namespace BlockFlow.Gen.ForestRoute.Discovery

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRouting

variable {n m : ℕ}

/-- The initializer allocates all rows and visit/parent tables. -/
def startPlan (x : Euler.Input n m) : Charged (State n m) :=
  (Euler.chargedRowsFold x (List.finRange m)).thenDo fun rows =>
    (Charged.pay n (Vector.replicate n false)).thenDo fun visited =>
      (Charged.pay n (Vector.replicate n none)).thenDo fun parents =>
        Charged.pay 1 ⟨0, rows, visited, parents, [], []⟩

/-- The charged preparation equals the executable initial state. -/
-- Sketch: Substitute the Euler charged row-scatter equality.
@[simp] theorem startPlan_value (x : Euler.Input n m) : (startPlan x).value = start x := by
  simp [startPlan, Euler.chargedRowsFold_value, Euler.Input.rows, Euler.Input.entries, start]

/-- Preparation charges one incidence scatter and both vertex-table allocations. -/
-- Sketch: The finite edge enumeration has length m.
@[simp] theorem startPlan_cost (x : Euler.Input n m) :
    (startPlan x).cost = 3 * n + 12 * m + 1 := by
  simp [startPlan, Euler.chargedRowsFold_cost]
  omega

/-- Fixed primitive-event allowance per traversal tick. It counts
the stack test, root or row/head lookup, pop, mask and visit
tests, possible endpoint/tag lookup, visit and parent updates,
stack cons and record updates. -/
def tickCharge : ℕ := 18

/-- Price the constant-size tick. -/
def tickPlan (x : Euler.Input n m) (s : State n m) : Charged (State n m) :=
  Charged.pay tickCharge (advance x s)

/-- Execute a prescribed number of traversal ticks, charging their
local events and an additional loop-control event per tick. -/
def ticksPlan (x : Euler.Input n m) : ℕ → State n m → Charged (State n m)
  | 0, s => Charged.free s
  | k + 1, s =>
    (Charged.pay 1 s).thenDo fun w =>
      (tickPlan x w).thenDo (ticksPlan x k)

/-- The tick plan is the same executable iteration. -/
-- Sketch: Induct over the number of ticks.
theorem ticksPlan_value (x : Euler.Input n m) (k : ℕ) (s : State n m) :
    (ticksPlan x k s).value = (advance x)^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [ticksPlan, tickPlan, Function.iterate_succ_apply, ih]

/-- The charged tick scan has constant work per tick. -/
-- Sketch: Sum the local and loop-control event charges.
theorem ticksPlan_cost (x : Euler.Input n m) (k : ℕ) (s : State n m) :
    (ticksPlan x k s).cost = (tickCharge + 1) * k := by
  induction k generalizing s with
  | zero => simp [ticksPlan]
  | succ k ih =>
    simp [ticksPlan, tickPlan, ih, Nat.mul_succ]
    omega

/-- Reverse the completion list by one charged list-head pass. -/
def reversePlan {A : Type} : List A → List A → Charged (List A)
  | [], acc => Charged.free acc
  | v :: vs, acc => (Charged.pay 2 (v :: acc)).thenDo (reversePlan vs)

/-- The charged accumulator computes the reverse list. -/
-- Sketch: Induct on the scanned list with the accumulator generalized.
theorem reversePlan_value {A : Type} (vs acc : List A) :
    (reversePlan vs acc).value = vs.reverse ++ acc := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v vs ih => simp [reversePlan, ih, List.reverse_cons, List.append_assoc]

/-- Reversal counts one scan and cons event per list cell. -/
-- Sketch: Sum the fixed charge over the recursive list traversal.
theorem reversePlan_cost {A : Type} (vs acc : List A) :
    (reversePlan vs acc).cost = 2 * vs.length := by
  induction vs generalizing acc with
  | nil => simp [reversePlan]
  | cons v vs ih => simp [reversePlan, ih, Nat.mul_succ, Nat.add_comm]

/-- Complete charged forest postorder discovery. -/
def representPlan (x : Euler.Input n m) : Charged (Postorder n m) :=
  (startPlan x).thenDo fun s =>
    (ticksPlan x (ticks n m) s).thenDo fun z =>
      (reversePlan z.doneRev []).thenDo fun vs =>
        Charged.pay 1 ⟨z.parents, vs⟩

/-- The actual plan returns the executable representation. -/
-- Sketch: Substitute the charged start, ticks and reversal values.
@[simp] theorem representPlan_value (x : Euler.Input n m) :
    (representPlan x).value = represent x := by
  simp [representPlan, ticksPlan_value, reversePlan_value, represent, run]

/-- A linear budget for the full discovery including all storage
initialization and final list reversal. -/
def workBudget (n m : ℕ) : ℕ := 5 * n + 12 * m + 2 + (tickCharge + 1) * ticks n m

/-- The actual charged plan has precisely its linear budget,
on every represented input, whether or not its mask is a forest. -/
-- Sketch: The completed list has exactly n entries. Charge the
-- scatter, all fixed-budget ticks and the reversal scan.
theorem representPlan_cost (x : Euler.Input n m) :
    (representPlan x).cost = workBudget n m := by
  let s := run x (ticks n m)
  have h := run_valid x (ticks n m)
  obtain ⟨hr, hs⟩ := h.finished_of_more_false (run_finished x)
  have hd : s.doneRev.length = n := h.done_length hr hs
  simp only [representPlan, Charged.thenDo_cost, startPlan_cost, ticksPlan_cost,
    startPlan_value, ticksPlan_value, reversePlan_cost, Charged.pay_cost]
  change 3 * n + 12 * m + 1 + ((tickCharge + 1) * ticks n m +
    (2 * s.doneRev.length + 1)) = _
  rw [hd]
  unfold workBudget
  omega

/-- The charged forest representation satisfies its exact contract. -/
-- Sketch: Substitute the representation value in the terminal
-- traversal correctness theorem.
theorem representPlan_correct (x : Euler.Input n m)
    (hf : IsForest (storedGraph x) (enabledSet x)) :
    (representPlan x).value.Rep x (enabledSet x) := by
  rw [representPlan_value]
  exact represent_correct x hf

/-- The framework path work is bounded by remaining traversal
events times the constant local tick fee. -/
-- Sketch: Charge each transition from the rank decrease.
theorem dynamics_work (x : Euler.Input n m) :
    (dynamics x).Bounded (fun _ _ => tickCharge) (fun s => tickCharge * s.rank) := by
  apply Dynamics.byCredit
  intro s t hstep
  obtain ⟨h, hm, rfl⟩ := hstep
  have hr := advance_rank h hm
  rw [← hr, Nat.mul_add, Nat.mul_one]
  omega

end BlockFlow.Gen.ForestRoute.Discovery

import Engine.FixedGridRetry
import Engine.FixedGridAttemptBudget

/-!
# Deterministic resource bound for sliced bit retries

Each reserved attempt pays the input slice, fixed-width decoding,
full initialization, flat iteration and final integer check. The
bound is independent of all bit values and accepted coordinates.
-/

namespace Engine.FixedGrid.Storage.Retry

def unitWork (h : Header) (width s b : Nat) :=
  let words := h.2.1
  let digits := h.2.2.1
  3 * width + 8 + (1 + (words * (1 + (2 * digits + 4) + 5) + words + 5 +
    Attempt.budget h.1 words s b)) + 3

def budget (h : Header) (r width s b : Nat) :=
  1 + (r * unitWork h width s b + 3) + 1

theorem call_cost (x : Header × List Nat) {s b : Nat} (h : Attempt.Limits x.1.1 s b) :
    3 * x.2.length + 8 + callPlan.cost x + 3 ≤ unitWork x.1 x.2.length s b := by
  have ha := Attempt.uniform_cost (BitAttempt.expand (trial x)) h
  have hl : (BitAttempt.expand (trial x)).1.2.length = x.1.2.1 := by
    simp [BitAttempt.expand, trial, BitWords.build]
  rw [hl] at ha
  change 3 * x.2.length + 8 + (1 + (BitWords.plan.cost (trial x).1.2 +
    Attempt.plan.cost (BitAttempt.expand (trial x)))) + 3 ≤ _
  rw [BitWords.cost]
  exact Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl ha))) le_rfl

theorem cost_le (x : Input) {s b : Nat} (h : Attempt.Limits x.1.1 s b) :
    plan.cost x ≤ budget x.1 x.2.1 x.2.2.1 s b := by
  have aux (is : List Nat) :
      (is.map (fun i => SlicedRetry.fee call callPlan x i + 3)).sum ≤
        is.length * unitWork x.1 x.2.2.1 s b := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have hj := call_cost (SlicedRetry.argument x i) h
      have hl : (SlicedRetry.argument x i).2.length = x.2.2.1 := by
        simp [SlicedRetry.argument, SlicedRetry.slice]
      rw [hl] at hj
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih hj
  have ht := aux (List.range x.2.1)
  rw [List.length_range] at ht
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add ht le_rfl)) le_rfl

end Engine.FixedGrid.Storage.Retry

import Engine.FixedGridOwnedRetry
import Engine.FixedGridFlagAttemptCost
import MachineKit.ListGrowth

/-!
# Raw input growth for the owned retry controller

The machine cost uses the actual indexed traversal charge. Establish
polynomial growth by evaluating the existing attempt estimate on a
zero-filled vector of the declared word count. Only its length
matters to the estimate. No such vector is built at execution time.
-/

namespace Engine.FixedGrid.Storage.Retry

open Formalgo Formalgo.Lib.IR MachineKit.Control

private def estimateInput (h : Header) : Attempt.Input :=
  ((h.1, List.replicate h.2.1 0), h.2.2.2.2)

private theorem zeros_metric (n : Nat) : inputMetric (List.replicate n (0 : Nat)) ≤ n + 1 := by
  apply WordMetric.metric_le
  · apply WordMetric.list (by simp)
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact WordMetric.nat (Nat.zero_le _)
  · change ((List.replicate n (0 : Nat)).length ::
      (List.replicate n (0 : Nat)).flatMap (fun v => [v])).length ≤ n + 1
    simp

private theorem estimate_metric (h : Header) :
    inputMetric (estimateInput h) ≤ 3 * inputMetric h + 1 := by
  have h1 := Growth.MetricPath.le (u := fun x : Header => x.1) h
  have h2 := Growth.MetricPath.le (u := fun x : Header => x.2.1) h
  have h3 := Growth.MetricPath.le (u := fun x : Header => x.2.2.2.2) h
  have hn : h.2.1 ≤ inputMetric h.2.1 :=
    le_inputMetric _ (by change h.2.1 ∈ [h.2.1]; simp)
  apply (Growth.metric_pair_le _ _).trans
  apply (Nat.add_le_add (Growth.metric_pair_le _ _) h3).trans
  have := zeros_metric h.2.1
  omega

private def estimate (h : Header) : Nat :=
  Attempt.budget h.1 h.2.1 (Attempt.rawSupport h.1) (Attempt.rawBits h.1)

private instance estimateGrowth : Growth estimate := by
  obtain ⟨C, d, hw⟩ := Attempt.flagWorkGrowth.bound
  apply Growth.of_le (g := fun h => C * (3 * inputMetric h + 1 + 2) ^ d)
  intro h
  have he : estimate h ≤ Attempt.flagWork (estimateInput h) := by
    simp [estimate, Attempt.flagWork, estimateInput]
  exact he.trans ((hw _).trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (Nat.add_le_add_right (estimate_metric h) 2) d)))

/-- Exact plan charge, including slices, copies, loop guards and
natural flags. -/
def controllerWork (x : Input) := ownedPlan.cost x

theorem controllerSolves : ownedPlan.kernel.Solves
    (fun x y => y = flagResult x) controllerWork := ownedPlan.correct

set_option synthInstance.maxSize 4096 in
-- Compose the schedule and the header and iteration charge dictionaries.
set_option synthInstance.maxHeartbeats 800000 in
-- The raw schedule uses several independent projections of a large header.
instance controllerWorkGrowth : Growth controllerWork := by
  letI : Growth (fun x : Input => headerCloneWork x.1) := Growth.fst headerCloneWork
  letI : Growth (fun x : Input => estimate x.1) := Growth.fst estimate
  let raw := fun x : Input => ownedBudget x.1 x.2.1 x.2.2.1
      (Attempt.rawSupport x.1.1) (Attempt.rawBits x.1.1)
  letI : Growth raw := by
    change Growth (fun x : Input => x.2.1 * (headerCloneWork x.1 +
      2 * (3 * x.2.2.1 + 8 + (1 + (x.1.2.1 * (1 + (2 * x.1.2.2.1 + 4) + 5) +
      x.1.2.1 + 5 + estimate x.1)) + 3)) + 3)
    infer_instance
  exact Growth.of_le (g := raw) (fun x => owned_cost x (Attempt.rawLimits x.1.1))

end Engine.FixedGrid.Storage.Retry

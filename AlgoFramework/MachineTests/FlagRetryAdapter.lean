import Engine.FlagRetryAdapter

/-!
# The retry adapter on a concrete compiled attempt

The attempt reads two words: a value and a verdict. All three
supplied regions are compiled here, so both adapter regions are
instantiated end to end.
-/

namespace MachineTests.FlagRetryAdapter
open Engine Engine.FlagRetry Engine.SlicedRetry MachineKit.Control

def attemptOf (y : Nat × List Nat) : Nat × Nat := (y.1 + y.2.getD 0 0, min (y.2.getD 1 0) 1)

noncomputable def attemptRegion : VerifiedRegion attemptOf :=
  verified_moving_action(fun y : Nat × List Nat =>
    (y.1 + y.2.getD 0 0, min (y.2.getD 1 0) 1))

noncomputable def copyRegion : VerifiedRegion (fun p : Nat => (p, p)) :=
  verified_action(fun p : Nat => (p, p))

noncomputable def initRegion : VerifiedRegion (fun x : Input Nat => (x, (default : Nat))) :=
  verified_action(fun x : Input Nat => (x, (0 : Nat)))

theorem init_cost (x : Input Nat) : initRegion.plan.cost x ≤ 1 := le_rfl

noncomputable def retry : VerifiedRegion (run attemptOf) :=
  adapterRegion copyRegion attemptRegion initRegion init_cost

noncomputable def reserved : VerifiedRegion (reservedOutput attemptOf) :=
  reservedRegion copyRegion attemptRegion initRegion init_cost

/-! ## Fail, then succeed -/

-- The second row succeeds. The third would also succeed, with another value.
example : run attemptOf (10, 3, 2, [7, 0, 5, 1, 9, 1]) = (15, 1) := by decide

-- Whatever the later rows hold, the answer is that of the first success.
example (v w : Nat) : run attemptOf (10, 3, 2, [7, 0, 5, 1, v, w]) = (15, 1) := rfl

-- A callback that differs only after the first success gives the same answer.
example (f' : Nat × List Nat → Nat × Nat)
    (h : ∀ i ≤ 1, f' (argument (10, 3, 2, [7, 0, 5, 1, 9, 1]) i) =
      attemptOf (argument (10, 3, 2, [7, 0, 5, 1, 9, 1]) i)) :
    run f' (10, 3, 2, [7, 0, 5, 1, 9, 1]) = (15, 1) :=
  run_stable_after_success attemptOf f' _ 1 (by decide) (by decide) h

example : retry.plan.kernel.Meets (10, 3, 2, [7, 0, 5, 1, 9, 1]) (fun y => y = (15, 1))
    (retry.plan.cost (10, 3, 2, [7, 0, 5, 1, 9, 1])) :=
  (retry.plan.correct _).weaken (fun _ h => h.trans (by decide)) le_rfl

-- Every row fails: the verdict stays zero.
example : (run attemptOf (10, 2, 2, [7, 0, 5, 0])).2 = 0 := by decide

/-! ## The cursor passes the whole reservation -/

theorem segment_block (pre block post : List Nat) :
    segment (pre ++ block ++ post) pre.length block.length = block := by
  apply List.ext_getElem
  · simp [segment]
  · intro j _ h
    simp [segment, List.getD_eq_getElem?_getD, List.getElem?_append_right,
      List.getElem?_append_left h, h]

private theorem reserved_block (pre post : List Nat) (k n : Nat) (block : List Nat)
    (hb : block.length = k * n) :
    reserved.plan.kernel.Meets ((10, k, n), (pre.length, pre ++ block ++ post))
      (fun y => y = (run attemptOf (10, k, n, block),
        (pre.length + k * n, pre ++ block ++ post)))
      (reserved.plan.cost ((10, k, n), (pre.length, pre ++ block ++ post))) := by
  refine (reserved.plan.correct _).weaken (fun y h => ?_) le_rfl
  rw [h]
  simp only [reservedOutput, cutInput, ← hb, segment_block]

-- Early success: the cursor still passes all three rows.
example (pre post : List Nat) :
    reserved.plan.kernel.Meets ((10, 3, 2), (pre.length, pre ++ [7, 0, 5, 1, 9, 1] ++ post))
      (fun y => y = ((15, 1), (pre.length + 6, pre ++ [7, 0, 5, 1, 9, 1] ++ post)))
      (reserved.plan.cost ((10, 3, 2), (pre.length, pre ++ [7, 0, 5, 1, 9, 1] ++ post))) :=
  reserved_block pre post 3 2 [7, 0, 5, 1, 9, 1] rfl

-- Total failure advances by the same amount.
example (pre post : List Nat) :
    reserved.plan.kernel.Meets ((10, 2, 2), (pre.length, pre ++ [7, 0, 5, 0] ++ post))
      (fun y => y.1.2 = 0 ∧ y.2.1 = pre.length + 4)
      (reserved.plan.cost ((10, 2, 2), (pre.length, pre ++ [7, 0, 5, 0] ++ post))) :=
  (reserved_block pre post 2 2 [7, 0, 5, 0] rfl).weaken
    (fun _ h => by
      rw [h]
      exact ⟨show (run attemptOf (10, 2, 2, [7, 0, 5, 0])).2 = 0 by decide, rfl⟩) le_rfl

-- No attempts: the cursor does not move.
example (pre post : List Nat) :
    reserved.plan.kernel.Meets ((10, 0, 2), (pre.length, pre ++ [] ++ post))
      (fun y => y = ((0, 0), (pre.length, pre ++ [] ++ post)))
      (reserved.plan.cost ((10, 0, 2), (pre.length, pre ++ [] ++ post))) :=
  reserved_block pre post 0 2 [] rfl

/-! ## The binary-tape statement applies -/

def verdict (y : Nat × List Nat) : Nat × Bool := (y.1 + y.2.getD 0 0, decide (1 ≤ y.2.getD 1 0))

theorem attempt_encode (y : Nat × List Nat) : attemptOf y = encode (verdict y) := by
  unfold attemptOf verdict encode
  by_cases h : 1 ≤ y.2.getD 1 0
  · simp only [h, decide_true, if_true, Nat.min_eq_right h]
  · have h0 : y.2.getD 1 0 = 0 := by omega
    simp only [h0]
    rfl

example (pre post : List Nat) (bits : Fin (3 * 2) → Fin 2) :=
  reservedRegion_meets copyRegion attemptRegion initRegion init_cost verdict attempt_encode
    10 3 2 pre post bits

end MachineTests.FlagRetryAdapter

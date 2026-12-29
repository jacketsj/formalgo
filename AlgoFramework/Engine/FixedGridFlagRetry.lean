import Engine.FlagRetry
import Engine.FixedGridFlagAttempt
import Engine.FixedGridRetryBudget

/-!
# Counted retries of the integer acceptance program

Each slice goes through word decoding, setup, a counted shared-state
loop and the natural residual verdict. The resulting buffer and flag
encode exactly the original finite solver output on every input.
-/

namespace Engine.FixedGrid.Storage.Retry

def flagCall (x : Header × List Nat) :=
  Attempt.flagResult (BitAttempt.expand (trial x))

def flagCallPlan : Algorithm flagCall :=
  let decode := (BitWords.plan.second Begin.Input).first Residual.CheckControls
  (decode.thenDo Attempt.flagPlan).prepare trial

def flagResult := FlagRetry.run flagCall
def flagPlan : Algorithm flagResult := FlagRetry.plan flagCall flagCallPlan

-- Sketch: The two programs agree per slice, including an early
-- rejection by the norm test. The same first success is retained.
theorem flag_eq (x : Input) : flagResult x = FlagRetry.encode (result x) :=
  FlagRetry.run_eq flagCall call (fun _ => rfl) x

-- Sketch: Reserve one extra call per paired update. The decoder's
-- output length depends only on the header, even for short slices.
theorem flag_call_cost (x : Header × List Nat) {s b : Nat}
    (h : Attempt.Limits x.1.1 s b) :
    3 * x.2.length + 12 + flagCallPlan.cost x ≤ 2 * unitWork x.1 x.2.length s b := by
  have ha := Attempt.flag_cost (BitAttempt.expand (trial x)) h
  have hl : (BitAttempt.expand (trial x)).1.2.length = x.1.2.1 := by
    simp [BitAttempt.expand, trial, BitWords.build]
  rw [hl] at ha
  change 3 * x.2.length + 12 + (1 + (BitWords.plan.cost (trial x).1.2 +
    Attempt.flagPlan.cost (BitAttempt.expand (trial x)))) ≤ _
  rw [BitWords.cost]
  simp only [unitWork, BitWords.work, trial, BitAttempt.expand] at ha ⊢
  omega

theorem flag_cost (x : Input) {s b : Nat} (h : Attempt.Limits x.1.1 s b) :
    flagPlan.cost x ≤ 2 * budget x.1 x.2.1 x.2.2.1 s b := by
  have hs (i : Nat) :
      3 * x.2.2.1 + 12 + flagCallPlan.cost (SlicedRetry.argument x i) ≤
        2 * unitWork x.1 x.2.2.1 s b := by
    have ht := flag_call_cost (SlicedRetry.argument x i) h
    have hl : (SlicedRetry.argument x i).2.length = x.2.2.1 := by
      simp [SlicedRetry.argument, SlicedRetry.slice]
    rw [hl] at ht
    exact ht
  apply (FlagRetry.cost_le flagCall flagCallPlan x hs).trans
  unfold budget
  rw [Nat.mul_left_comm x.2.1]
  omega

end Engine.FixedGrid.Storage.Retry

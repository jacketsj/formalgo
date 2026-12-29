import BlockFlow.Impl.Stage.Controller

/-!
# Pathwise scalar cost of the control loop

The limits cap the number of steps even for untrusted replies.
At a boundary only the objective case can run an exit check.
-/

namespace BlockFlow.Impl.Stage

open Engine BlockFlow.Spec BlockFlow.Ipm.Driver

variable {V T A : Type} {n m J : ℕ}

/-- Uniform scalar fees on the two component services. -/
structure Fees (b : Services V T A n m J) (hCost refine test : ℕ) : Prop where
  improve : ∀ p r f t, (b.improve p r f t).Within (opFee hCost) refine
  check : ∀ k f, (b.check k f).Within (opFee hCost) test

/-- One action costs at most a refinement or a boundary check and rescaling. -/
def stepFee (n m J refine test : ℕ) := max refine (test + (n + 2 * m + J + 2))

variable [Inhabited V] {b : Services V T A n m J} {hCost refine test : ℕ} (l : Limits)

-- Sketch: Compare the component fees with the larger budget.
theorem step_within (hf : Fees b hCost refine test) (s : Cursor V n m J) (t : T) :
    (step l b s t).Within (opFee hCost) (stepFee n m J refine test) := by
  rcases s with ⟨p, _ | r, f⟩
  · cases p with
    | penalty k =>
      simp only [step, penalty]
      split
      · refine Method.Within.mono (n := 1 + (m + (m + J))) ?_ (le_trans ?_ (le_max_right _ _))
        · exact (halve_within f hCost).bind (m := 0) fun _ => Method.within_pure _ _
        · omega
      · refine Method.Within.mono (n := 1) ?_ (le_trans ?_ (le_max_right _ _))
        · exact (drop_within f hCost).bind (m := 0) fun _ => Method.within_pure _ _
        · omega
    | objective k =>
      simp only [step, objective]
      refine Method.Within.mono ?_ (le_max_right _ _)
      refine (hf.check k f).bind ?_
      rintro (_ | out)
      · dsimp only
        split
        · refine Method.Within.mono (n := 1 + (1 + (n + (m + J)))) ?_ ?_
          · exact (double_within f hCost).bind (m := 0) fun _ => Method.within_pure _ _
          · omega
        · exact Method.within_pure _ _
      · exact Method.within_pure _ _
  · simp only [step]
    refine Method.Within.mono ?_ (le_max_left _ _)
    apply (hf.improve p r f t).bind (m := 0)
    rintro (_ | out) <;> exact Method.within_pure _ _

-- Sketch: Run the bounded tape lemma on the truncated input.
theorem run_within (hf : Fees b hCost refine test) (f : Frame V n m J) (ts : List T) :
    (run l b f ts).Within (opFee hCost) (l.fuel * stepFee n m J refine test) :=
  (StopTape.within (step_within l hf) none (ts.take l.fuel) (first l f)).mono
    (Nat.mul_le_mul_right _ (List.length_take_le _ _))

end BlockFlow.Impl.Stage

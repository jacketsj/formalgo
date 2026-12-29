import BlockFlow.Ipm.Nonlinear.Tape.Cursor
import BlockFlow.Ipm.Nonlinear.Tape.Remainder
import BlockFlow.Ipm.Nonlinear.Cap.Amplify

/-! # Capped retries with an explicit binary source

The retry controller reserves all its 2*t equally sized trial
slices. The stopping process and its charge cap are unchanged.
The computation observes these indexed pair tables through the
existing independent-trial retry function.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine Engine.Stochastic Engine.Independent BlockFlow.Gen BinaryReplay

variable {C : Type} (b K : ℕ)
  (P : Process (Fin (2 ^ b) × Fin (2 ^ b)) C)
  (fee : C → (Fin (2 ^ b) × Fin (2 ^ b)) → ℕ)
  (s : C) (test : C → Prop) (a : ℝ)

/-- The binary source reserves precisely 2*t trials even if the
first successful result occurs early in the retry observation. -/
noncomputable def cappedM (t : ℕ) : Method Ret (Option {x // test x}) :=
  (fun gs => (Process.retry (Cap.attempt P fee s test a K)).run gs none) <$>
    trialsM b K (2 * t)

noncomputable def guardedCappedM (budget t : ℕ) : Method Ret (Option {x // test x}) :=
  if retryBits b K (2 * t) ≤ budget then cappedM b K P fee s test a t else pure none

theorem cappedM_within (t : ℕ) :
    (cappedM b K P fee s test a t).Within (fun _ => 1) (retryBits b K (2 * t)) :=
  (trialsM_within b K (2 * t)).map _

theorem guardedCappedM_within (budget t : ℕ) :
    (guardedCappedM b K P fee s test a budget t).Within (fun _ => 1) budget := by
  unfold guardedCappedM
  split
  · exact (cappedM_within b K P fee s test a t).mono (by assumption)
  · exact Method.within_pure _ _

-- Sketch: The generated tables have the exact finite independent
-- uniform law appearing in Cap.draw. The observation is identical.
theorem cappedM_law (t : ℕ) :
    (cappedM b K P fee s test a t).interpret fair = Cap.draw P fee s test a K t := by
  unfold cappedM
  rw [Method.interpret_pmf_map]
  change PMF.map _ ((trialsM b K (2 * t)).interpret
    (fun _ => PMF.uniformOfFintype (Fin 2))) = _
  rw [trialsM_law]
  rfl

theorem cappedM_run (xs : List ℕ) (i t : ℕ) :
    run xs (cappedM b K P fee s test a t) i =
      ((Process.retry (Cap.attempt P fee s test a K)).run (trialsAt xs i b K (2 * t)) none,
        i + retryBits b K (2 * t)) := by
  rw [cappedM,run_map,trialsM_run]

theorem guardedCappedM_run (xs : List ℕ) (i budget t : ℕ) :
    run xs (guardedCappedM b K P fee s test a budget t) i =
      if retryBits b K (2 * t) ≤ budget then
        ((Process.retry (Cap.attempt P fee s test a K)).run (trialsAt xs i b K (2 * t)) none,
          i + retryBits b K (2 * t))
      else (none,i) := by
  unfold guardedCappedM
  split
  · exact cappedM_run b K P fee s test a xs i t
  · rfl

/-- The finite machine input has the same output law on uniform
binary words, even when a longer tape is supplied for later calls. -/
theorem cappedM_tapeLaw (t N : ℕ) (h : retryBits b K (2 * t) ≤ N) :
    (tapePMF (Law.uniform (Fin 2)) N).map
      (fun xs => (run (xs.map Fin.val) (cappedM b K P fee s test a t) 0).1) =
        Cap.draw P fee s test a K t := by
  have he : (fun xs : List (Fin 2) =>
      (run (xs.map Fin.val) (cappedM b K P fee s test a t) 0).1) =
      play (cappedM b K P fee s test a t) :=
    funext fun xs => run_bits xs _
  rw [he,law ((cappedM_within b K P fee s test a t).mono h)]
  exact cappedM_law b K P fee s test a t

end BlockFlow.Ipm.Nonlinear.Tape

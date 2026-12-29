import BlockFlow.Rbcd.Ellipsoid.Solver.Probe

/-! # Deterministic exact local solver

The reference arithmetic algorithm is a bounded recursion, using
only the initial ball, objective probe data and public bit allowance.
It does not receive the analytic witness or the unknown minimizer.
The typed method controller gives its correctness and service count. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver
open Engine

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def runExact (p : ProbeData E) : Nat → State E → Result E
  | 0,s => (none,s)
  | k+1,s =>
    match p.probe s.center with
    | none => (some s.center,s)
    | some a => runExact p k (advance s a)

-- Sketch: Interpret each probe and update by its actual exact
-- implementation. Both controller branches then reduce to the
-- recursive reference calculation at the same state and fuel.
theorem runExact_eq {p : ProbeData E} (h : Analytic p) (k : Nat) (s : State E) :
    runExact p k s=(runM h.u h.r h.good k s).interpret (M := Id) (provider h) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [runExact,runM,Method.interpret_bind,Method.interpret_ask]
    change _= (match p.probe s.center with
      | none => (pure (some s.center,s) : Method (Reply h.u h.r h.good) (Result E))
      | some a => do let t ← Method.ask (R := Reply h.u h.r h.good) (.cut s a)
                     runM h.u h.r h.good k t.val).interpret (M := Id) (provider h)
    cases ha : p.probe s.center with
    | none => rfl
    | some a =>
      rw [Method.interpret_bind,Method.interpret_ask]
      exact ih (advance s a)

private theorem ensures_id {Q A : Type} {R : Q → Type} (m : Method R A)
    (answer : ∀ q, R q) {P : A → Prop} (h : m.Ensures P) :
    P (m.interpret (M := Id) answer) := by
  induction m with
  | done a => exact h
  | call q k ih => exact ih (answer q) (h (answer q))

/-- First successful local center, or a failed status if called
outside the established sizing conditions. -/
noncomputable def solveExact (p : ProbeData E) (b : Nat) : Result E :=
  runExact p (fuel (Module.finrank ℝ E) b) (start p.center p.radius)

-- Sketch: The public dyadic budget and analytic invariant rule
-- out exhaustion in every admissible controller interpretation,
-- including the explicit exact probe and update.
theorem solveExact_correct {p : ProbeData E} (h : Analytic p)
    (hd : 2≤Module.finrank ℝ E) (b : Nat) (hb : p.radius/h.r≤2^b) :
    ∃ x, (solveExact p b).1=some x ∧
      x∈Metric.closedBall p.center p.radius ∧ x∈h.D ∧ ‖p.gradient x‖≤p.tolerance := by
  have hh := solveM_correct h.r_pos h.hR hd b hb h.start_ball (good := h.good)
  have hi := ensures_id _ (provider h) hh
  change ∃ x, ((runM h.u h.r h.good (fuel (Module.finrank ℝ E) b)
    (start p.center p.radius)).interpret (M := Id) (provider h)).1=some x ∧ h.good x at hi
  rw [← runExact_eq h] at hi
  exact hi

end BlockFlow.Rbcd.Ellipsoid.Solver

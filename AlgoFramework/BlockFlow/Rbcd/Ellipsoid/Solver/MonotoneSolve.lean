import BlockFlow.Rbcd.Ellipsoid.Solver.Monotone

/-! # From valid cuts to a bounded search for a small residual -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver

open Engine
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

-- Sketch: At each recursive call specialize the controller guarantee
-- to the deterministic probe and the exact central cut.
private theorem run_ensures {p : ProbeData E} {u : E} {r : ℝ} {good : E → Prop}
    (hv : ∀ x, ProbeSpec u r good x (p.probe x))
    (k : ℕ) (s : State E) {P : Result E → Prop}
    (h : (runM u r good k s).Ensures P) : P (runExact p k s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rw [runM] at h
    have hx := h ⟨p.probe s.center,hv _⟩
    rw [runExact]
    cases he : p.probe s.center with
    | none => simp only [he] at hx; exact hx
    | some a =>
      simp only [he] at hx
      exact ih (advance s a) (hx ⟨_,rfl⟩)

-- Sketch: The monotone probe retains a ball at every failed test,
-- so the geometric cut bound precludes exhaustion.
theorem MonotoneData.solve {p : ProbeData E} (h : MonotoneData p)
    (hd : 2 ≤ Module.finrank ℝ E) (b : ℕ) (hb : p.radius / h.r ≤ 2^b) :
    ∃ x, (solveExact p b).1 = some x ∧ h.good x :=
  run_ensures h.probe_valid _ _
    (solveM_correct h.r_pos h.hR hd b hb h.start_ball (good := h.good))

end BlockFlow.Rbcd.Ellipsoid.Solver

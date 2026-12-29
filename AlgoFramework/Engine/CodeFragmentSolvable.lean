import Engine.CodeFragment
import Mathlib.Tactic

/-! A machine theorem from a finite instruction fragment and an ordinary
standard tape code. This theorem is independent of the instruction set
and tape cell type. -/

namespace Engine.CodeFragment
open Formalgo

private theorem run_halted_of_le {PC I O Memory : Type} [Fintype PC] [Fintype O]
    {p : Program PC I O} {sem : Semantics I O Memory}
    {k l : Nat} (hkl : k ≤ l) {t u : Program.State PC Memory}
    (h : p.run sem k t = .halted u) : p.run sem l t = .halted u := by
  induction k generalizing l t with
  | zero => simp [Program.run] at h
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      simp only [Program.run] at h ⊢
      cases hs : p.step sem t with
      | running v =>
        simp only [hs] at h ⊢
        exact ih (by omega) h
      | halted v =>
        simpa only [hs] using h

variable {I A V X Y : Type} [NatCast A] [DecidableEq A] [Inhabited V]
  [Code X V] [Code Y V]

/-- Compose a fragment run, output postcondition, and halt instruction into
a machine theorem with a per-input upper bound on the instruction count. -/
theorem solvableWithin (f : CodeFragment I) (sem : Semantics I Bool (Tape A V))
    (halt : I) (hh : ∀ t, sem.exec halt t = (none, t))
    (spec : IOSpec X Y) (time : X → Nat)
    (correct : ∀ x, ∃ t k, f.Runs sem (TapeCoding.standard (Output := Y) |>.encode x) t k ∧
      spec.valid x ((TapeCoding.standard (Input := X)).decode t) ∧ k + 1 ≤ time x) :
    sem.SolvableWithin spec time := by
  letI := f.finite
  let p := f.program halt
  refine ⟨Option f.PC, inferInstance, p, ?_, ?_⟩
  · intro x
    obtain ⟨t, k, hr, hs, _⟩ := correct x
    exact ⟨_, ⟨k + 1, ⟨none, t⟩, Trace.halts hr halt hh, rfl⟩, hs⟩
  · intro x
    obtain ⟨t, k, hr, _, hb⟩ := correct x
    exact ⟨⟨none, t⟩, run_halted_of_le hb (Trace.halts hr halt hh)⟩

end Engine.CodeFragment

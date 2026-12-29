import Staging.Rules
import CompilerLab.Work

/-!
# Lifting executable loop specifications to open programs

LLM-generated; not checked by a human.

The input-dependent fuel belongs to the termination proof. The compiled syntax
has one fixed loop, regardless of how long a particular input runs.
-/

namespace Staging

open CompilerLab

variable {O G S : Type}

def jobs (op : O → S → Job S) (test : G → S → Bool) : Model O G S where
  action o s t n := (op o s).result = t ∧ (op o s).work = n
  check g s b := test g s = b

theorem run_loop (op : O → S → Job S) (test : G → S → Bool)
    (o : O) (g : G) (s : S) (fuel : Nat)
    (finished : test g (Job.loop (test g) (op o) fuel s).result = false) :
    Run (jobs op test) (.loop g (.act o)) s
      (Job.loop (test g) (op o) fuel s).result (Job.loop (test g) (op o) fuel s).work := by
  induction fuel generalizing s with
  | zero => exact .stop finished
  | succ n ih =>
    simp only [Job.loop] at finished ⊢
    by_cases h : test g s = true
    · simp only [if_pos h, Job.thenDo, ← Nat.add_assoc] at finished ⊢
      refine Run.more (M := jobs op test) (u := (op o s).result) (n := (op o s).work)
        ?_ ?_ ?_
      · exact h
      · exact Run.act (M := jobs op test) (o := o) ⟨rfl, rfl⟩
      · exact ih _ finished
    · simp only [if_neg h] at finished ⊢
      exact Run.stop (M := jobs op test) (g := g) finished

/-- Lift an existing source-level proof without reconstructing a control-flow trace. -/
theorem lift_loop (op : O → S → Job S) (test : G → S → Bool)
    (o : O) (g : G) (s : S) (fuel bound : Nat) (P : S → Prop)
    (h : (Job.loop (test g) (op o) fuel s).Meets (fun t => P t ∧ test g t = false) bound) :
    ∃ t n, Run (jobs op test) (.loop g (.act o)) s t n ∧ P t ∧ n ≤ bound :=
  ⟨_, _, run_loop op test o g s fuel h.1.2, h.1.1, h.2⟩

end Staging

import Engine.Bounds
import Engine.Execute
import Engine.Scalars

/-! Compile a bounded iteration with all range and layout facts inferred.
LLM-generated, unreviewed. -/
namespace Engine.Registers
open Formalgo Formalgo.Lib.IR

theorem wf (a : Iteration Pair ℕ) [Lower a] : (code a).wf :=
  formed (by simp [plain, loop, body])

@[machine_lift] theorem compile {a : Iteration Pair ℕ}
    [Scalar a.test] [Scalar (fun x => (a.next x).1)] [Scalar (fun x => (a.next x).2)]
    [Scalar a.result] {goal : IOSpec Pair ℕ}
    {budget : Pair → ℕ} [Small budget] (h : a.Solves goal budget) :
    ∃ C : ℕ, (tdWordRAM (operations (code a))).SolvableWithin goal
      (fun x => C * (budget x + 1)) := by
  obtain ⟨C, run⟩ := AlgoIR.solvableWithin_of_supported (operations (code a)) (code a)
    (CompilerLab.Word.supports _) (wf a) goal _ _ (fun _ => by omega)
    (bounded budget) (realizes a h) _ (fun _ => le_rfl)
  exact ⟨C*4, by simpa only [Nat.mul_assoc] using run⟩
end Engine.Registers

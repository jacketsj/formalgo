import Engine.Batch
import Engine.Table

/-! Registrations for the table and batched recurrence compilers. -/
namespace Engine
open Formalgo Formalgo.Lib.IR

attribute [machine_rule] Table.refinesNat Table.summarize Table.maintainSum Table.maintainFold

structure Batched {S O : Type} (a : Iteration S O) (goal : IOSpec S O) (budget : S → ℕ) : Prop where
  single : a.Solves goal budget

theorem Iteration.Solves.batch {S O : Type} {a : Iteration S O} {goal : IOSpec S O}
    {budget : S → ℕ} (h : a.Solves goal budget) : Batched a goal budget := ⟨h⟩

namespace Registers.Batch

@[machine_lift] theorem compile {a : Iteration Pair ℕ}
    [Scalar a.test] [Scalar (fun x => (a.next x).1)] [Scalar (fun x => (a.next x).2)]
    [Scalar a.result] {goal : IOSpec Pair ℕ}
    {budget : Pair → ℕ} [Small budget] (h : Batched a goal budget) :
    ∃ C : ℕ, (tdWordRAM (operations (code a))).SolvableWithin (each goal)
      (fun xs => C * cost budget xs) := by
  obtain ⟨C, run⟩ := AlgoIR.solvableWithin_of_supported (operations (code a)) (code a)
    (CompilerLab.Word.supports _) (wf a) (each goal) _ _ (fun _ => by omega)
    (bounded budget) (realizes a h.single) _ (fun _ => le_rfl)
  exact ⟨C*6, by simpa only [Nat.mul_assoc] using run⟩

end Registers.Batch
end Engine

import Engine.Lift
import MachineKit.Derive

/-! The backend registers one proof rule. Source clients can use the same command
as the expression and store compilers. LLM-generated, unreviewed. -/
open Formalgo Formalgo.Lib.IR
namespace Engine

structure Source where
  code : Prog
  formed : code.wf

def block (s : Stmt) (ok : plain s) : Source := ⟨program s, formed ok⟩

variable {I O : Type*} [Code I ℕ] [Code O ℕ]
def Source.Solves (src : Source) (goal : IOSpec I O) (budget : I → ℕ) :=
  ∃ degree, Correct src.code goal budget degree

variable [∀ w, Code I (BitVec w)] [∀ w, Code O (BitVec w)] [WordCodeCompat I] [WordCodeCompat O]

@[machine_lift] theorem Source.compile {src : Source} {goal : IOSpec I O} {budget : I → ℕ}
    (proof : src.Solves goal budget) :
    ∃ C : ℕ, (tdWordRAM (operations src.code)).SolvableWithin goal (fun x => C * budget x) := by
  obtain ⟨_, ok⟩ := proof
  exact lift ok src.formed

end Engine

namespace Engine
open Formalgo Formalgo.Lib.IR

/-- Stream programs can reason locally with just the values they read.
The absolute charge and any depth of replay are independent of the inputs. -/
theorem fixed {I O : Type*} [Code I ℕ] [Code O ℕ]
    {src : Source} {goal : IOSpec I O} {cost : ℕ}
    (f : I → O) (fuel : ℕ)
    (h : ∀ x : I, ∀ w : ℕ, 1 < w →
      (∀ i ∈ Code.encode (Value := ℕ) x, i < w) →
      execute src.code w fuel (Code.encode x) = some (Code.encode (f x), cost) ∧
      goal.valid x (f x)) :
    src.Solves goal (fun _ => cost) := by
  refine ⟨cost + 1, fun x => ?_⟩
  let cap := (inputMetric x + 2) ^ (cost + 1)
  have h₁ : inputMetric x + 2 ≤ cap := Nat.le_self_pow (by omega) _
  have h₂ : cost ≤ cap := by
    have := Nat.lt_two_pow_self (n := cost)
    have hh := Nat.pow_le_pow_left (Nat.le_add_left 2 (inputMetric x)) cost
    have hle : (inputMetric x + 2)^cost ≤ cap :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    omega
  obtain ⟨run, ok⟩ := h x cap (by omega) (fun _ hi =>
    (le_inputMetric x hi).trans_lt (by omega))
  exact ⟨_, cost, fuel, run, le_min le_rfl h₂, ok⟩

end Engine

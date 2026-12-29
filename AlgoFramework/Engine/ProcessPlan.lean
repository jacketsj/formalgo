import Engine.Chance
import Engine.Algorithm

/-! Execution plans for deterministic processes supplied with a list of draws. -/

namespace Engine.Stochastic.Process

variable {Ω C : Type}

/-- Run a process by folding its absorbing transition over the supplied draws. -/
def plan (p : Process Ω C) (c : C) : Algorithm (fun xs => p.run xs c) :=
  (Algorithm.fold p.transition c).congr (fun xs => (p.run_fold xs c).symm)

/-- The fold charges one transition per supplied draw and constant setup and return work. -/
@[simp] theorem plan_cost (p : Process Ω C) (c : C) (xs : List Ω) :
    (p.plan c).cost xs = xs.length + 3 := by
  change 1 + (xs.length + 1 + 1) = xs.length + 3
  omega

end Engine.Stochastic.Process

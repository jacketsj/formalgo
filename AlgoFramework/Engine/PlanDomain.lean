import Engine.Algorithm
import Engine.Domain

/-! Transfer mathematical correctness to an execution plan formulated on
the encoded input, without changing the plan's work budget. -/

namespace Engine.Algorithm
variable {A X B : Type} {f : A → B} {g : X → B} {spec : A → B → Prop}

/-- A plan for the represented function solves the original specification
on domain encodings, using the plan's own input-dependent work. -/
theorem solvesOn (plan : Algorithm g) (d : Domain A X) (h : ∀ x, spec x (f x))
    (eq : ∀ x, f (d.decode x) = g x) : plan.kernel.SolvesOn d spec plan.cost :=
  Kernel.Solves.onDecode d (plan.solves (fun x => by rw [← eq x]; exact h (d.decode x)))

end Engine.Algorithm

import Engine.FlagRetryProgram

/-!
# Allocating an initially empty result buffer

The controller can start with an empty array-valued answer.
The supplied initialization allocates the arrays explicitly, even
when the tape contains no attempt. Its fixed overhead is included
in the expansion factor.
-/

namespace Engine.FlagRetry
open MachineKit.Control SlicedRetry

variable {P A : Type} [Layout P] [Layout A] [Inhabited A]

def seed (init : Algorithm (fun x : Input P => (x, (default : A)))) :
    Algorithm (fun x : Input P => (start (A := A) x, 0)) :=
  init.map (fun y => ((y.1, y.2, 0), 0))

theorem seedExpansion (init : Algorithm (fun x : Input P => (x, (default : A))))
    {k : Nat} (h : ∀ x, init.cost x ≤ k) :
    Kernel.Expansion (Kernel.act (fun x : Input P => (start (A := A) x, 0)))
      (seed init).kernel (k + 1) := by
  constructor
  intro x y n hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨_, i, hi, rfl, hc⟩ := (seed init).correct x
  refine ⟨i, hi, hc.trans ?_⟩
  rw [Nat.mul_one]
  exact Nat.add_le_add (h x) le_rfl

def seededProgram (copy : Algorithm (fun x : P => (x, x)))
    {f : P × List Nat → A × Nat} (a : Algorithm f) (tree : InvariantProgram a.kernel)
    (b : OutputBound f) (init : Algorithm (fun x : Input P => (x, (default : A))))
    {k : Nat} (h : ∀ x, init.cost x ≤ k) : InvariantProgram (ownedPlan copy f a).kernel :=
  let enter := InvariantProgram.expand (seedExpansion init h) (.infer (seed init).kernel)
  let active := fun z : State P A => z.2 < z.1.1.2.1
  let loop := InvariantProgram.loop active (iterationBound b (ownedNextPlan copy f a).cost)
    (.expand (ownedExpansion copy f a) (ownedNextTree copy a tree))
  .thenDo (.thenDo enter loop) (.infer (Kernel.act (fun z : State P A => z.1.2)))

end Engine.FlagRetry

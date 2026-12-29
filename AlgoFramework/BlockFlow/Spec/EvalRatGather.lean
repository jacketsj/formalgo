import BlockFlow.Spec.RationalGather

/-!
# Exact evaluation of rational gathers

Independent scalar computations can be compiled to a traversal
whose output is identified pointwise. Only successful replies are
used in the conclusion.
-/

namespace BlockFlow.Spec
open Engine

-- Sketch: Compare the rational computation with an indexed array
-- of pure values via the generic gather simulation.
theorem evalRat_gather {A : Type} [Inhabited A] {n : ℕ}
    {f : Fin n → Method (OpRet ℚ) A} {a : Fin n → A}
    (h : ∀ i, evalRat (f i) = some (a i)) :
    evalRat (Method.gather f) = some a := by
  obtain ⟨z,hz,he⟩ := RatLink.gather (rep := Eq) (f := f) (g := fun i => pure (a i))
    rfl (fun i => ⟨a i, h i, rfl⟩)
  rw [eval_gather] at he
  exact hz.trans (congrArg some (funext he))

end BlockFlow.Spec

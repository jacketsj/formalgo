import BlockFlow.Impl.Runtime.Solve
import BlockFlow.Algo.SparseRefine

/-!
# A refinement using only its represented input and trial tickets

In the saddle specification the real system indexes dimensions.
Here the same dimensions are computed directly from array sizes.
No matrix, real functions, proof object or model parameters beyond
the explicit numerical input are needed by the method.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {N p q : ℕ}

variable {n m J L K : ℕ}

/-- Indexed assembly, solver and point update, with concrete dimensions. -/
def refineM (x : IpmIn V n m J L K) (eta rate cut : V) (D up down bis it : ℕ)
    (gs : List (Fin it → Fin D × Fin D)) :
    Method (OpRet V) (Option (IpmPoint V n m J)) := do
  let d ← Build.data x
  let o ← solve d.1 d.2 x.h eta rate cut D up down bis it gs
  match o with
  | none => pure none
  | some (r, v) =>
    let pt ← Point.update x r v
    pure (some pt)

-- Sketch: Substitute solver equality. The remaining transports
-- disappear after identifying the three dimensions.
theorem refine_eq (S : SaddleSystem)
    (hN : m + (m + J) = S.N) (hp : L + J = S.p) (hq : m + (m + K) = S.q)
    (x : IpmIn V n m J L K) (eta rate cut : V) (D up down bis it : ℕ)
    (gs : List (Fin it → Fin D × Fin D)) :
    sparseRefine S hN hp hq x eta rate cut D up down bis it gs =
      refineM x eta rate cut D up down bis it gs := by
  cases S
  simp only at hN hp hq
  subst_vars
  simp only [sparseRefine, solve_eq, refineM]
  congr 1
  funext d
  congr 1
  funext o
  cases o <;> rfl

end BlockFlow.Impl.Runtime

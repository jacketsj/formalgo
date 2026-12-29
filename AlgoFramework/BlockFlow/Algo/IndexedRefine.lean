import BlockFlow.Algo.Refine
import BlockFlow.Impl.Point.Update

/-!
# Refinement with the indexed price update

D20. Share the builder and retry logic with the original method,
but use indexed boundary and price tables after a passing solve.
-/

namespace BlockFlow.Algo

open Engine BlockFlow.Impl BlockFlow.Spec BlockFlow.Rbcd

variable {V : Type} [Inhabited V] {n m J L K : ℕ} (S : SaddleSystem)
  (hN : m + (m + J) = S.N) (hp : L + J = S.p) (hq : m + (m + K) = S.q)
  (x : IpmIn V n m J L K) (η B' Bcut : V) (D nUp nDown nBis Kt : ℕ)
  (gs : List (Fin Kt → Fin D × Fin D))

/-- One refinement with the sparse reconstruction schedule. -/
def indexedRefine : Method (OpRet V) (Option (IpmPoint V n m J)) := do
  let out ← buildDataM x
  let d : SysData V S.N S.p S.q := hN ▸ hp ▸ hq ▸ out.1
  let cf : FCoefs V S.N := hN ▸ out.2
  let o ← solveM S d cf x.h η B' Bcut D nUp nDown nBis Kt gs
  match o with
  | none => pure none
  | some (r, v) => do
      let pt ← Point.update x (hN.symm ▸ r) (hp.symm ▸ v)
      pure (some pt)

-- Sketch: Failure skips the update. For success use the service-level
-- equality at the actual solver output.
theorem indexedRefine_eq :
    indexedRefine S hN hp hq x η B' Bcut D nUp nDown nBis Kt gs =
      refineStepM S hN hp hq x η B' Bcut D nUp nDown nBis Kt gs := by
  simp only [indexedRefine, refineStepM, Point.update_eq]
  rfl

end BlockFlow.Algo

import BlockFlow.Algo.IndexedRefine
import BlockFlow.Impl.Build.Data

/-!
# Refinement with indexed assembly and reconstruction

Both data transformations now use indexed rows. Solver trial tapes
and accept/retry logic remain those of the reference driver.
-/

namespace BlockFlow.Algo

open Engine BlockFlow.Impl BlockFlow.Spec BlockFlow.Rbcd

variable {V : Type} [Inhabited V] {n m J L K : ℕ} (S : SaddleSystem)
  (hN : m + (m + J) = S.N) (hp : L + J = S.p) (hq : m + (m + K) = S.q)
  (x : IpmIn V n m J L K) (η B' Bcut : V) (D nUp nDown nBis Kt : ℕ)
  (gs : List (Fin Kt → Fin D × Fin D))

/-- Indexed assembly, solver attempts and indexed price updates. -/
def sparseRefine : Method (OpRet V) (Option (IpmPoint V n m J)) := do
  let out ← Build.data x
  let d : SysData V S.N S.p S.q := hN ▸ hp ▸ hq ▸ out.1
  let cf : FCoefs V S.N := hN ▸ out.2
  let o ← solveM S d cf x.h η B' Bcut D nUp nDown nBis Kt gs
  match o with
  | none => pure none
  | some (r, v) => do
      let pt ← Point.update x (hN.symm ▸ r) (hp.symm ▸ v)
      pure (some pt)

-- Sketch: First substitute the exact builder simulation. The existing
-- indexed update theorem then recovers the entire reference method.
theorem sparseRefine_eq :
    sparseRefine S hN hp hq x η B' Bcut D nUp nDown nBis Kt gs =
      refineStepM S hN hp hq x η B' Bcut D nUp nDown nBis Kt gs := by
  rw [← indexedRefine_eq]
  simp only [sparseRefine, indexedRefine, Build.data_eq]
  rfl

end BlockFlow.Algo

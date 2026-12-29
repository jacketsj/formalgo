import BlockFlow.Impl.Build.Finish
import BlockFlow.Impl.Build.Sweeps

/-!
# Indexed construction of all refinement data

Every scalar request is exactly the one issued by the original
builder. Intermediate arrays, cut membership and sparse entries
use indexed storage. Final sparse rows support direct lookup.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Build the sparse solver tables and coefficient arrays. -/
def data : Method (OpRet V) (SysData V (m + (m + J)) (L + J) (m + (m + K)) ×
    FCoefs V (m + (m + J))) := do
  let zero ← l3a_const 0
  let one ← l3a_const 1
  let negOne ← l3a_const (-1)
  let four ← l3a_const 4
  let quarter ← l3a_const (1 / 4)
  let denom ← l3a_mul x.alpha x.h
  let resBal ← gather (l3a_resBalVertex x zero) zero
  let resCap ← gather (l3a_resCap x) zero
  let resLoad ← gather (l3a_resLoadVertex x zero) zero
  let coefs ← gather (l3a_coefAt x one denom) (zero, zero, zero)
  let sums ← gather (fun c => l3a_f0Coord (coefs c).1 (coefs c).2.1 (coefs c).2.2) zero
  let f0 ← blocks (l3a_blockOfCoord x) sums (List.finRange (m + (m + J)))
    (Vector.replicate (m + (m + K)) zero)
  let s ← sweeps x zero four quarter resBal resCap resLoad
  finish x zero negOne coefs f0 s

-- Sketch: Substitute the three-sweep simulation into the final readout,
-- recovering the logical tables only after all their writes.
theorem sweeps_finish (zero four quarter negOne : V)
    (resBal : Fin n → V) (resCap : Fin m → V) (resLoad : Fin J → V)
    (coefs : Fin (m + (m + J)) → V × V × V) (f0 : Fin (m + (m + K)) → V) :
    (sweeps x zero four quarter resBal resCap resLoad >>= finish x zero negOne coefs f0) =
    (logicalSweeps x zero four quarter resBal resCap resLoad >>=
      reference x zero negOne coefs f0) :=
  (sweeps_eq x zero four quarter resBal resCap resLoad).finish
    (finish_eq x zero negOne coefs f0)

-- Sketch: Recover the original gathers and block sums. Reassociate
-- only the three sweeps. This works before linking a scalar provider
-- and requires no representation hypothesis.
theorem data_eq [Inhabited V] : data x = buildDataM x := by
  have hr (n : ℕ) (v : V) : Method.readVector (Vector.replicate n v) = fun _ => v := by
    funext i
    simp [Method.readVector]
  simp only [data, gather_eq, blocks_eq, hr, sweeps_finish, logicalSweeps, bind_assoc,
    buildDataM, l3a_buildDataM]
  rfl

end BlockFlow.Impl.Build

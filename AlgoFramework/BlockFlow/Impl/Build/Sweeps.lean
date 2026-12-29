import BlockFlow.Impl.Build.Cuts
import BlockFlow.Impl.Build.Loads

/-!
# Complete sparse matrix sweeps

The cut columns, flow-to-load entries, and singleton load entries
all extend the same pair of indexed tables. The column values use
one shared array across both sweeps that produce them.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

variable (zero four quarter : V) (resBal : Fin n → V) (resCap : Fin m → V)
  (resLoad : Fin J → V)

def sweeps : Method (OpRet V) (State V m J L K) := do
  let s ← cuts x resBal resCap zero (List.finRange L) (Vector.replicate (n + m) false)
    (Tables.empty, Vector.replicate (L + J) zero)
  let a ← (List.finRange m).foldlM (flowLoad x zero four) s.1
  (List.finRange J).foldlM (load x four quarter resLoad) (a, s.2)

def logicalSweeps := do
  let s ← l3a_cutLoop x resBal resCap zero (List.finRange L)
    (fun _ => []) (fun _ => []) (fun _ => zero)
  let a ← l3a_flowLoadLoop x zero four (List.finRange m) s.1 s.2.1
  l3a_loadLoop x four quarter resLoad (List.finRange J) a.1 a.2 s.2.2

-- Sketch: Initially the two bucket tables are empty and the scalar
-- vector is constant. Compose the three observations in sequence.
theorem sweeps_eq :
    Method.Exposes observe (sweeps x zero four quarter resBal resCap resLoad)
      (logicalSweeps x zero four quarter resBal resCap resLoad) := by
  let init : State V m J L K := (Tables.empty, Vector.replicate (L + J) zero)
  have hi : observe init = ((fun _ => []), (fun _ => []), (fun _ => zero)) := by
    simp only [init, observe, Tables.empty, Tables.view, Buckets.forward_empty]
    congr 1
    congr 1
    funext i
    simp [Method.readVector]
  have hc := cuts_eq x resBal resCap zero (List.finRange L) init
  rw [hi] at hc
  unfold sweeps logicalSweeps
  refine hc.bind ?_
  intro s
  refine (flowLoads_eq x zero four s.1 (List.finRange m)).bind ?_
  intro a
  exact loads_eq x four quarter resLoad (a, s.2) (List.finRange J)

end BlockFlow.Impl.Build

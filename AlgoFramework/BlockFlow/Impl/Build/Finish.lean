import BlockFlow.Impl.Build.Output
import BlockFlow.Impl.Build.Gather
import Engine.Library.SortRows

/-!
# Closing sparse tables and constructing prefix sums

The column values are ordered by one stable counting sort over all
block indices. Equal keys keep their input order. Prefix sums issue
the original scalar requests even on repeated entries.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

variable (zero negOne : V) (coefs : Fin (m + (m + J)) → V × V × V)
    (f0 : Fin (m + (m + K)) → V)

/-- Forget the dependent length proof at the immediate return site. -/
def prefixList (xs : List V) : Method (OpRet V) (List V) := do
  let p ← l3a_prefixLoopM zero xs
  pure p.val

/-- Observation used in the proof after the final sweep. -/
def reference (r : (Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
    (Fin (L + J) → List (Fin (m + (m + K)) × V)) × (Fin (L + J) → V)) :
    Method (OpRet V) (SysData V (m + (m + J)) (L + J) (m + (m + K)) ×
      FCoefs V (m + (m + J))) := do
  let sorted := fun j => (r.2.1 j).mergeSort (fun a b => a.1 ≤ b.1)
  let pre ← l3a_buildFinArray
    (fun j => prefixList zero ((sorted j).map Prod.snd))
    (fun _ => []) (List.finRange (L + J))
  let lo ← l3a_div negOne x.h
  pure (l3a_mkOut x zero lo coefs f0 r.2.2 r.1 sorted pre)

def finish (s : State V m J L K) :
    Method (OpRet V) (SysData V (m + (m + J)) (L + J) (m + (m + K)) ×
      FCoefs V (m + (m + J))) := do
  let rows := Buckets.close s.1.rows
  let cols := Buckets.close s.1.cols
  let sorted := Buckets.sortRows Prod.fst (Method.readVector cols)
  let pre ← gather (fun j => prefixList zero ((Buckets.row sorted j).map Prod.snd)) []
  let lo ← l3a_div negOne x.h
  pure (output x zero lo coefs f0 (Method.readVector s.2)
    (IndexRows.pack (Method.readVector rows)) (IndexRows.pack (Buckets.row sorted))
    (IndexRows.pack pre))

-- Sketch: Closing restores creation order. Each counting-sort row has
-- exactly the reference stable order, hence the same scalar prefix sums.
theorem finish_eq (s : State V m J L K) :
    finish x zero negOne coefs f0 s = reference x zero negOne coefs f0 (observe s) := by
  have h (a : Fin (L + J) → List (Fin (m + (m + K)) × V)) :
      Buckets.row (Buckets.sortRows Prod.fst a) =
        fun i => (a i).mergeSort (fun x y => x.1 ≤ y.1) := by
    funext i
    exact Buckets.sortRows_eq Prod.fst a i
  simp only [finish, reference, h, Buckets.close_read, gather_eq, pack_eq, observe, Tables.view]

end BlockFlow.Impl.Build

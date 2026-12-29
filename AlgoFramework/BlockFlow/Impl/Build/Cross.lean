import BlockFlow.Impl.Build.Tables

/-!
# Inserting crossing half-edges

For either orientation, divide the coordinate by the signed width
and store the same magnitude in both lookup directions.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

def crossFlow (k : Fin L) (denom : V) (s : Entries V m J L K)
    (e : Fin m) : Method (OpRet V) (Entries V m J L K) := do
  let v ← l3a_div (x.flow e) denom
  let a ← l3a_abs v
  pure (s.push (l3a_cFlow e) (l3a_pCut k) (l3a_bFlow e) v a)

-- Sketch: The division and absolute value are identical. Observe the
-- two cons operations as appends in creation order.
theorem crossFlow_eq (k : Fin L) (denom : V) (s : Entries V m J L K) (e : Fin m) :
    Method.Exposes Tables.view (crossFlow x k denom s e)
      (l3a_crossFlowUpdate x k denom s.view.1 s.view.2 e) := by
  unfold crossFlow l3a_crossFlowUpdate
  apply Method.Exposes.same
  intro v
  apply Method.Exposes.same
  intro a
  exact Method.Exposes.ret (s.view_push _ _ _ _ _)

def crossSlack (k : Fin L) (denom : V) (s : Entries V m J L K)
    (e : Fin m) : Method (OpRet V) (Entries V m J L K) := do
  let v ← l3a_div (x.slack e) denom
  let a ← l3a_abs v
  pure (s.push (l3a_cSlack e) (l3a_pCut k) (l3a_bSlack e) v a)

-- Sketch: The division and absolute value are identical. Observe the
-- two cons operations as appends in creation order.
theorem crossSlack_eq (k : Fin L) (denom : V) (s : Entries V m J L K) (e : Fin m) :
    Method.Exposes Tables.view (crossSlack x k denom s e)
      (l3a_crossSlackUpdate x k denom s.view.1 s.view.2 e) := by
  unfold crossSlack l3a_crossSlackUpdate
  apply Method.Exposes.same
  intro v
  apply Method.Exposes.same
  intro a
  exact Method.Exposes.ret (s.view_push _ _ _ _ _)

end BlockFlow.Impl.Build

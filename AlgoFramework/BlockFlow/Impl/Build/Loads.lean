import BlockFlow.Impl.Build.Tables

/-!
# Appending the flow and load columns

The final two sweeps extend the same open tables as the cuts.
Write each g entry once, at the column assigned to its group.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

def flowLoad (zero four : V) (s : Entries V m J L K) (e : Fin m) :
    Method (OpRet V) (Entries V m J L K) := do
  let den ← l3a_mul four (x.load (x.group e))
  let p ← l3a_mul (x.flow e) (x.coeff e)
  let q ← l3a_div p den
  let v ← l3a_sub zero q
  let a ← l3a_abs v
  pure (s.push (l3a_cFlow e) (l3a_pLoad (x.group e)) (l3a_bFlow e) v a)

-- Sketch: Share the five scalar requests and observe the two inserts.
theorem flowLoad_eq (zero four : V) (s : Entries V m J L K) (e : Fin m) :
    Method.Exposes Tables.view (flowLoad x zero four s e)
      (l3a_flowLoadEntry x zero four s.view.1 s.view.2 e) := by
  unfold flowLoad l3a_flowLoadEntry
  repeat' (apply Method.Exposes.same; intro)
  exact Method.Exposes.ret (s.view_push _ _ _ _ _)

-- Sketch: Observation commutes with each step in input order.
theorem flowLoads_eq (zero four : V) (s : Entries V m J L K) (es : List (Fin m)) :
    Method.Exposes Tables.view (es.foldlM (flowLoad x zero four) s)
      (l3a_flowLoadLoop x zero four es s.view.1 s.view.2) := by
  induction es generalizing s with
  | nil => exact Method.Exposes.ret rfl
  | cons e es ih =>
    rw [List.foldlM_cons, l3a_flowLoadLoop]
    exact (flowLoad_eq x zero four s e).bind ih

def load (four quarter : V) (resLoad : Fin J → V)
    (s : State V m J L K) (j : Fin J) : Method (OpRet V) (State V m J L K) := do
  let a ← l3a_abs quarter
  let col := l3a_pLoad (L := L) j
  let t := s.1.push (l3a_cLoad j) col (l3a_bLoad (x.blockOf j)) quarter a
  let den ← l3a_mul four (x.load j)
  let q ← l3a_div (resLoad j) den
  let g ← l3a_div q x.h
  pure (t, s.2.set col.val g)

-- Sketch: The last update sets only the selected load column.
theorem load_eq (four quarter : V) (resLoad : Fin J → V) (s : State V m J L K) (j : Fin J) :
    Method.Exposes observe (load x four quarter resLoad s j)
      (l3a_loadEntry x four quarter resLoad (observe s).1 (observe s).2.1 (observe s).2.2 j) := by
  unfold load l3a_loadEntry
  repeat' (apply Method.Exposes.same; intro)
  apply Method.Exposes.ret
  simp only [observe, Tables.view_push, Method.readVector_set]

-- Sketch: Advance both physical tables and the scalar vector together.
theorem loads_eq (four quarter : V) (resLoad : Fin J → V) (s : State V m J L K)
    (js : List (Fin J)) :
    Method.Exposes observe (js.foldlM (load x four quarter resLoad) s)
      (l3a_loadLoop x four quarter resLoad js (observe s).1 (observe s).2.1 (observe s).2.2) := by
  induction js generalizing s with
  | nil => exact Method.Exposes.ret rfl
  | cons j js ih =>
    rw [List.foldlM_cons, l3a_loadLoop]
    exact (load_eq x four quarter resLoad s j).bind ih

end BlockFlow.Impl.Build

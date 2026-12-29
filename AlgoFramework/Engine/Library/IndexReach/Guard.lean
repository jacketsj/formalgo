import Engine.Library.IndexReach.Plan

/-!
# Compiling reachability with propositional enable tests

Keep comparisons in the target's proposition language when the
enable test comes from arithmetic. A caller supplies pointwise
agreement with the Boolean predicate of the verified traversal.
-/

namespace Engine.Library.IndexReach.Network

variable {X : Type} (g : X → Network) (live : X → Nat → Prop)
  [∀ x i, Decidable (live x i)]

/-- One traversal iteration with a direct arithmetic guard. -/
def guarded (p : X × Links) (z : State) (_ : Nat) : State :=
  let k := z.2.2 - 1
  let h := z.2.1.getD k 0
  if z.2.2 = 0 then z
  else if h = 0 then (z.1, z.2.1, k)
  else
    let i := h - 1
    let v := (g p.1).dest i
    let stack := z.2.1.set k (p.2.2.getD i 0)
    if live p.1 i ∧ z.1.getD v 0 = 0 then
      (z.1.set v 1, stack.set z.2.2 (p.2.1.getD v 0), z.2.2 + 1)
    else (z.1, stack, z.2.2)

variable (agree : ∀ x i, live x i ↔ (g x).use i = true)

include agree in
-- Sketch: Simplify the Boolean conjunction and replace the enable test.
theorem guarded_eq (p : X × Links) (z : State) (i : Nat) :
    guarded g live p z i = (g p.1).advance p.2 z := by
  simp only [guarded, advance, Bool.and_eq_true, beq_iff_eq, agree]

include agree in
/-- Paired range fold, with the same state and result as explorePlan. -/
def guardedPlan : Algorithm (fun x => (x, (g x).explore)) :=
  let loop := Algorithm.rangeFoldKeeping (guarded g live)
  ((((buildPlan g).thenDo (seedPlan g)).thenDo loop).map
    (fun z => (z.1.1, z.2.1))).congr (fun x => by
      have he (p : X × Links) (s : State) (k : Nat) :
          (List.range k).foldl (guarded g live p) s = ((g p.1).advance p.2)^[k] s := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply',
            List.foldl_cons, List.foldl_nil, guarded_eq g live agree]
      simp only [he]
      rfl)

-- Sketch: Only the pointwise guard changed. The same loop and
-- allocation charges apply definitionally.
theorem guardedPlan_cost (x : X) :
    (guardedPlan g live agree).cost x = 5 * (g x).n + 6 * (g x).m + 16 :=
  explorePlan_cost g x

end Engine.Library.IndexReach.Network

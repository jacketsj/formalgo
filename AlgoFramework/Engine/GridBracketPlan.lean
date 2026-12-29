import Engine.GridBracket
import Engine.Tabulate
import Engine.IterationPlan

/-! A reusable bounded grid search with a certified acceptance subroutine.
The immutable parameter is retained across midpoint tests. The price of a
call may be bounded using that parameter alone, avoiding an asymptotic
expression that evaluates all intermediate brackets. -/

namespace Engine.GridBracket

variable {X : Type}

/-- Evaluate the midpoint test once and select the corresponding pair
of endpoints. The previous bracket is retained only as two scalar words. -/
def stepPlan (test : X → Nat → Bool)
    (eval : Algorithm (fun z : X × Nat => test z.1 z.2)) :
    Algorithm (fun z : X × Interval => step (test z.1) z.2) :=
  ((eval.first Interval).prepare (fun z : X × Interval => ((z.1, mid z.2), z.2))).map
    (fun y => if y.1 then (y.2.1, mid y.2) else (mid y.2, y.2.2))

private theorem fold_iterate (f : Interval → Interval) (n : Nat) (s : Interval) :
    (List.range n).foldl (fun t _ => f t) s = f^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Function.iterate_succ_apply', ih]

/-- Execute a bounded search with a subroutine whose fee is independent
of the current bracket. Every nested test and loop overhead is priced. -/
def searchPlan (test : X → Nat → Bool) (hi n fee : X → Nat)
    (eval : Algorithm (fun z : X × Nat => test z.1 z.2))
    (hfee : ∀ z, eval.cost z ≤ fee z.1) :
    Algorithm (fun x => search (test x) (hi x) (n x)) := by
  let update (x : X) (s : Interval) (_ : Nat) := step (test x) s
  let inner := (stepPlan test eval).prepare (fun z : X × Interval × Nat => (z.1,z.2.1))
  let loop := Algorithm.rangeCallsBounded n update inner (fun x _ => fee x + 3) (by
    intro z
    have h := hfee (z.1, mid z.2.1)
    change eval.cost (z.1, mid z.2.1) ≤ fee z.1 at h
    change 1 + (1 + eval.cost (z.1,mid z.2.1) + 1) ≤ fee z.1 + 3
    omega)
  let iteratePlan : Algorithm (fun x => (iterate (test x) (n x) 0 (hi x)).2) :=
    ((loop.prepare (fun x => (x,0,hi x))).map (fun y => y.2.2)).congr (fun x => by
      simp only [update, iterate, fold_iterate])
  let tail := Algorithm.branch (fun y : Bool × X => y.1 = true)
    (Algorithm.act (fun _ => 0)) (iteratePlan.prepare Prod.snd)
  let init := (eval.first X).prepare (fun x => ((x,0),x))
  let plan : Algorithm (fun x => search (test x) (hi x) (n x)) :=
    (init.thenDo tail).congr (fun _ => rfl)
  exact plan.bound (fun x => (n x + 1) * (fee x + 6) + 5) (by
    intro x
    change 1 + eval.cost (x,0) +
      (1 + max 1 (1 + (1 +
        (((List.range (n x)).map (fun _ => fee x + 3 + 3)).sum + 3) + 1))) ≤ _
    rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul, Nat.cast_id,
      Nat.add_mul]
    have h := hfee (x,0)
    change eval.cost (x,0) ≤ fee x at h
    have hm : 1 ≤ 1 + (1 + (n x * (fee x + 3 + 3) + 3) + 1) := by omega
    rw [max_eq_right hm, show fee x + 3 + 3 = fee x + 6 by omega]
    omega)

end Engine.GridBracket

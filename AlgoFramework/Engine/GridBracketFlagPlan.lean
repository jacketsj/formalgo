import Engine.GridBracketPlan

/-!
# Bisection with word-valued acceptance flags

The mathematical search still uses a Boolean test. Its execution
plan receives a proved natural flag, zero for rejection and one
for acceptance. This gives enclosing array-valued state a uniform
natural-word layout, without exposing a `Bool` payload.
-/

namespace Engine.GridBracket

def testFlag (x : Bool) : Nat := if x then 1 else 0

variable {X : Type}

def stepFlagPlan (test : X → Nat → Bool)
    (eval : Algorithm (fun z : X × Nat => testFlag (test z.1 z.2))) :
    Algorithm (fun z : X × Interval => step (test z.1) z.2) :=
  (((eval.first Interval).prepare (fun z : X × Interval => ((z.1,mid z.2),z.2))).map
    (fun y => if 0 < y.1 then (y.2.1,mid y.2) else (mid y.2,y.2.2))).congr
      (fun z => by
        change (if 0 < testFlag (test z.1 (mid z.2)) then (z.2.1,mid z.2)
          else (mid z.2,z.2.2)) = _
        unfold step testFlag
        cases h : test z.1 (mid z.2) <;> simp [h])

private theorem fold_iterate (f : Interval → Interval) (n : Nat) (s : Interval) :
    (List.range n).foldl (fun t _ => f t) s = f^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Function.iterate_succ_apply',ih]

/-- Same bounded search and same per-call charge, using a natural
flag for the test result at each midpoint and at the lower endpoint. -/
def searchFlagPlan (test : X → Nat → Bool) (hi n fee : X → Nat)
    (eval : Algorithm (fun z : X × Nat => testFlag (test z.1 z.2)))
    (hfee : ∀ z, eval.cost z ≤ fee z.1) :
    Algorithm (fun x => search (test x) (hi x) (n x)) := by
  let update (x : X) (s : Interval) (_ : Nat) := step (test x) s
  let inner := (stepFlagPlan test eval).prepare (fun z : X × Interval × Nat => (z.1,z.2.1))
  let loop := Algorithm.rangeCallsBounded n update inner (fun x _ => fee x+3) (by
    intro z
    have h := hfee (z.1,mid z.2.1)
    change eval.cost (z.1,mid z.2.1) ≤ fee z.1 at h
    change 1+(1+eval.cost (z.1,mid z.2.1)+1) ≤ fee z.1+3
    omega)
  let iteratePlan : Algorithm (fun x => (iterate (test x) (n x) 0 (hi x)).2) :=
    ((loop.prepare (fun x => (x,0,hi x))).map (fun y => y.2.2)).congr (fun x => by
      simp only [update,iterate,fold_iterate])
  let tail := Algorithm.branch (fun y : Nat × X => 0 < y.1)
    (Algorithm.act (fun _ => 0)) (iteratePlan.prepare Prod.snd)
  let init := (eval.first X).prepare (fun x => ((x,0),x))
  let plan : Algorithm (fun x => search (test x) (hi x) (n x)) :=
    (init.thenDo tail).congr (fun x => by unfold search testFlag; cases test x 0 <;> rfl)
  exact plan.bound (fun x => (n x+1)*(fee x+6)+5) (by
    intro x
    change 1+eval.cost (x,0)+
      (1+max 1 (1+(1+
        (((List.range (n x)).map (fun _ => fee x+3+3)).sum+3)+1))) ≤ _
    rw [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id,
      Nat.add_mul]
    have h := hfee (x,0)
    change eval.cost (x,0) ≤ fee x at h
    have hm : 1 ≤ 1+(1+(n x*(fee x+3+3)+3)+1) := by omega
    rw [max_eq_right hm,show fee x+3+3=fee x+6 by omega]
    omega)

end Engine.GridBracket

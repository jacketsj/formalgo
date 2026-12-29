import Engine.CallRange
import Engine.PlanAllocation

/-!
# Bounded retries over adjacent slices

Each call receives a fresh slice of the common word tape. A successful
output is preserved without another call. The work bound reserves
one full attempt per index, independent of which attempts succeed.
-/

namespace Engine.SlicedRetry

abbrev Input (P : Type) := P × Nat × Nat × List Nat

variable {P A : Type}

def read (x : Input P) (i j : Nat) := x.2.2.2.getD (j + x.2.2.1 * i) 0

def slice (x : Input P) (i : Nat) :=
  (List.range x.2.2.1).map (read x i)

def argument (x : Input P) (i : Nat) : P × List Nat := (x.1, slice x i)

variable (f : P × List Nat → A × Bool)

def step (x : Input P) (s : A × Bool) (i : Nat) :=
  if s.2 = true then s else f (argument x i)

def run [Inhabited A] (x : Input P) :=
  (List.range x.2.1).foldl (step f x) (default, false)

def argumentPlan : Algorithm (fun y : Input P × Nat => argument y.1 y.2) :=
  let fill := Algorithm.tabulateAction (fun y : (Nat × List Nat) × Nat => y.1.1)
    (fun y j => y.1.2.getD (j + y.1.1 * y.2) 0)
  (fill.second P).prepare (fun y : Input P × Nat => (y.1.1, y.1.2.2, y.2))

variable (a : Algorithm f)

def stepPlan : Algorithm (fun z : Input P × (A × Bool) × Nat => step f z.1 z.2.1 z.2.2) :=
  Algorithm.branch (fun z : Input P × (A × Bool) × Nat => z.2.1.2 = true)
    (Algorithm.act (fun z : Input P × (A × Bool) × Nat => z.2.1))
    ((argumentPlan.thenDo a).prepare (fun z : Input P × (A × Bool) × Nat => (z.1, z.2.2)))

def fee (x : Input P) (i : Nat) := 3 * x.2.2.1 + 8 + a.cost (argument x i)

theorem step_cost (z : Input P × (A × Bool) × Nat) :
    (stepPlan f a).cost z ≤ fee f a z.1 z.2.2 := by
  change 1 + max 1 (1 + (1 + (z.1.2.2.1 + 1 + (2 * z.1.2.2.1 + 3) + 1) +
    a.cost (argument z.1 z.2.2))) ≤ _
  unfold fee
  omega

def work (x : Input P) :=
  1 + (((List.range x.2.1).map (fun i => fee f a x i + 3)).sum + 3) + 1

def plan [Inhabited A] : Algorithm (run f) :=
  let loop := Algorithm.rangeCallsBounded (fun x : Input P => x.2.1)
    (step f) (stepPlan f a) (fee f a) (step_cost f a)
  (loop.prepare (fun x => (x, default, false))).map Prod.snd

theorem solves [Inhabited A] :
    (plan f a).kernel.Solves (fun x y => y = run f x) (work f a) :=
  (plan f a).correct

end Engine.SlicedRetry

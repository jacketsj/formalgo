import Applications.DirectedPaths
import Engine.Deploy

namespace Itinerary
open Engine DirectedPaths

variable {n : Nat}
abbrev Edge (n : Nat) := Fin n × Nat

def constraint (a b : Fin n) (hops budget : Nat) (toll : Edge n → Nat) :=
  (((Constraint.any (fun e : Edge n => decide (e.1 = a))).both
    (Constraint.any (fun e : Edge n => decide (e.1 = b)))).both
    (Constraint.atMost (fun _ : Edge n => 1) hops)).both
    (Constraint.atMost toll budget)

def answer {J : Type} (g : Graph n) (start a b : Fin n) (hops budget : Nat)
    (toll : Edge n → Nat) (groups : J → List (Fin n)) :=
  ((realizes g start).filter (constraint a b hops budget toll)).group groups

def heapBound (g : Graph n) (start a b : Fin n) (hops budget : Nat)
    (toll : Edge n → Nat) :=
  (realizes g start).filter_spec (constraint a b hops budget toll)

theorem agreement {J : Type} (g : Graph n) (start a b : Fin n) (hops budget : Nat)
    (toll : Edge n → Nat) (groups : J → List (Fin n)) :
    (answer g start a b hops budget toll groups).get =
    (((realizes g start).filterWith (constraint a b hops budget toll)
      Dictionary.functional (.list _)).group groups).get :=
  Answer.agree _ _

private def testGraph : Graph 3 := fun u =>
  if u = 0 then [(2, 1), (1, 2)] else if u = 1 then [(2, 2)] else []

#guard (answer testGraph 0 1 2 2 10 (fun _ => 0) (fun _ : Unit => [2])).get () == some 4

end Itinerary

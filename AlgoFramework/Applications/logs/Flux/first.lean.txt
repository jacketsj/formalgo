import Engine.Incremental

namespace Flux
open Engine

variable {I V G : Type} [DecidableEq I] [DecidableEq V] [AddCommGroup G]

structure Edge (V G : Type) where
  source : V
  target : V
  flow : G

def view : Aggregate (Edge V G) V G where
  contribution e v := (if v = e.target then e.flow else 0) -
    (if v = e.source then e.flow else 0)
  emit e := [(e.target, e.flow), (e.source, -e.flow)]
  local_eq := by
    intro e v
    simp only [Delta.total_cons, Delta.total_nil, add_zero, sub_eq_add_neg]
    split <;> split <;> simp_all

variable [Fintype I]

theorem correct (xs : List (Aggregate.Edit I (Edge V G)))
    (D : Dictionary.Implementation I (Option (Edge V G)))
    (C : Dictionary.Implementation V G) (v : V) :
    ((view.empty D C).batch xs).get v =
      ∑ i, (view (V := V) (G := G)).component
        (xs.foldl Aggregate.revise (fun _ => none) i) v := by
  exact Aggregate.Index.get_eq _ _

theorem bound (xs : List (Aggregate.Edit I (Edge V G)))
    (D : Dictionary.Implementation I (Option (Edge V G)))
    (C : Dictionary.Implementation V G) :
    ((view.empty D C).batch xs).increments ≤ 4 * xs.length := by
  have h := (view.empty D C).increments_le xs (n := 2) (by intro r; simp [view])
  simpa [Aggregate.empty, Nat.mul_comm] using h

theorem agreement (xs : List (Aggregate.Edit I (Edge V G)))
    (D D' : Dictionary.Implementation I (Option (Edge V G)))
    (C C' : Dictionary.Implementation V G) :
    ((view.empty D C).batch xs).get = ((view.empty D' C').batch xs).get :=
  Aggregate.Index.agree _ _

def exampleEdits : List (Aggregate.Edit (Fin 3) (Edge Nat Int)) :=
  [(0, some ⟨1, 1, 7⟩), (1, some ⟨1, 2, 3⟩),
   (1, some ⟨2, 1, -4⟩)]

#guard ((view.build exampleEdits).get 1 == (-4 : Int))
#guard ((view.build exampleEdits).get 2 == (4 : Int))
end Flux

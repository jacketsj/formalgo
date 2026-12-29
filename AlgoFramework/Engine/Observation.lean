import Engine.Into

/-! Observations of read-only inputs. Keep the caller's state once, even
when its cost, a later branch or the result needs a reduction of a field.
There is no materialized intermediate list and no copy of the input. -/
namespace Engine

namespace IndexView
variable {X A B : Type}

/-- Run a reduction with access to the caller and retain the caller. -/
def observe (v : IndexView X A) (seed : X → B) (step : B → A → B) :
    Algorithm (fun x => (x, (v.items x).foldl step (seed x))) :=
  ((v.precompose Prod.fst).foldInto ((Focus.root (X × B)).snd)
    (by intros; rfl) Prod.snd step).prepare (fun x => (x, seed x))

@[simp] theorem observe_cost (v : IndexView X A) (seed : X → B)
    (step : B → A → B) (x : X) :
    (v.observe seed step).cost x = 1 + (2 * v.length x + 5) := rfl

end IndexView

namespace Algorithm
variable {X A : Type} [Inhabited A]

private theorem addFold (xs : List Nat) (seed : Nat) :
    xs.foldl (· + ·) seed = seed + xs.sum := by
  induction xs generalizing seed with
  | nil => simp
  | cons a xs ih => rw [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]

/-- Compute an additive statistic of a column without consuming its rows. -/
def observeTotal (rows : X → List A) (f : X → A → Nat) :
    Algorithm (fun x => (x, ((rows x).map (f x)).sum)) :=
  ((((IndexView.ofList.precompose rows).transform f).observe (fun _ => 0)
      (· + ·))).congr fun x => by simp only [IndexView.items_transform,
        IndexView.items_precompose, IndexView.items_ofList, addFold, Nat.zero_add]

@[simp] theorem observeTotal_cost (rows : X → List A) (f : X → A → Nat) (x : X) :
    (observeTotal rows f).cost x = 1 + (2 * (rows x).length + 5) := rfl

end Algorithm
end Engine

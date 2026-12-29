import MachineKit.IndexInputs

/-! Prepending a batch can traverse its items in the appropriate order.
A reversed indexed view reads from the original storage without
constructing a reversed copy of the observed collection. -/
namespace Engine.OrderedBatch

variable {A B : Type*}

theorem prependReverse (xs : List A) (f : A → B) (rest : List B) :
    (xs.map f).reverse ++ rest = xs.foldl (fun acc x => f x :: acc) rest := by
  induction xs generalizing rest with
  | nil => rfl
  | cons a xs ih => simp [← ih, List.reverse_cons, List.append_assoc]

theorem prependMap (xs : List A) (f : A → B) (rest : List B) :
    xs.map f ++ rest = xs.reverse.foldl (fun acc x => f x :: acc) rest := by
  rw [← prependReverse xs.reverse f rest, List.map_reverse, List.reverse_reverse]

end Engine.OrderedBatch

namespace Engine.IndexView

variable {X A S : Type}

/-- Read the valid positions of an indexed view in reverse order. -/
def reverse (v : IndexView X A) : IndexView X A where
  length := v.length
  get x i := v.get x (v.length x - 1 - i)

@[simp] theorem reverse_length (v : IndexView X A) (x : X) :
    v.reverse.length x = v.length x := rfl

@[simp] theorem reverse_get (v : IndexView X A) (x : X) (i : Nat) :
    v.reverse.get x i = v.get x (v.length x - 1 - i) := rfl

theorem reverse_items (v : IndexView X A) (x : X) :
    v.reverse.items x = (v.items x).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [getElem_items, List.getElem_reverse, getElem_items, length_items, reverse_get]

/-- Only a traversal consuming the reversal is rewritten to the view.
Other uses of a reversed list retain their ordinary list semantics. -/
theorem fold_reverse_items (v : IndexView X A) (x : X) (step : S → A → S) (seed : S) :
    (v.items x).reverse.foldl step seed = (v.reverse.items x).foldl step seed := by
  rw [reverse_items]

end Engine.IndexView

attribute [source_observation] Engine.IndexView.fold_reverse_items
  Engine.IndexView.reverse_length Engine.IndexView.reverse_get
attribute [source_size] Engine.IndexView.reverse_length

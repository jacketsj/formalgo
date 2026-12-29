import Engine.Iterate

/-! A read-only indexed collection has an ordinary mathematical list of
items. Its traversal plan uses only the view's length and indexed reads,
retaining the collection as a fixed parameter. -/
namespace Engine

structure IndexView (X A : Type) where
  length : X → Nat
  get : X → Nat → A

namespace IndexView
variable {X Y A S : Type}

/-- The mathematical sequence observed through the view. -/
def items (v : IndexView X A) (x : X) : List A :=
  (List.range (v.length x)).map (v.get x)

@[simp] theorem length_items (v : IndexView X A) (x : X) :
    (v.items x).length = v.length x := by simp [items]

@[simp] theorem getElem_items (v : IndexView X A) (x : X) {i : Nat}
    {h : i < (v.items x).length} : (v.items x)[i]'h = v.get x i := by
  simp [items]

theorem getElem?_items (v : IndexView X A) (x : X) (i : Nat) :
    (v.items x)[i]? = if i < v.length x then some (v.get x i) else none := by
  by_cases hi : i < v.length x
  · have h : i < (v.items x).length := by simpa only [length_items] using hi
    rw [if_pos hi, List.getElem?_eq_getElem h, getElem_items]
  · rw [if_neg hi, List.getElem?_eq_none (by simpa only [length_items] using Nat.le_of_not_gt hi)]

/-- Change the input to a view without constructing its collection. -/
def precompose (v : IndexView X A) (f : Y → X) : IndexView Y A where
  length y := v.length (f y)
  get y i := v.get (f y) i

@[simp] theorem items_precompose (v : IndexView X A) (f : Y → X) (y : Y) :
    (v.precompose f).items y = v.items (f y) := rfl

/-- A list viewed by its ordinary length and total indexed lookup. -/
def ofList [Inhabited A] : IndexView (List A) A where
  length := List.length
  get xs i := (xs[i]?).getD default

@[simp] theorem items_ofList [Inhabited A] (xs : List A) :
    (ofList (A := A)).items xs = xs := by
  apply List.ext_getElem
  · rw [length_items]
    rfl
  · intro i hi hj
    rw [getElem_items]
    change (xs[i]?).getD default = xs[i]
    simp only [List.getElem?_eq_getElem hj, Option.getD_some]

/-- Observe a specified interval of the underlying view. Values outside
the original collection follow that view's total lookup operation. -/
def window (v : IndexView X A) (start len : X → Nat) : IndexView X A where
  length := len
  get x i := v.get x (start x + i)

/-- An interval inside the collection has the usual list-slice semantics. -/
theorem items_window (v : IndexView X A) (start len : X → Nat) (x : X)
    (h : start x + len x ≤ v.length x) :
    (v.window start len).items x = ((v.items x).drop (start x)).take (len x) := by
  apply List.ext_getElem
  · simp only [length_items, window, List.length_take, List.length_drop]
    omega
  · intro i hi hj
    simp only [getElem_items, window, List.getElem_take, List.getElem_drop]

/-- Fold with the original collection available to every step. The range
fold visits indices directly and never constructs `items`. -/
def foldWith (v : IndexView X A) (step : X → S → A → S) :
    Algorithm (fun x : X × S => (v.items x.1).foldl (step x.1) x.2) :=
  ((Algorithm.rangeFoldWith (fun x s i => step x s (v.get x i))).prepare
    (fun x => (v.length x.1, x))).congr (fun _ => List.foldl_map.symm)

/-- Fold a read-only collection from a supplied initial accumulator. -/
def fold (v : IndexView X A) (step : S → A → S) :
    Algorithm (fun x : X × S => (v.items x.1).foldl step x.2) :=
  v.foldWith (fun _ => step)

@[simp] theorem foldWith_cost (v : IndexView X A) (step : X → S → A → S) (x : X × S) :
    (v.foldWith step).cost x = 2 * v.length x.1 + 5 := by
  change 1 + (2 * v.length x.1 + 3 + 1) = 2 * v.length x.1 + 5
  omega

@[simp] theorem fold_cost (v : IndexView X A) (step : S → A → S) (x : X × S) :
    (v.fold step).cost x = 2 * v.length x.1 + 5 :=
  v.foldWith_cost (fun _ => step) x

end IndexView
end Engine

import Engine.AccessPlan
import Engine.Focus
import Engine.OrderedBatch

/-! A read-only view can be traversed while a destination inside the
same state is updated. The focus laws keep every other component intact,
so the traversal does not duplicate its input or its accumulator. -/
namespace Engine

namespace Focus

variable {A : Type}

/-- Discard the contents of an existing list while retaining its place
in the surrounding state. -/
def clear (_xs : List A) : List A := []

end Focus

namespace IndexView

variable {S A B : Type}

/-- Transform each read using a parameter retained in the view's
environment. This view does not allocate a mapped collection. -/
def transform (v : IndexView S A) (f : S → A → B) : IndexView S B where
  length := v.length
  get s i := f s (v.get s i)

@[simp] theorem items_transform (v : IndexView S A) (f : S → A → B) (s : S) :
    (v.transform f).items s = (v.items s).map (f s) := by
  simp only [items, transform, List.map_map]
  rfl

private theorem stable_get (v : IndexView S A) (dst : Focus S B)
    (stable : ∀ s b, v.items (dst.put s b) = v.items s)
    (s : S) (b : B) {i : Nat} (hi : i < v.length s) :
    v.get (dst.put s b) i = v.get s i := by
  have hl := congrArg List.length (stable s b)
  simp only [length_items] at hl
  have ht : i < v.length (dst.put s b) := by rwa [hl]
  have he := congrArg (fun xs : List A => xs[i]?) (stable s b)
  rw [getElem?_items, getElem?_items, if_pos ht, if_pos hi] at he
  exact Option.some.inj he

private theorem fold_into (v : IndexView S A) (dst : Focus S B)
    (stable : ∀ s b, v.items (dst.put s b) = v.items s)
    (update : B → A → B) (s : S) (seed : B) (n : Nat) (hn : n ≤ v.length s) :
    (List.range n).foldl (fun x i => dst.put x (update (dst.get x) (v.get x i))) (dst.put s seed) =
      dst.put s ((List.range n).foldl (fun b i => update b (v.get s i)) seed) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil, ih (by omega)]
    rw [dst.get_put, stable_get v dst stable s _ (by omega), dst.put_put]

/-- Fold directly into a selected component, preserving the remainder
of the state on each update. Only the length and current index are
held alongside that state. -/
def foldInto (v : IndexView S A) (dst : Focus S B)
    (stable : ∀ s b, v.items (dst.put s b) = v.items s)
    (seed : S → B) (update : B → A → B) :
    Algorithm (fun s => dst.put s ((v.items s).foldl update (seed s))) :=
  (((Algorithm.rangeFold (fun s i => dst.put s (update (dst.get s) (v.get s i)))).prepare
    (fun s => (v.length s, dst.put s (seed s)))).congr (fun s => by
      rw [fold_into v dst stable update s (seed s) (v.length s) le_rfl]
      rw [items, List.foldl_map])).bound
    (fun s => 2 * v.length s + 5) (fun s => by
      change 1 + (2 * v.length s + 3 + 1) ≤ 2 * v.length s + 5
      omega)

end IndexView

namespace Focus

variable {S A B : Type} [Inhabited A]

omit [Inhabited A] in
private theorem foldedReverse (xs : List A) (f : A → B) (acc : List B) :
    xs.foldl (fun acc a => f a :: acc) acc = (xs.map f).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih => simp [ih, List.reverse_cons, List.append_assoc]

/-- A mapping can use all state independent of its output. The
traversal never copies that environment into a new collection. -/
def mapWithInto (dst : Focus S (List B)) (src : S → List A)
    (stable : ∀ s b, src (dst.put s b) = src s) (f : S → A → B)
    (fixed : ∀ s b, f (dst.put s b) = f s) :
    Algorithm (fun s => dst.put s ((src s).map (f s))) :=
  ((((IndexView.ofList.precompose src).transform f).foldInto dst
    (fun s b => by simp only [IndexView.items_transform, IndexView.items_precompose,
      stable s b, fixed s b])
    (fun s => clear (dst.get s)) (fun acc a => acc ++ [id a]))).congr (fun s => by
      rw [IndexView.items_transform, IndexView.items_precompose, IndexView.items_ofList,
        OrderedBatch.foldAppend]
      simp [clear])

/-- Prepending the mapped values produces the reversed output in one pass. -/
def reverseMapWithInto (dst : Focus S (List B)) (src : S → List A)
    (stable : ∀ s b, src (dst.put s b) = src s) (f : S → A → B)
    (fixed : ∀ s b, f (dst.put s b) = f s) :
    Algorithm (fun s => dst.put s ((src s).map (f s)).reverse) :=
  ((((IndexView.ofList.precompose src).transform f).foldInto dst
    (fun s b => by simp only [IndexView.items_transform, IndexView.items_precompose,
      stable s b, fixed s b])
    (fun s => clear (dst.get s)) (fun acc a => id a :: acc))).congr (fun s => by
      rw [IndexView.items_transform, IndexView.items_precompose, IndexView.items_ofList,
        foldedReverse _ id]
      simp [clear])

omit [Inhabited A] in
/-- Map the items of a read-only view into independent storage.
The mapping can read any field independent of its output. -/
def mapViewInto {X : Type} (dst : Focus S (List B)) (v : IndexView X A)
    (src : S → X)
    (stable : ∀ s b, src (dst.put s b) = src s) (f : S → A → B)
    (fixed : ∀ s b, f (dst.put s b) = f s) :
    Algorithm (fun s => dst.put s ((v.items (src s)).map (f s))) :=
  ((((v.precompose src).transform f).foldInto dst
    (fun s b => by simp only [IndexView.items_transform, IndexView.items_precompose,
      stable s b, fixed s b])
    (fun s => clear (dst.get s)) (fun acc a => acc ++ [id a]))).congr (fun s => by
      rw [IndexView.items_transform, IndexView.items_precompose,
        OrderedBatch.foldAppend]
      simp [clear])

omit [Inhabited A] in
/-- Prepending the items produces the reversed output in one pass. -/
def reverseMapViewInto {X : Type} (dst : Focus S (List B)) (v : IndexView X A)
    (src : S → X)
    (stable : ∀ s b, src (dst.put s b) = src s) (f : S → A → B)
    (fixed : ∀ s b, f (dst.put s b) = f s) :
    Algorithm (fun s => dst.put s ((v.items (src s)).map (f s)).reverse) :=
  ((((v.precompose src).transform f).foldInto dst
    (fun s b => by simp only [IndexView.items_transform, IndexView.items_precompose,
      stable s b, fixed s b])
    (fun s => clear (dst.get s)) (fun acc a => id a :: acc))).congr (fun s => by
      rw [IndexView.items_transform, IndexView.items_precompose,
        foldedReverse _ id]
      simp [clear])

/-- Map and append directly into an initially cleared destination. -/
def mapInto (dst : Focus S (List B)) (src : S → List A)
    (stable : ∀ s b, src (dst.put s b) = src s) (f : A → B) :
    Algorithm (fun s => dst.put s ((src s).map f)) :=
  (((IndexView.ofList.precompose src).foldInto dst
    (fun s b => by simp only [IndexView.items_precompose, stable s b])
    (fun s => clear (dst.get s)) (fun acc a => acc ++ [f a]))).congr (fun s => by
      rw [IndexView.items_precompose, IndexView.items_ofList, OrderedBatch.foldAppend]
      rfl)

/-- Read the source from left to right and prepend directly into the
cleared destination, producing the reverse of the mapped source. -/
def reverseMapInto (dst : Focus S (List B)) (src : S → List A)
    (stable : ∀ s b, src (dst.put s b) = src s) (f : A → B) :
    Algorithm (fun s => dst.put s ((src s).map f).reverse) :=
  (((IndexView.ofList.precompose src).foldInto dst
    (fun s b => by simp only [IndexView.items_precompose, stable s b])
    (fun s => clear (dst.get s)) (fun acc a => f a :: acc))).congr (fun s => by
      rw [IndexView.items_precompose, IndexView.items_ofList, foldedReverse]
      simp [clear])

/-- Reverse from an independent source into the existing destination. -/
def reverseInto (dst : Focus S (List A)) (src : S → List A)
    (stable : ∀ s b, src (dst.put s b) = src s) :
    Algorithm (fun s => dst.put s (src s).reverse) :=
  (reverseMapInto dst src stable id).congr (fun s => by simp)

end Focus
end Engine

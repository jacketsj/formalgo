import Engine.IterationPlan
import Engine.Into

/-! Expand each element of an input list through a read-only indexed view.
The nested traversal appends directly into the shared output accumulator;
no intermediate list of expanded items is constructed. -/

namespace Engine

namespace IndexView

variable {A B : Type} [Inhabited A]

private abbrev ExpandState (A B : Type) := List A × List B × Nat

private def expandStep (v : IndexView A B) (_xs : List A) (ys : List B) (a : A) : List B :=
  (v.items a).foldl (fun acc y => acc ++ [y]) ys

private def expandView (v : IndexView A B) : IndexView (ExpandState A B) B :=
  v.precompose (fun s => (s.1[s.2.2]?).getD default)

private def expandDest : Focus (ExpandState A B) (List B) :=
  ((Focus.root (ExpandState A B)).snd).fst

private def expandInner (v : IndexView A B) :
    Algorithm (fun s : ExpandState A B => expandStep v s.1 s.2.1 ((s.1[s.2.2]?).getD default)) :=
  (((expandView v).foldInto expandDest (fun _ _ => rfl) expandDest.get
    (fun acc y => acc ++ [y])).map (fun s => s.2.1)).congr (fun _ => rfl)

private theorem expandInner_cost (v : IndexView A B) (s : ExpandState A B) :
    (expandInner v).cost s = 2 * v.length ((s.1[s.2.2]?).getD default) + 6 := rfl

omit [Inhabited A] in
private theorem expandFold_eq (v : IndexView A B) (xs : List A) (acc : List B) :
    xs.foldl (expandStep v xs) acc = acc ++ xs.flatMap v.items := by
  have aux : ∀ (ys : List A) acc, ys.foldl (expandStep v xs) acc = acc ++ ys.flatMap v.items := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih =>
      intro acc
      rw [List.foldl_cons, ih, expandStep, OrderedBatch.foldAppend]
      simp [List.flatMap_cons, List.append_assoc]
  exact aux xs acc

private def expandFold (v : IndexView A B) :
    Algorithm (fun xs : List A => xs.foldl (expandStep v xs) []) :=
  Algorithm.foldCalls id (expandStep v) (fun _ => []) (expandInner v)

private theorem expandFold_cost (v : IndexView A B) (xs : List A) :
    (expandFold v).cost xs ≤ 10 * (xs.length + (xs.map v.length).sum + 1) := by
  let fee (xs : List A) (i : Nat) := 2 * v.length ((xs[i]?).getD default) + 6
  have h := Algorithm.rangeCalls_cost_le (fun xs : List A => xs.length)
    (fun xs acc i => expandStep v xs acc ((xs[i]?).getD default)) (expandInner v)
    fee (fun s => by rw [expandInner_cost]) (xs, [])
  change 1 + (Algorithm.rangeCalls (fun xs : List A => xs.length)
    (fun xs acc i => expandStep v xs acc ((xs[i]?).getD default)) (expandInner v)).cost
      (xs, []) + 1 ≤ _
  have hmap : (List.range xs.length).map (fun i => (xs[i]?).getD default) = xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem?_eq_getElem hj]
  have hsum : ∀ ys : List A, (ys.map (fun a => 2 * v.length a + 9)).sum =
      2 * (ys.map v.length).sum + 9 * ys.length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons a ys ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  change _ ≤ ((List.range xs.length).map
    (fun i => 2 * v.length ((xs[i]?).getD default) + 9)).sum + 3 at h
  have he : (List.range xs.length).map (fun i => 2 * v.length ((xs[i]?).getD default) + 9) =
      xs.map (fun a => 2 * v.length a + 9) := by
    rw [← hmap]
    simp only [List.map_map, Function.comp_def]
    simp only [hmap]
  rw [he, hsum] at h
  omega

/-- Expand each input into its indexed items, retaining one destination
list through the entire nested traversal. -/
def expand (v : IndexView A B) : Algorithm (List.flatMap v.items) :=
  ((expandFold v).congr (fun xs => by simpa using expandFold_eq v xs [])).bound
    (fun xs => 10 * (xs.length + (xs.map v.length).sum + 1)) (expandFold_cost v)

@[simp] theorem expand_cost (v : IndexView A B) (xs : List A) :
    (v.expand).cost xs = 10 * (xs.length + (xs.map v.length).sum + 1) := rfl

end IndexView

namespace Algorithm

variable {A B : Type} [Inhabited A]

/-- Expand each input to a specified number of copies of its mapped value. -/
def flatReplicate (n : A → Nat) (f : A → B) :
    Algorithm (List.flatMap (fun a => List.replicate (n a) (f a))) :=
  (IndexView.expand ⟨n, fun a _ => f a⟩).congr (fun xs => by
    change xs.flatMap (fun a => (List.range (n a)).map (fun _ => f a)) = _
    simp [List.map_const'])

/-- Expand each input to the values of an indexed function over its range. -/
def flatRange (n : A → Nat) (f : A → Nat → B) :
    Algorithm (List.flatMap (fun a => (List.range (n a)).map (f a))) :=
  (IndexView.expand ⟨n, f⟩).congr (fun _ => rfl)

@[simp] theorem flatReplicate_cost (n : A → Nat) (f : A → B) (xs : List A) :
    (flatReplicate n f).cost xs = 10 * (xs.length + (xs.map n).sum + 1) := rfl

@[simp] theorem flatRange_cost (n : A → Nat) (f : A → Nat → B) (xs : List A) :
    (flatRange n f).cost xs = 10 * (xs.length + (xs.map n).sum + 1) := rfl

end Algorithm

end Engine

import Engine.CallRange
import Engine.Iterate

/-! Fixed-length iteration and list folds can invoke an independently
certified algorithm at every index. The call-range plan accumulates
the actual prices of those invocations. -/
namespace Engine.Algorithm

variable {X S A : Type}

private theorem fold_range_eq_iterate (f : S → S) (n : Nat) (s : S) :
    (List.range n).foldl (fun s _ => f s) s = f^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Function.iterate_succ_apply', ih]

/-- Repeat an independently certified update using a fixed input
parameter and varying accumulator. -/
def iterateCalls (length : X → Nat) (step : X → S → S) (seed : X → S)
    (inner : Algorithm (fun z : X × S × Nat => step z.1 z.2.1)) :
    Algorithm (fun x => (step x)^[length x] (seed x)) :=
  (((rangeCalls length (fun x s _ => step x s) inner).prepare (fun x => (x, seed x))).map
    Prod.snd).congr (fun x => fold_range_eq_iterate (step x) (length x) (seed x))

/-- With an autonomous transition the loop carries only the counter
and its evolving state. No copy of the initial state is required. -/
def repeatCalls (step : S → S) (inner : Algorithm step) :
    Algorithm (fun x : Nat × S => step^[x.1] x.2) :=
  ((rangeCalls id (fun _ s _ => step s) (inner.prepare fun z : Nat × S × Nat => z.2.1)).map
    Prod.snd).congr (fun x => fold_range_eq_iterate step x.1 x.2)

private theorem fold_range_lookup [Inhabited A] (xs : List A) (f : S → A → S) (s : S) :
    (List.range xs.length).foldl (fun s i => f s ((xs[i]?).getD default)) s = xs.foldl f s := by
  have h : (List.range xs.length).map (fun i => (xs[i]?).getD default) = xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hj,
        Option.getD_some]
  rw [← List.foldl_map, h]

/-- Fold the elements of a read-only indexed list, calling an algorithm
with the original input, accumulator and current index. -/
def foldCalls [Inhabited A] (values : X → List A) (step : X → S → A → S) (seed : X → S)
    (inner : Algorithm (fun z : X × S × Nat =>
      step z.1 z.2.1 (((values z.1)[z.2.2]?).getD default))) :
    Algorithm (fun x => (values x).foldl (step x) (seed x)) :=
  (((rangeCalls (fun x => (values x).length)
    (fun x s i => step x s (((values x)[i]?).getD default)) inner).prepare
      (fun x => (x, seed x))).map Prod.snd).congr
    (fun x => fold_range_lookup (values x) (step x) (seed x))

/-- Iterate with an already prepared accumulator. Only the fixed
parameter and length are retained across calls. In particular the
initial value and its later versions need not coexist. -/
def repeatWith (step : X → S → S)
    (inner : Algorithm (fun z : (Nat × X) × S × Nat => step z.1.2 z.2.1)) :
    Algorithm (fun x : (Nat × X) × S => (step x.1.2)^[x.1.1] x.2) :=
  ((rangeCalls Prod.fst (fun p s _ => step p.2 s) inner).map Prod.snd).congr
    (fun x => fold_range_eq_iterate (step x.1.2) x.1.1 x.2)

/-- Iterate an indexed call with a prepared accumulator and a fixed
environment. The loop index is also available to the body. -/
def rangeWith (step : X → S → Nat → S)
    (inner : Algorithm (fun z : (Nat × X) × S × Nat => step z.1.2 z.2.1 z.2.2)) :
    Algorithm (fun x : (Nat × X) × S => (List.range x.1.1).foldl (step x.1.2) x.2) :=
  (rangeCalls Prod.fst (fun p => step p.2) inner).map Prod.snd

/-- The input sequence and the environment may be shared by callers.
The evolving accumulator is passed to each call exactly once. -/
def traverseWith [Inhabited A] (step : X → S → A → S)
    (inner : Algorithm (fun z : (List A × X) × S × Nat =>
      step z.1.2 z.2.1 ((z.1.1[z.2.2]?).getD default))) :
    Algorithm (fun x : (List A × X) × S => x.1.1.foldl (step x.1.2) x.2) :=
  ((rangeCalls (fun p => p.1.length)
    (fun p s i => step p.2 s ((p.1[i]?).getD default)) inner).map Prod.snd).congr
    (fun x => fold_range_lookup x.1.1 (step x.1.2) x.2)

end Engine.Algorithm

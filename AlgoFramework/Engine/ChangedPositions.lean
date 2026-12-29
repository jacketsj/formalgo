import Engine.PrefixEdit

/-! Count changed positions independently of the representation of an
element or the work performed to obtain the new sequence. -/
namespace Engine
variable {A S : Type} [DecidableEq A]

/-- Number of different entries in the common part of two lists.
It is the Hamming distance for lists of equal length. -/
def changes (xs ys : List A) : Nat :=
  (xs.zipWith (fun x y => if x = y then 0 else 1) ys).sum

@[simp] theorem changes_cons (a b : A) (xs ys : List A) :
    changes (a :: xs) (b :: ys) = (if a = b then 0 else 1) + changes xs ys := by
  simp [changes]

@[simp] theorem changes_self (xs : List A) : changes xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

/-- Every changed position was visited. -/
theorem editPrefix.changes_le (visit : S → A → A × S × Bool) (seed : S) (xs : List A) :
    changes xs (editPrefix visit seed xs).value.1 ≤ (editPrefix visit seed xs).cost := by
  induction xs generalizing seed with
  | nil => simp
  | cons a xs ih =>
    have h := ih (visit seed a).2.1
    cases hc : (visit seed a).2.2 <;> simp [editPrefix.cons, hc] <;> split <;> omega

/-- If every visit changes the item, then the observed distance gives
the exact number of visits, including the one that stops the traversal. -/
theorem editPrefix.changes_eq (visit : S → A → A × S × Bool)
    (different : ∀ s a, (visit s a).1 ≠ a) (seed : S) (xs : List A) :
    changes xs (editPrefix visit seed xs).value.1 = (editPrefix visit seed xs).cost := by
  induction xs generalizing seed with
  | nil => simp
  | cons a xs ih =>
    have ne := (different seed a).symm
    cases hc : (visit seed a).2.2 <;> simp [editPrefix.cons, hc, ne, ih]

end Engine

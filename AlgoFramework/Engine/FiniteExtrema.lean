import Engine.IndexChoice

/-! Deterministic extrema of finite mathematical vectors, with the same
tie-breaking choice as the indexed reductions. -/

namespace Engine.IndexFold

/-- The least-value index depends only on the supplied index range. -/
theorem least_congr {n : Nat} {f g : Nat → Nat} (agree : ∀ i < n, f i = g i) :
    least n f = least n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (fun i hi => agree i (Nat.lt_succ_of_lt hi))
    have hp : least n g < n + 1 := by
      by_cases hn : n = 0
      · simp [hn]
      · exact Nat.lt_succ_of_lt (least_lt g (Nat.pos_of_ne_zero hn))
    rw [least_succ, least_succ, he, agree n (Nat.lt_succ_self n), agree (least n g) hp]

/-- The greatest-value index likewise depends only on the supplied range. -/
theorem greatest_congr {n : Nat} {f g : Nat → Nat} (agree : ∀ i < n, f i = g i) :
    greatest n f = greatest n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (fun i hi => agree i (Nat.lt_succ_of_lt hi))
    have hp : greatest n g < n + 1 := by
      by_cases hn : n = 0
      · simp [hn]
      · exact Nat.lt_succ_of_lt (greatest_lt g (Nat.pos_of_ne_zero hn))
    rw [greatest_succ, greatest_succ, he, agree n (Nat.lt_succ_self n), agree (greatest n g) hp]

variable {n : Nat}

private def extend (f : Fin n → Nat) (i : Nat) : Nat :=
  if h : i < n then f ⟨i, h⟩ else 0

/-- Choose a minimum of a nonempty finite vector. -/
def argmin (hn : 0 < n) (f : Fin n → Nat) : Fin n :=
  minimumIndex (extend f) hn

/-- Choose a maximum of a nonempty finite vector. -/
def argmax (hn : 0 < n) (f : Fin n → Nat) : Fin n :=
  maximumIndex (extend f) hn

/-- The chosen minimum has no greater value than any finite coordinate. -/
theorem argmin_le (hn : 0 < n) (f : Fin n → Nat) (j : Fin n) :
    f (argmin hn f) ≤ f j :=
  minimumIndex_le (extend f) hn (fun i => by simp [extend, i.isLt]) j

/-- The chosen maximum has no smaller value than any finite coordinate. -/
theorem le_argmax (hn : 0 < n) (f : Fin n → Nat) (j : Fin n) :
    f j ≤ f (argmax hn f) :=
  le_maximumIndex (extend f) hn (fun i => by simp [extend, i.isLt]) j

/-- Agreement on valid entries preserves the exact minimum index,
including tie-breaking. -/
theorem argmin_val (hn : 0 < n) {f : Fin n → Nat} {g : Nat → Nat}
    (agree : ∀ i, f i = g i.val) : (argmin hn f).val = least n g := by
  apply least_congr
  intro i hi
  simpa only [extend, dif_pos hi] using agree ⟨i, hi⟩

/-- Agreement on valid entries preserves the exact maximum index. -/
theorem argmax_val (hn : 0 < n) {f : Fin n → Nat} {g : Nat → Nat}
    (agree : ∀ i, f i = g i.val) : (argmax hn f).val = greatest n g := by
  apply greatest_congr
  intro i hi
  simpa only [extend, dif_pos hi] using agree ⟨i, hi⟩

end Engine.IndexFold


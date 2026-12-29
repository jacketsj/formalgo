import Engine.Algorithm
import Engine.Range

/-! Right-to-left folds use a decreasing source index and retain the
original list. Suffix invariants describe both the traversal and its
mathematical interpretation. -/

namespace Engine

namespace RightFold

variable {A S M : Type}

/-- Suffix induction for a right fold on a single input list. -/
theorem invariant_on (step : A → S → S) (I : List A → S → Prop)
    (xs : List A) (initial : S) (init : I [] initial)
    (move : ∀ pre a rest state, xs = pre ++ a :: rest → I rest state →
      I (a :: rest) (step a state)) : I xs (xs.foldr step initial) := by
  have aux : ∀ rest pre, xs = pre ++ rest → I rest (rest.foldr step initial) := by
    intro rest
    induction rest with
    | nil => intro _ _; exact init
    | cons a rest ih =>
      intro pre h
      have hs := ih (pre ++ [a]) (by simpa [List.append_assoc] using h)
      exact move pre a rest _ h hs
  exact aux xs [] rfl

/-- The local invariant needs only the already processed suffix. -/
theorem invariant (step : A → S → S) (I : List A → S → Prop)
    (initial : S) (init : I [] initial)
    (move : ∀ a rest state, I rest state → I (a :: rest) (step a state))
    (xs : List A) : I xs (xs.foldr step initial) :=
  invariant_on step I xs initial init (fun _ a rest state _ => move a rest state)

/-- Local equations for the semantic view and a suffix invariant give the
specification for every input list. -/
theorem realizes (step : A → S → S) (initial : S) (view : S → M)
    (inv : List A → S → Prop) (spec : List A → M)
    (init : inv [] initial ∧ view initial = spec [])
    (move : ∀ a rest state, inv rest state → view state = spec rest →
      inv (a :: rest) (step a state) ∧ view (step a state) = spec (a :: rest))
    (xs : List A) : inv xs (xs.foldr step initial) ∧ view (xs.foldr step initial) = spec xs :=
  invariant step (fun rest state => inv rest state ∧ view state = spec rest) initial init
    (fun a rest state hs => move a rest state hs.1 hs.2) xs

/-- Bound a score by the sum of local contributions and the initial score. -/
theorem score_le (step : A → S → S) (initial : S) (score : S → Nat)
    (price : A → Nat) (inv : List A → S → Prop) (init : inv [] initial)
    (move : ∀ a rest state, inv rest state → inv (a :: rest) (step a state) ∧
      score (step a state) ≤ price a + score state) (xs : List A) :
    score (xs.foldr step initial) ≤ (xs.map price).sum + score initial := by
  have h := invariant step (fun rest state => inv rest state ∧
    score state ≤ (rest.map price).sum + score initial) initial ⟨init, by simp⟩
    (fun a rest state hs => by
      obtain ⟨hn, hp⟩ := move a rest state hs.1
      exact ⟨hn, by simp only [List.map_cons, List.sum_cons]; omega⟩) xs
  exact h.2

/-- A uniform per-element score bound is linear in the input length. -/
theorem score_le_length (step : A → S → S) (initial : S) (score : S → Nat)
    (price : Nat) (inv : List A → S → Prop) (init : inv [] initial)
    (move : ∀ a rest state, inv rest state → inv (a :: rest) (step a state) ∧
      score (step a state) ≤ price + score state) (xs : List A) :
    score (xs.foldr step initial) ≤ price * xs.length + score initial := by
  have h := score_le step initial score (fun _ => price) inv init move xs
  simpa [List.map_const', Nat.mul_comm] using h

/-- Repeated cons indexed by a range is equivalent to prepending the
corresponding replicated list. -/
theorem range_cons (x : A) (n : Nat) (acc : List A) :
    (List.range n).foldl (fun acc _ => x :: acc) acc = List.replicate n x ++ acc := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.foldl_append, ih, List.replicate_succ]

/-- Expand elements to replicated blocks by processing input in reverse
order, then prepending each block using an indexed fold. -/
theorem flatMap_replicate_eq_foldl (xs : List A) (n : A → Nat) (f : A → S) :
    xs.flatMap (fun x => List.replicate (n x) (f x)) =
      xs.reverse.foldl (fun acc x => (List.range (n x)).foldl
        (fun acc _ => f x :: acc) acc) [] := by
  rw [List.foldl_reverse]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.foldr_cons, range_cons, ih]

end RightFold

namespace Algorithm

variable {A S : Type}

private def indexedRightFold (step : A → S → S) (initial : S)
    (read : List A → Nat → S → S)
    (read_eq : ∀ xs i (h : i < xs.length) s, read xs i s = step xs[i] s) :
    Algorithm (fun xs : List A => xs.foldr step initial) where
  kernel := ((Kernel.forRange (fun z : List A × S => z.1.length)
    (fun z i => (z.1, read z.1 (z.1.length - 1 - i) z.2))).prepare
      (fun xs => (xs, initial))).map Prod.snd
  cost xs := 2 * xs.length + 5
  correct := by
    intro xs
    let I (i : Nat) (z : List A × S) :=
      z.1 = xs ∧ z.2 = (xs.drop (xs.length - i)).foldr step initial
    have start : I 0 (xs, initial) := by simp [I]
    have work := Kernel.meets_forRange (fun z : List A × S => z.1.length)
      (fun z i => (z.1, read z.1 (z.1.length - 1 - i) z.2)) I start (by
      intro i z hz _ hi
      obtain ⟨hl, hs⟩ := hz
      refine ⟨congrArg List.length hl, hl, ?_⟩
      change read z.1 (z.1.length - 1 - i) z.2 =
        (xs.drop (xs.length - (i + 1))).foldr step initial
      rw [hl, hs]
      change i < xs.length at hi
      have hidx : xs.length - 1 - i < xs.length := by omega
      rw [read_eq xs _ hidx]
      have he : xs.length - 1 - i = xs.length - (i + 1) := by omega
      have hd : xs.length - 1 - i + 1 = xs.length - i := by
        omega
      rw [← he, List.drop_eq_getElem_cons hidx, hd]
      rfl)
    have result := (work.prepare (x := xs) (fun ys => (ys, initial))).map Prod.snd
      (goal := fun y => y = xs.foldr step initial) (fun z hz => by
      simpa using hz.2)
    exact result.weaken (fun _ h => h) (by simp; omega)

/-- Fold right to left without materializing a reversed list. The index is
always valid during the loop, so the fallback is never used. -/
def rightFold (step : A → S → S) (initial : S) :
    Algorithm (fun xs : List A => xs.foldr step initial) :=
  indexedRightFold step initial (fun xs i s => match xs[i]? with
    | some a => step a s
    | none => s) (fun xs i h s => by rw [List.getElem?_eq_getElem h])

/-- A default-element access formulation for row-oriented implementations. -/
def rightFoldRows [Inhabited A] (step : A → S → S) (initial : S) :
    Algorithm (fun xs : List A => xs.foldr step initial) :=
  indexedRightFold step initial (fun xs i s => step ((xs[i]?).getD default) s)
    (fun xs i h s => by rw [List.getElem?_eq_getElem h, Option.getD_some])

@[simp] theorem rightFold_cost (step : A → S → S) (initial : S) (xs : List A) :
    (rightFold step initial).cost xs = 2 * xs.length + 5 := rfl

@[simp] theorem rightFoldRows_cost [Inhabited A] (step : A → S → S) (initial : S) (xs : List A) :
    (rightFoldRows step initial).cost xs = 2 * xs.length + 5 := rfl

end Algorithm

end Engine

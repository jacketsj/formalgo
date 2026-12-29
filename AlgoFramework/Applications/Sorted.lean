import Applications.Lazy

namespace Applications.Sorted

open Engine.Priority DijkstraTrial
open scoped BigOperators

universe u

variable {A : Type u}

private def insert (key : A → ℕ) (x : A) : List A → List A
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insert key x ys

private def ascending (key : A → ℕ) : List A → Prop
  | [] => True
  | y :: ys => (∀ z ∈ ys, key y ≤ key z) ∧ ascending key ys

private theorem insert_perm (key : A → ℕ) (x : A) (xs : List A) :
    (insert key x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    by_cases h : key x ≤ key y
    · rw [insert, if_pos h]
    · rw [insert, if_neg h]
      exact (ih.cons y).trans (.swap x y ys)

private theorem insert_ascending (key : A → ℕ) (x : A) (xs : List A)
    (valid : ascending key xs) : ascending key (insert key x xs) := by
  induction xs with
  | nil => simp [insert, ascending]
  | cons y ys ih =>
    change (∀ z ∈ ys, key y ≤ key z) ∧ ascending key ys at valid
    by_cases h : key x ≤ key y
    · rw [insert, if_pos h]
      refine ⟨?_, valid⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact h.trans (valid.1 z hz)
    · rw [insert, if_neg h]
      refine ⟨?_, ih valid.2⟩
      intro z hz
      rcases List.mem_cons.mp ((insert_perm key x ys).mem_iff.mp hz) with rfl | hz
      · exact Nat.le_of_lt (Nat.lt_of_not_ge h)
      · exact valid.1 z hz

def queue (key : A → ℕ) : Queue A key where
  Rep := List A
  empty := []
  push := insert key
  pop
    | [] => none
    | x :: xs => some (x, xs)
  contents := id
  Valid := ascending key
  empty_valid := trivial
  empty_contents := rfl
  push_spec := fun x h => ⟨insert_ascending key x _ h, insert_perm key x _⟩
  pop_none := by
    intro xs _ h
    cases xs with
    | nil => rfl
    | cons x xs => cases h
  pop_some := by
    intro xs x rest valid h
    cases xs with
    | nil => cases h
    | cons y ys =>
      change some (y, ys) = some (x, rest) at h
      cases h
      refine ⟨valid.2, .refl _, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_refl _
      · exact valid.1 z hz

variable {n : ℕ}

def run (adj : Lazy.Adj n) (source : Fin n) : Lazy.Run n :=
  Lazy.runWith (queue Prod.snd) adj source

theorem run_spec {adj : Lazy.Adj n} {g : Graph n} (rep : Lazy.Represents adj g)
    (source : Fin n) :
    (∀ v, Distance g source v (answer (run adj source).state v)) ∧
    (run adj source).pushes ≤ 1 + ∑ u, (adj u).length ∧
    (run adj source).pops ≤ 1 + ∑ u, (adj u).length :=
  Lazy.runWith_spec (queue Prod.snd) rep source

private def exampleAdj (v : Fin 4) : List (Lazy.Arc 4) :=
  if v = 0 then [(1, 0), (1, 0), (2, 7)]
  else if v = 1 then [(2, 2)]
  else []

#guard
  let out := run exampleAdj 0
  ([0, 1, 2, 3].map (fun v => answer out.state v)) == [some 0, some 0, some 2, none]

end Applications.Sorted

import Engine.Dictionary
import Mathlib

namespace Engine.Delta

variable {K G : Type} [DecidableEq K] [AddCommGroup G]

/-- Sum the contributions addressed to a key. -/
def total (xs : List (K × G)) (k : K) : G :=
  (xs.map (fun p => if k = p.1 then p.2 else 0)).sum

@[simp] theorem total_nil (k : K) : total ([] : List (K × G)) k = 0 := rfl

@[simp] theorem total_cons (p : K × G) (xs : List (K × G)) (k : K) :
    total (p :: xs) k = (if k = p.1 then p.2 else 0) + total xs k := rfl

/-- Invert each contribution, keeping its destination. -/
def negate (xs : List (K × G)) : List (K × G) :=
  xs.map (fun p => (p.1, -p.2))

theorem total_negate (xs : List (K × G)) (k : K) :
    total (negate xs) k = -total xs k := by
  induction xs with
  | nil => simp [negate]
  | cons p xs ih =>
    change total ((p.1, -p.2) :: negate xs) k = -total (p :: xs) k
    rw [total_cons, total_cons, ih]
    by_cases eq : k = p.1 <;> simp [eq, add_comm]

theorem total_append (xs ys : List (K × G)) (k : K) :
    total (xs ++ ys) k = total xs k + total ys k := by
  simp [total, List.sum_append]

variable (D : Dictionary.Implementation K G)

/-- Missing entries have additive value zero. -/
def value (s : D.State) (k : K) : G := (D.lookup s k).getD 0

@[simp] theorem value_empty (k : K) : value D D.empty k = 0 := by
  rw [value, D.lookup_empty]
  rfl

/-- Apply contributions in input order. Each counted increment performs one
dictionary lookup and one update. -/
def scatter (s : D.State) : List (K × G) → D.State × Nat
  | [] => (s, 0)
  | (k, delta) :: xs =>
    let next := D.update s k (value D s k + delta)
    let (out, count) := scatter next xs
    (out, count + 1)

theorem scatter_value (s : D.State) (xs : List (K × G)) (k : K) :
    value D (scatter D s xs).1 k = value D s k + total xs k := by
  induction xs generalizing s with
  | nil => simp [scatter]
  | cons p xs ih =>
    obtain ⟨key, delta⟩ := p
    change value D (scatter D (D.update s key (value D s key + delta)) xs).1 k =
      value D s k + total ((key, delta) :: xs) k
    rw [ih, total_cons]
    by_cases eq : k = key
    · subst key
      simp [value, D.lookup_update, add_assoc]
    · simp [value, D.lookup_update, eq, Ne.symm eq]

theorem scatter_count (s : D.State) (xs : List (K × G)) :
    (scatter D s xs).2 = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨key, delta⟩ := p
    change (scatter D (D.update s key (value D s key + delta)) xs).2 + 1 = xs.length + 1
    rw [ih]

end Engine.Delta

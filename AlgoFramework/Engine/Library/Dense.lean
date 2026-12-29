import Engine.Library.Averaging

/-! A rectangular input for the simultaneous inequality service. Each row uses
nonnegative coefficients on both sides of the comparison. -/

namespace Engine.Library.Averaging.Dense
open Engine.FinitePairing

abbrev Side := List Nat × List Nat
abbrev Input := Nat × Nat × Nat × Side × Side
abbrev rows (x : Input) := x.1
abbrev cols (x : Input) := x.2.1
abbrev width (x : Input) := x.2.2.1
abbrev rounds (x : Input) := rows x * width x ^ 2 + 1

def read (x : Input) (s : Side) : AffineTable (Fin (rows x)) (Fin (cols x)) where
  base := Coordinates.vector (rows x) s.1
  coeff := Rectangle.matrix (rows x) (cols x) s.2

def left (x : Input) := read x x.2.2.2.1
def right (x : Input) := read x x.2.2.2.2

abbrev Buffer (x : Input) := Nat × State (Fin (rows x)) (Fin (cols x))
def propose (x : Input) (b : Buffer x) := best (left x) (right x) b.2.1
def take (x : Input) (b : Buffer x) (y : Fin (cols x) → Nat) : Buffer x :=
  (b.1, (fun i => min b.1 (b.2.1 i + (left x).atScale 1 y i - (right x).atScale 1 y i)),
    fun j => b.2.2 j + y j)
def initial (x : Input) : Buffer x :=
  (rounds x * width x, (fun _ => 0), (fun _ => 0))
def solve (x : Input) :=
  (History.staged (propose x) (take x) (initial x) (fun _ => 0) (rounds x)).2.2

/-- Entry counts are unconditional. Feasibility of the input is only
needed for the error guarantee. -/
def spec (x : Input) (c : Fin (cols x) → Nat) : Prop :=
  (∀ j, c j ≤ rounds x) ∧
  (Small (left x) (width x) → Small (right x) (width x) →
    ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R], ∀ y : Fin (cols x) → R, (∀ j, 0 ≤ y j) → (∀ j, y j ≤ 1) →
    (∀ i, (left x).value y i ≤ (right x).value y i) →
    ∀ i, (left x).atScale (rounds x) c i ≤ (right x).atScale (rounds x) c i + rounds x)

def trajectory (x : Input) :=
  History.atStep (fun b => take x b (propose x b)) (initial x)

theorem solve_eq (x : Input) : solve x = (trajectory x (rounds x)).2.2 := by
  rw [solve, History.staged_eq]
  rfl

theorem solve_le (x : Input) (j : Fin (cols x)) : solve x j ≤ rounds x := by
  rw [solve_eq]
  suffices h : ∀ t, (trajectory x t).2.2 j ≤ t from h _
  intro t
  induction t with
  | zero => exact le_rfl
  | succ t h =>
    unfold trajectory at *
    rw [History.atStep_succ]
    exact Nat.add_le_add h (best_le_one _ _ _ _)

/-- On inputs of the declared width the saturation limit is never
exceeded, so every answer agrees with the unrestricted trajectory. -/
theorem solve_counts (x : Input) (hp : Small (left x) (width x)) :
    solve x = counts (left x) (right x) (rounds x) := by
  let s := path (left x) (right x)
  have bound (t : Nat) (i : Fin (rows x)) : (s t).1 i ≤ t * width x := by
    induction t with
    | zero => simp [s, path]
    | succ t ih =>
      have inc := pair_le ((left x).coeff i) (best (left x) (right x) (s t).1) 1
        (fun _ => Nat.zero_le _) (best_le_one _ _ _)
      rw [Nat.mul_one] at inc
      have small : (left x).atScale 1 (best (left x) (right x) (s t).1) i ≤ width x := by
        rw [AffineTable.atScale, one_mul]
        exact (Nat.add_le_add_left inc _).trans (hp i)
      rw [Nat.succ_mul]
      unfold s path
      rw [History.atStep_succ]
      exact (Nat.sub_le _ _).trans (Nat.add_le_add ih small)
  have same (t : Nat) (ht : t ≤ rounds x) :
      trajectory x t = (rounds x * width x, s t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have prev := ih (Nat.le_of_succ_le ht)
      have h : s (t+1) = step (left x) (right x) (s t) := History.atStep_succ ..
      unfold trajectory at *
      rw [History.atStep_succ, prev]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext i
        have hi := (bound (t+1) i).trans (Nat.mul_le_mul_right _ ht)
        rw [h] at hi ⊢
        exact Nat.min_eq_right hi
      · rw [h]
        rfl
  rw [solve_eq, same _ le_rfl]
  rfl

theorem correct (x : Input) : spec x (solve x) := by
  refine ⟨solve_le x, ?_⟩
  intro hp hq R _ _ _ y hlo hhi hfits
  rw [solve_counts x hp]
  exact accuracy _ _ y hlo hhi hfits hp hq (by simp [rounds])

def work (x : Input) : Nat :=
  (rounds x + 1) * (rows x + 1) * (cols x + 1)

end Engine.Library.Averaging.Dense

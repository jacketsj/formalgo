import BlockFlow.Rbcd.Ellipsoid.Solver.DenseBridge
import Engine.FixedGridRound
import Engine.SignedRatio

/-! # Dyadic regridding of the stored ellipsoid frame

After the existing approximate-root cut, enlarge the shape slightly,
truncate its symmetric entries to a common grid, and add a diagonal
correction of one grid unit per dimension. Round the center to the
same grid. The integer numerators are the intended stored state. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine Engine.FixedGrid
open scoped BigOperators RealInnerProductSpace
open Finset

variable {n : Nat}

/-- A quadratic form in the actual stored matrix coordinates. -/
noncomputable def quadratic (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n→ℝ) : ℝ :=
  ∑ i, ∑ j, x i * P i j * x j

/-- Center and covariance numerators share a public positive denominator. -/
abbrev WordFrame (n : Nat) := Dense.Frame Parts n

noncomputable def decode (S : Nat) (w : WordFrame n) : Dense.Frame ℝ n :=
  (fun i=>value S (w.1 i),fun i j=>value S (w.2 i j))

/-- One diagonal correction is an exact integer addition on the grid. -/
def diagonalWord (i j : Fin n) : Parts := if i=j then (n,0) else (0,0)

noncomputable def centerWords (S : Nat) (c : Dense.Vec ℝ n) : Dense.Vec Parts n :=
  fun i=>truncateReal S (c i)

noncomputable def shapeWords (S : Nat) (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Dense.Mat Parts n :=
  fun i j=>add (truncateReal S ((1+γ)^2*P i j)) (diagonalWord i j)

noncomputable def frameWords (S : Nat) (γ : ℝ) (s : Dense.Frame ℝ n) : WordFrame n :=
  (centerWords S s.1,shapeWords S γ s.2)

/-- The decoded target shape, before choosing a geometric factor
witness. All subsequent cuts can read these same dyadic entries. -/
noncomputable def shapeGrid (S : Nat) (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>value S (shapeWords S γ P i j)

-- Sketch: signed truncation and diagonal addition both normalize
-- the stored parts.
theorem frameWords_canonical (S : Nat) (γ : ℝ) (s : Dense.Frame ℝ n) :
    (∀ i,canonical ((frameWords S γ s).1 i)) ∧
      ∀ i j,canonical ((frameWords S γ s).2 i j) :=
  ⟨fun i=>truncateReal_canonical S (s.1 i),
    fun i j=>normalize_canonical ((truncateReal S ((1+γ)^2*s.2 i j)).1+(diagonalWord i j).1,
      (truncateReal S ((1+γ)^2*s.2 i j)).2+(diagonalWord i j).2)⟩

-- Sketch: the same symmetric entry is rounded in both positions,
-- and the diagonal correction is itself symmetric.
theorem shapeGrid_symmetric (S : Nat) (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ i j,P i j=P j i) : ∀ i j,shapeGrid S γ P i j=shapeGrid S γ P j i := by
  intro i j
  unfold shapeGrid shapeWords diagonalWord
  rw [hP i j]
  by_cases h : i=j
  · subst j; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]

-- Sketch: the outward correction is exactly n/grid on the diagonal.
theorem shapeGrid_entry (S : Nat) (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    shapeGrid S γ P i j =
      value S (truncateReal S ((1+γ)^2*P i j)) + (if i=j then (n:ℝ)/S else 0) := by
  unfold shapeGrid shapeWords diagonalWord
  rw [value_add]
  congr 1
  split <;> simp [value,raw]

-- Sketch: each center coordinate is within one grid unit of the
-- approximate-root update's center.
theorem centerWords_error {S : Nat} (hS : 0<S) (c : Dense.Vec ℝ n) :
    ∀ i, |value S (centerWords S c i)-c i|≤1/(S:ℝ) :=
  fun i=>(truncateReal_bound hS (c i)).2.le

-- Sketch: the scaled shape has exactly one unit of truncation error
-- in each entry, separately from its explicit diagonal correction.
theorem shapeWords_error {S : Nat} (hS : 0<S) (γ : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    ∀ i j, |value S (truncateReal S ((1+γ)^2*P i j))-(1+γ)^2*P i j|≤1/(S:ℝ) :=
  fun i j=>(truncateReal_bound hS ((1+γ)^2*P i j)).2.le

-- Sketch: square the coordinate estimate, sum over the n entries,
-- and use n≤n² for every positive dimension (zero is trivial).
theorem center_error_norm {S : Nat} (hS : 0<S) (c : Dense.Vec ℝ n) :
    ‖(WithLp.toLp 2 (fun i=>value S (centerWords S c i)) :
      EuclideanSpace ℝ (Fin n)) - WithLp.toLp 2 c‖≤(n:ℝ)/S := by
  let x : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i=>value S (centerWords S c i)) - WithLp.toLp 2 c
  have hδ : 0≤1/(S:ℝ) := by positivity
  have h : ‖x‖^2≤(n:ℝ)*(1/(S:ℝ))^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _ : Fin n,(1/(S:ℝ))^2 := by
        apply sum_le_sum
        intro i _
        change |value S (centerWords S c i)-c i|^2≤_
        exact pow_le_pow_left₀ (abs_nonneg _) (centerWords_error hS c i) 2
      _ = _ := by simp
  have hnn : (n:ℝ)≤(n:ℝ)^2 := by
    exact_mod_cast (show n≤n^2 by cases n <;> simp [pow_two])
  have hsq : ‖x‖^2≤((n:ℝ)/S)^2 := by
    calc
      _ ≤ (n:ℝ)^2*(1/(S:ℝ))^2 := h.trans (mul_le_mul_of_nonneg_right hnn (by positivity))
      _ = _ := by ring
  change ‖x‖≤_
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

-- Sketch: a represented rational scaled entry converts by the
-- existing signed quotient, then uses exact diagonal addition.
theorem shapeWords_ratio (S : Nat) (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (xs : Fin n→Fin n→SignedRatio.Ratio)
    (hrep : ∀ i j,SignedRatio.model (xs i j)=(1+γ)^2*P i j) :
    (fun i j=>add (SignedRatio.convert S (xs i j)) (diagonalWord i j))=shapeWords S γ P := by
  funext i j
  rw [shapeWords,SignedRatio.convert_eq,hrep]

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid

import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Entry

/-! # Quadratic-form bounds for entrywise dyadic shape rounding

The total quadratic-form error of an n-by-n entrywise perturbation
is at most n times its entry tolerance times the squared Euclidean
norm. The explicit diagonal correction absorbs this error, while
the retained ball bounds its relative effect on the covariance. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine Engine.FixedGrid Finset
open scoped BigOperators RealInnerProductSpace

variable {n : Nat}

-- Sketch: bound each entrywise perturbation by its tolerance,
-- expand the two sums of absolute coordinates, and apply the
-- finite Cauchy-Schwarz inequality against the all-ones vector.
theorem quadratic_error (P Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n→ℝ)
    (δ : ℝ) (hδ : 0≤δ) (he : ∀ i j,|Q i j-P i j|≤δ) :
    |quadratic Q x-quadratic P x|≤δ*n*(∑ i,x i^2) := by
  have hd : quadratic Q x-quadratic P x =
      ∑ i,∑ j,x i*(Q i j-P i j)*x j := by
    simp only [quadratic,mul_sub,sub_mul,sum_sub_distrib]
  have hs : (∑ i, |x i|)^2 ≤ n*(∑ i,x i^2) := by
    simpa [sq_abs] using
      (sum_mul_sq_le_sq_mul_sq (R:=ℝ) (univ : Finset (Fin n)) (fun _=>1) (fun i=>|x i|))
  rw [hd]
  calc
    _ ≤ ∑ i, |∑ j,x i*(Q i j-P i j)*x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,∑ j,|x i*(Q i j-P i j)*x j| :=
      sum_le_sum (fun _ _=>abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i,∑ j,δ*(|x i| * |x j|) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [abs_mul,abs_mul]
      calc
        _ ≤ (|x i| * δ)*|x j| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he i j) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    _ = δ*(∑ i,|x i|)^2 := by
      simp_rw [←mul_assoc,←mul_sum,←sum_mul]
      rw [←mul_sum]
      ring
    _ ≤ δ*(n*(∑ i,x i^2)) := mul_le_mul_of_nonneg_left hs hδ
    _ = _ := by ring

-- Sketch: distribute a uniform scalar through both coordinate sums.
theorem quadratic_scale (P : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (x : Fin n→ℝ) :
    quadratic (fun i j=>a*P i j) x=a*quadratic P x := by
  unfold quadratic
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

-- Sketch: only the i-th term of the i-th diagonal row survives.
theorem quadratic_diagonal (x : Fin n→ℝ) (a : ℝ) :
    quadratic (fun i j=>if i=j then a else 0) x=a*(∑ i,x i^2) := by
  unfold quadratic
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp; ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

-- Sketch: quadratic forms add entrywise, so the diagonal correction
-- contributes exactly n/grid times the squared norm.
theorem shapeGrid_quadratic (S : Nat) (γ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n→ℝ) :
    quadratic (shapeGrid S γ P) x=
      quadratic (fun i j=>value S (truncateReal S ((1+γ)^2*P i j))) x+
        ((n:ℝ)/S)*(∑ i,x i^2) := by
  rw [←quadratic_diagonal (n:=n) x ((n:ℝ)/S)]
  unfold quadratic
  simp_rw [shapeGrid_entry,mul_add,add_mul,sum_add_distrib]

-- Sketch: the shape regridding absorbs all signed entry errors
-- with its diagonal addition. A positive lower quadratic bound
-- converts the remaining additive error into the stated relative
-- upper factor.
theorem shapeGrid_sandwich {S : Nat} (hS : 0<S) (γ r : ℝ)
    (hγ : 0≤γ) (hr : 0<r)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ x : Fin n→ℝ, r^2*(∑ i,x i^2)≤quadratic P x)
    (hd : 2*(n:ℝ)/S≤γ*r^2) (x : Fin n→ℝ) :
    (1+γ)^2*quadratic P x≤quadratic (shapeGrid S γ P) x ∧
      quadratic (shapeGrid S γ P) x≤(1+2*γ)^2*quadratic P x := by
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i j=>value S (truncateReal S ((1+γ)^2*P i j))
  let A : ℝ := quadratic P x
  let X : ℝ := ∑ i,x i^2
  have hX : 0≤X := sum_nonneg (fun i _=>sq_nonneg _)
  have hA : 0≤A := (mul_nonneg (pow_nonneg hr.le 2) hX).trans (hp x)
  have he := quadratic_error (fun i j=>(1+γ)^2*P i j) Q x (1/(S:ℝ))
    (by positivity) (shapeWords_error hS γ P)
  rw [quadratic_scale] at he
  change |quadratic Q x-(1+γ)^2*A|≤1/(S:ℝ)*n*X at he
  have he' : |quadratic Q x-(1+γ)^2*A|≤(n:ℝ)/S*X := by
    convert he using 1; ring
  have hq := shapeGrid_quadratic S γ P x
  change quadratic (shapeGrid S γ P) x=quadratic Q x+((n:ℝ)/S)*X at hq
  rw [hq]
  have ⟨hlo,hhi⟩ := abs_le.mp he'
  constructor
  · change (1+γ)^2*A≤_
    linarith only [hlo]
  · change _≤(1+2*γ)^2*A
    have hb : 2*((n:ℝ)/S)*X≤γ*A := by
      have h1 := mul_le_mul_of_nonneg_right hd hX
      have h2 := mul_le_mul_of_nonneg_left (hp x) hγ
      change γ*(r^2*X)≤γ*A at h2
      calc
        _ = (2*(n:ℝ)/S)*X := by ring
        _ ≤ γ*r^2*X := h1
        _ = γ*(r^2*X) := by ring
        _ ≤ _ := h2
    calc
      _ ≤ (1+γ)^2*A+γ*A := by linarith only [hhi,hb]
      _ ≤ (1+2*γ)^2*A := by
        have hcoef : (1+γ)^2+γ≤(1+2*γ)^2 := by nlinarith
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hcoef hA

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid

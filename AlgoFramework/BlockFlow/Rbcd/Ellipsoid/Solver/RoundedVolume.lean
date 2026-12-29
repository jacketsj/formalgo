import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedGeometry
import BlockFlow.Rbcd.Ellipsoid.Solver.Termination

/-! The enlargement spends at most half the available logarithmic
volume decrease. It suffices to double the original cut budget,
which still depends only on dimension and the dyadic radius ratio. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Sketch: An enlargement factor 1+δ/d raises the determinant
-- by at most exp δ, using 1+x≤exp x and dimension many powers.
theorem inflation_power {n : Nat} (hn : 2≤n) :
    inflation (n:ℝ)^n≤Real.exp (rootMargin n) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp : 0 ≤ inflation (n:ℝ) := by unfold inflation rootMargin; positivity
  have hb : inflation (n:ℝ)≤Real.exp (rootMargin n/n) := by
    unfold inflation
    simpa [add_comm] using Real.add_one_le_exp (rootMargin n/n)
  calc
    _ ≤ (Real.exp (rootMargin n/n))^n := pow_le_pow_left₀ hp hb _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp

-- Sketch: Determinant scaling, the exact decrease, and the bound
-- on inflation yield a single decrease of at least exp(−1/(4(d+1))).
theorem rounded_progress {s : State E} {a : E} {z : ℝ}
    (hd : 2≤Module.finrank ℝ E) (ha : s.transpose a≠0) :
    |LinearMap.det (roundedAdvance s a z).factor|≤
      Real.exp (-1/(4*((Module.finrank ℝ E:ℝ)+1)))*|LinearMap.det s.factor| := by
  let n := Module.finrank ℝ E
  have hp : 0 ≤ inflation (n:ℝ) := by unfold inflation rootMargin; positivity
  have hf := factor_progress s.factor (normal_unit s.transpose ha) hd
  change |LinearMap.det (inflation (n:ℝ) • newFactor (n:ℝ) s.factor (normal s.transpose a))|≤_
  rw [LinearMap.det_smul,abs_mul,abs_of_nonneg (pow_nonneg hp _)]
  calc
    _ ≤ inflation (n:ℝ)^n*(Real.exp (-1/(2*((n:ℝ)+1)))*|LinearMap.det s.factor|) :=
      mul_le_mul_of_nonneg_left hf (pow_nonneg hp _)
    _ ≤ Real.exp (rootMargin n)*(Real.exp (-1/(2*((n:ℝ)+1)))*|LinearMap.det s.factor|) :=
      mul_le_mul_of_nonneg_right (inflation_power hd) (by positivity)
    _ = _ := by
      rw [← mul_assoc,← Real.exp_add]
      congr 1
      congr 1
      change 1/(4*((n:ℝ)+1))+ (-1)/(2*((n:ℝ)+1))= -1/(4*((n:ℝ)+1))
      have hd0 : (n:ℝ)+1≠0 := by positivity
      field_simp
      ring

noncomputable def roundedDecay (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : Nat) :=
  Real.exp (-(k:ℝ)/(4*((Module.finrank ℝ E:ℝ)+1)))

theorem roundedDecay_succ (k : Nat) : roundedDecay E k*Real.exp (-1/(4*((Module.finrank ℝ E:ℝ)+1)))=roundedDecay E (k+1) := by
  unfold roundedDecay
  rw [← Real.exp_add,Nat.cast_succ]
  congr 1
  ring

def roundedFuel (d b : Nat) := 4*d*(d+1)*b+1

-- Sketch: The dyadic ratio upper-bounds the logarithm; one extra
-- cut surpasses the allowed number after spending half the decrease.
theorem roundedFuel_gt (d b : Nat) {R r : ℝ} (hR : 0<R) (hr : 0<r) (hb : R/r≤2^b) :
    4*(d:ℝ)*(d+1:ℝ)*Real.log (R/r)<(roundedFuel d b:ℝ) := by
  have hlog : Real.log (R/r)≤b := by
    calc
      _ ≤ Real.log ((2:ℝ)^b) := Real.log_le_log (div_pos hR hr) hb
      _ = (b:ℝ)*Real.log 2 := Real.log_pow _ _
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg b)
        norm_num at h
        exact h
  have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0≤4*(d:ℝ)*(d+1:ℝ))
  unfold roundedFuel
  push_cast
  linarith

-- Sketch: Compare the retained ball lower bound with the
-- accumulated decrease and take logarithms of the positive bounds.
theorem rounded_exhaustion {u : E} {r R : ℝ} {s t : State E} {k : Nat}
    (hr : 0<r) (hR : 0<R) (hin : t.Valid u r)
    (hdet : |LinearMap.det t.factor|≤roundedDecay E k*|LinearMap.det s.factor|)
    (hstart : |LinearMap.det s.factor|≤R^Module.finrank ℝ E) :
    (k:ℝ)≤4*(Module.finrank ℝ E:ℝ)*(Module.finrank ℝ E+1:ℝ)*Real.log (R/r) := by
  have hu := (retained_det hr hin.2).trans
    (hdet.trans (mul_le_mul_of_nonneg_left hstart (Real.exp_pos _).le))
  change r^Module.finrank ℝ E≤Real.exp (-(k:ℝ)/(4*((Module.finrank ℝ E:ℝ)+1)))*
    R^Module.finrank ℝ E at hu
  have hl := Real.log_le_log (pow_pos hr _) hu
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hR _).ne',Real.log_exp,
    Real.log_pow,Real.log_pow] at hl
  rw [Real.log_div hR.ne' hr.ne']
  field_simp at hl
  linarith

end BlockFlow.Rbcd.Ellipsoid.Solver

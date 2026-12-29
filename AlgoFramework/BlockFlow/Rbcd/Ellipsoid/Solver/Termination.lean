import BlockFlow.Rbcd.Ellipsoid.Solver.Controller

/-! # Public fuel for the actual solver

An exhausted controller would retain the positive-radius ball
while its determinant fell below the ball's lower bound. Supply
a public dyadic radius-ratio bound, so the executable iteration
count is a quadratic polynomial of the dimension and that bit
allowance, without evaluating a real logarithm at run time. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver
open Engine

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A public upper allowance for a dyadic bound on R/r. -/
def fuel (d b : Nat) := 2*d*(d+1)*b+1

-- Sketch: log(R/r) ≤ b log 2 ≤ b. The one extra visit strictly
-- exceeds the determinant-based upper bound on possible cuts.
theorem fuel_gt (d b : Nat) {R r : ℝ} (hR : 0<R) (hr : 0<r) (hb : R/r≤2^b) :
    2*(d:ℝ)*(d+1:ℝ)*Real.log (R/r)<(fuel d b:ℝ) := by
  have hlog : Real.log (R/r)≤b := by
    calc
      _ ≤ Real.log ((2:ℝ)^b) := Real.log_le_log (div_pos hR hr) hb
      _ = (b:ℝ)*Real.log 2 := Real.log_pow _ _
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg b)
        norm_num at h
        exact h
  have hp : 0≤2*(d:ℝ)*(d+1:ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_left hlog hp
  unfold fuel
  push_cast
  linarith

-- Sketch: Combine the actual exhaustion determinant bound with
-- the retained ball's lower bound. Taking logarithms yields the
-- same cut-count estimate as the finite sequence theorem.
theorem exhaustion_bound {u : E} {r R : ℝ} {s t : State E}
    (hr : 0<r) (hR : 0<R) (hin : t.Valid u r)
    (hdet : |LinearMap.det t.factor|≤decay E k*|LinearMap.det s.factor|)
    (hstart : |LinearMap.det s.factor|≤R^Module.finrank ℝ E) :
    (k:ℝ)≤2*(Module.finrank ℝ E:ℝ)*(Module.finrank ℝ E+1:ℝ)*Real.log (R/r) := by
  have hu := (retained_det hr hin.2).trans
    (hdet.trans (mul_le_mul_of_nonneg_left hstart (Real.exp_pos _).le))
  change r^Module.finrank ℝ E≤Real.exp (-(k:ℝ)/(2*((Module.finrank ℝ E:ℝ)+1)))*
    R^Module.finrank ℝ E at hu
  have hl := Real.log_le_log (pow_pos hr _) hu
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hR _).ne',Real.log_exp,Real.log_pow,Real.log_pow] at hl
  rw [Real.log_div hR.ne' hr.ne']
  field_simp at hl
  linarith

-- Sketch: An exhausted outcome contradicts the strict count
-- allowance. A successful outcome retains its original good-point
-- certificate, independently of which admissible cuts were chosen.
theorem runM_success {u : E} {r R : ℝ} {good : E → Prop}
    (hr : 0<r) (hR : 0<R) (hd : 2≤Module.finrank ℝ E) (k : Nat) (s : State E)
    (hs : s.Valid u r) (hdet : |LinearMap.det s.factor|≤R^Module.finrank ℝ E)
    (hk : 2*(Module.finrank ℝ E:ℝ)*(Module.finrank ℝ E+1:ℝ)*Real.log (R/r)<k) :
    (runM u r good k s).Ensures (fun z => ∃ x, z.1=some x ∧ good x) := by
  refine (runM_correct hr hd k s hs).weaken ?_
  rintro ⟨o,t⟩ ⟨ht,hp⟩
  cases o with
  | none => exact ((not_lt_of_ge (exhaustion_bound hr hR ht hp hdet)) hk).elim
  | some x => exact ⟨x,rfl,hp⟩

/-- Start the bounded controller at the given starting ball. -/
noncomputable def solveM (u : E) (r : ℝ) (good : E → Prop) (c : E) (R : ℝ) (b : Nat) :
    Method (Reply u r good) (Result E) :=
  runM u r good (fuel (Module.finrank ℝ E) b) (start c R)

theorem solveM_correct {u c : E} {r R : ℝ} {good : E → Prop}
    (hr : 0<r) (hR : 0<R) (hd : 2≤Module.finrank ℝ E) (b : Nat)
    (hb : R/r≤2^b) (hs : Metric.closedBall u r ⊆ Metric.closedBall c R) :
    (solveM u r good c R b).Ensures (fun z => ∃ x, z.1=some x ∧ good x) :=
  runM_success hr hR hd _ _ (start_valid c u hR hs) (start_det c hR).le (fuel_gt _ b hR hr hb)

theorem solveM_within (u : E) (r : ℝ) (good : E → Prop) (c : E) (R : ℝ) (b p q : Nat) :
    (solveM u r good c R b).Within (queryFee p q) (fuel (Module.finrank ℝ E) b*(p+q)) :=
  runM_within _ _ _ _ _ p q

end BlockFlow.Rbcd.Ellipsoid.Solver

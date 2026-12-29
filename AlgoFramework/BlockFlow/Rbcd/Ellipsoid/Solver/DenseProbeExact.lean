import BlockFlow.Rbcd.Ellipsoid.Solver.DenseProbe

/-! The actual sum-of-squares decisions coincide with the real
starting-ball and gradient tests in the certified probe. The
linear domain callback and objective gradient are independently
specified and evaluated only at the appropriate center. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec
open scoped RealInnerProductSpace BigOperators

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : Nat}

theorem differenceM_eval (x c : Vec ℝ n) :
    evalExact (differenceM x c)=(fun i=>x i-c i) := by
  rw [differenceM,eval_gather]
  rfl

theorem difference_coordinates (b : OrthonormalBasis (Fin n) ℝ E) (x c : E) :
    evalExact (differenceM (coordinates b x) (coordinates b c))=coordinates b (x-c) := by
  rw [differenceM_eval]
  funext i
  simp only [coordinate_inner,inner_sub_right]

theorem squared_norm_coordinates (b : OrthonormalBasis (Fin n) ℝ E) (x : E) :
    evalExact (dotM 0 (coordinates b x) (coordinates b x))=‖x‖^2 := by
  rw [dotM_eval,dot_coordinates,real_inner_self_eq_norm_sq]

-- Sketch: The squared gradient norm is equivalent to its norm
-- test since both the tolerance and norm are nonnegative.
theorem insideM_eval (b : OrthonormalBasis (Fin n) ℝ E) (p : ProbeData E)
    (domain : DomainCall ℝ n) (grad : GradCall ℝ n) (x : E) (ht : 0≤p.tolerance)
    (hd : ∀ y,evalExact (domain (coordinates b y))=(p.domain y).map (coordinates b))
    (hg : ∀ y,evalExact (grad (coordinates b y))=coordinates b (p.gradient y)) :
    evalExact (insideM domain grad 0 (p.tolerance^2) (coordinates b x))=
      (match p.domain x with
       | some a => some a
       | none => if ‖p.gradient x‖≤p.tolerance then none else some (p.gradient x)).map (coordinates b) := by
  unfold insideM
  rw [evalExact_bind,hd]
  cases he : p.domain x with
  | some a => rfl
  | none =>
    simp only [Option.map_none,evalExact_bind,hg,squared_norm_coordinates,evalExact_ask,evalOp,evalExact_pure]
    have h := sq_le_sq₀ (norm_nonneg (p.gradient x)) ht
    by_cases hsmall : ‖p.gradient x‖≤p.tolerance
    · have hh := h.mpr hsmall
      simp [hsmall,hh]
    · have hh : p.tolerance^2 < ‖p.gradient x‖^2 := lt_of_not_ge (fun hs=>hsmall (h.mp hs))
      simp [hsmall,hh]

-- Sketch: Subtract the fixed starting center, take the squared
-- distance and branch as the real probe. If that branch enters
-- the domain check, use the independently proved inside test.
theorem probeM_eval (b : OrthonormalBasis (Fin n) ℝ E) (p : ProbeData E)
    (domain : DomainCall ℝ n) (grad : GradCall ℝ n) (x : E)
    (hR : 0≤p.radius) (ht : 0≤p.tolerance)
    (hd : ∀ y,evalExact (domain (coordinates b y))=(p.domain y).map (coordinates b))
    (hg : ∀ y,evalExact (grad (coordinates b y))=coordinates b (p.gradient y)) :
    evalExact (probeM domain grad 0 (p.radius^2) (p.tolerance^2) (coordinates b p.center) (coordinates b x))=
      (p.probe x).map (coordinates b) := by
  unfold probeM ProbeData.probe
  rw [evalExact_bind,difference_coordinates]
  simp only [evalExact_bind,squared_norm_coordinates,evalExact_ask,evalOp]
  have h := sq_le_sq₀ (norm_nonneg (x-p.center)) hR
  by_cases hs : ‖x-p.center‖≤p.radius
  · have hh := h.mpr hs
    simp only [hh,decide_true,if_true,if_neg (not_lt_of_ge hs)]
    exact insideM_eval b p domain grad x ht hd hg
  · have hh : ¬‖x-p.center‖^2≤p.radius^2 := fun he=>hs (h.mp he)
    simp [hh,lt_of_not_ge hs]

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense

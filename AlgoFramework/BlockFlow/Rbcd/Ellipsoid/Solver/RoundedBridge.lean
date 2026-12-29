import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedCut

/-! The approximate-root scalar update has exactly the centered
and enlarged factor witness from the geometric containment proof.
No exact square-root operation is used by the actual method. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec
open scoped BigOperators RealInnerProductSpace

variable {n : Nat}

noncomputable def cutWithRoot (s : Frame ℝ n) (a : Vec ℝ n) (z : ℝ) : Frame ℝ n :=
  let u := matVec s.2 a
  let t := ∑ i,a i*u i
  ((fun i=>s.1 i-u i/(((n:ℝ)+1)*z)),
    (fun i j=>((n:ℝ)^2/((n:ℝ)^2-1))*(s.2 i j-(2/(((n:ℝ)+1)*t))*(u i*u j))))

theorem cutM_root_eval (root : ℝ→Method (OpRet ℝ) ℝ) (s : Frame ℝ n) (a : Vec ℝ n) :
    evalExact (cutM root s a)=cutWithRoot s a (evalExact (root (∑ i,a i*matVec s.2 a i))) := by
  have hc (t : ℝ) : evalExact (coeffM root n t)=
      ⟨((n:ℝ)+1)*evalExact (root t),2/(((n:ℝ)+1)*t),(n:ℝ)^2/((n:ℝ)^2-1)⟩ := by
    unfold coeffM
    simp only [evalExact_bind,evalExact_ask,evalOp,evalExact_pure]
    push_cast
    rfl
  unfold cutM cutWithRoot
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,matVecM_eval,dotM_eval,hc,centerM_eval,shapeM_eval,evalExact_pure]

theorem inflateM_eval (s : Frame ℝ n) :
    evalExact (inflateM s)=(s.1,fun i j=>inflation (n:ℝ)^2*s.2 i j) := by
  unfold inflateM
  simp only [evalExact_bind,evalExact_ask,evalOp,eval_gather,evalExact_pure]
  apply Prod.ext
  · rfl
  · funext i j
    change (↑((inflationRat n)^2):ℝ)*s.2 i j=inflation (n:ℝ)^2*s.2 i j
    unfold inflationRat inflation rootMargin
    push_cast
    rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Sketch: The center's ratio in the factor witness cancels
-- the true root against the norm of the pulled-back normal.
theorem rounded_center (s : State E) (a : E) (z : ℝ)
    (ht : Transpose s.factor s.transpose) (ha : s.transpose a≠0) :
    (roundedAdvance s a z).center=s.center-(1/(((Module.finrank ℝ E:ℝ)+1)*z)) • shape s.factor s.transpose a := by
  have hn := norm_ne_zero_iff.mpr ha
  change s.center+s.factor ((-(Real.sqrt (cutMass s.factor s.transpose a)/z)/((Module.finrank ℝ E:ℝ)+1)) • normal s.transpose a)=_
  rw [cutMass_eq ht,Real.sqrt_sq (norm_nonneg _)]
  unfold normal
  rw [smul_smul,map_smul]
  change s.center+ (-(‖s.transpose a‖/z)/((Module.finrank ℝ E:ℝ)+1)*‖s.transpose a‖⁻¹) • s.factor (s.transpose a)=_
  change _=s.center-(1/(((Module.finrank ℝ E:ℝ)+1)*z)) • s.factor (s.transpose a)
  rw [sub_eq_add_neg,← neg_smul]
  congr 2
  by_cases hz : z=0
  · simp [hz]
  · have hd : (Module.finrank ℝ E:ℝ)+1≠0 := by positivity
    field_simp

theorem rounded_shape (s : State E) (a x : E) (z : ℝ) :
    shape (roundedAdvance s a z).factor (roundedAdvance s a z).transpose x=
      inflation (Module.finrank ℝ E)^2 • shape (advance s a).factor (advance s a).transpose x := by
  unfold roundedAdvance advance shape
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,smul_smul,pow_two]

-- Sketch: The new matrix is precisely the ordinary exact
-- rank-one correction multiplied by the squared inflation.
-- Only the center formula changes with the approximate root.
theorem rounded_cut_coordinates (b : OrthonormalBasis (Fin n) ℝ E) (s : State E) (a : E) (z : ℝ)
    (ht : Transpose s.factor s.transpose) (ha : s.transpose a≠0) (hd : 2≤n) :
    let w := cutWithRoot (frame b s) (coordinates b a) z
    (w.1,fun i j=>inflation (n:ℝ)^2*w.2 i j)=frame b (roundedAdvance s a z) := by
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis b.toBasis
  have hc := rounded_center s a z ht ha
  rw [hn] at hc
  unfold cutWithRoot
  dsimp only
  rw [mass_coordinates,matVec_coordinates]
  apply Prod.ext
  · funext i
    change coordinates b s.center i-coordinates b (shape s.factor s.transpose a) i/(((n:ℝ)+1)*z)=
      coordinates b (roundedAdvance s a z).center i
    rw [hc]
    simp only [coordinate_inner,inner_sub_right,real_inner_smul_right]
    ring
  · funext i j
    have hp := congrFun (congrFun (congrArg Prod.snd (cut_coordinates b s a ht ha hd)) i) j
    unfold cut at hp
    dsimp only at hp
    rw [mass_coordinates,matVec_coordinates] at hp
    change _=coordinates b (shape (roundedAdvance s a z).factor (roundedAdvance s a z).transpose (b j)) i
    rw [rounded_shape,coordinate_inner,real_inner_smul_right,hn,← coordinate_inner]
    change _=inflation (n:ℝ)^2*(frame b (advance s a)).2 i j
    rw [← hp]

-- Sketch: Normalize the oracle normal through its actual scan,
-- observe the cut mass, evaluate the finite root method at that
-- scalar, and match the resulting enlarged state to its factor.
theorem roundedCutM_rep (b : OrthonormalBasis (Fin n) ℝ E) (M : Nat) (s : State E) (a : E)
    (ht : Transpose s.factor s.transpose) (ha : s.transpose (normalized b a)≠0) (hd : 2≤n) :
    evalExact (roundedCutM M (frame b s) (coordinates b a))=
      frame b (roundedAdvance s (normalized b a) (evalExact (Root.rootM n M (cutMass s.factor s.transpose (normalized b a))))) := by
  unfold roundedCutM
  rw [evalExact_bind,normalizeM_coordinates,evalExact_bind,cutM_root_eval,mass_coordinates,inflateM_eval]
  exact rounded_cut_coordinates b s _ _ ht ha hd

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense

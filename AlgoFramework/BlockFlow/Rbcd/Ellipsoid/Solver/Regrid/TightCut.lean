import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.TightRoot

/-! # One finite regridded central cut with sharp spectral growth

The existing matrix updates and finite root primitive are used
with logarithmic root precision. The two enlargements together
grow the directional allowance by at most exp(3/(n+1)^2). -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine BlockFlow.Spec
open scoped RealInnerProductSpace

variable {V : Type} {n : Nat}

def tightCutM [Inhabited V] (M : Nat) (s : Dense.Frame V n) (a : Dense.Vec V n) :
    Method (OpRet V) (Dense.Frame V n) := do
  let a' ← Dense.normalizeM a
  let s' ← Dense.cutM (shortRootM n M) s a'
  Dense.inflateM s'

theorem tightCutM_within [Inhabited V] (M : Nat) (s : Dense.Frame V n)
    (a : Dense.Vec V n) (hCost : Nat) :
    (tightCutM M s a).Within (opFee hCost)
      (7*n^2+7*n+9+(3+4*Root.rounds (rootBits n) M)) := by
  unfold tightCutM
  refine ((Dense.normalizeM_within a hCost).bind
    (m:=(6*n^2+4*n+7+(3+4*Root.rounds (rootBits n) M))+(1+n^2)) ?_).mono ?_
  · intro a'
    exact (Dense.cutM_within (shortRootM n M) s a' hCost _
      (fun t=>Root.rootM_within (rootBits n) M t hCost)).bind (fun s'=>Dense.inflateM_within s' hCost)
  · ring_nf
    omega

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Sketch: the original normalized matrix/factor identity is
-- independent of the choice of root subroutine.
theorem tightCutM_rep (b : OrthonormalBasis (Fin n) ℝ E) (M : Nat) (s : State E) (a : E)
    (ht : Transpose s.factor s.transpose) (ha : s.transpose (Dense.normalized b a) ≠ 0)
    (hd : 2 ≤ n) :
    evalExact (tightCutM M (Dense.frame b s) (Dense.coordinates b a))=
      Dense.frame b (roundedAdvance s (Dense.normalized b a) (evalExact
        (shortRootM n M (cutMass s.factor s.transpose (Dense.normalized b a))))) := by
  unfold tightCutM
  rw [evalExact_bind,Dense.normalizeM_coordinates,evalExact_bind,Dense.cutM_root_eval,
    Dense.mass_coordinates,Dense.inflateM_eval]
  exact Dense.rounded_cut_coordinates b s _ _ ht ha hd

-- Sketch: the regrid's directional enlargement spends less than
-- the remaining half inverse square budget, after the root cut.
theorem regridded_spectral (n : Nat) :
    (1+2*gamma n)*Real.exp (5/(2*((n:ℝ)+1)^2))  ≤  Real.exp (3/((n:ℝ)+1)^2) := by
  calc
    _  ≤  Real.exp (1/(16*((n:ℝ)+1)^2))*Real.exp (5/(2*((n:ℝ)+1)^2)) :=
      mul_le_mul_of_nonneg_right (regrid_spectral n) (Real.exp_pos _).le
    _ = Real.exp (1/(16*((n:ℝ)+1)^2)+5/(2*((n:ℝ)+1)^2)) := by rw [Real.exp_add]
    _  ≤  _ := by
      apply Real.exp_le_exp.mpr
      have hp : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp
      linarith

-- Sketch: combine the rounded cut containment and regrid
-- containment. The log determinant decreases as before, and
-- the spectral estimate controls the next root mass.
theorem tightCut_valid (b : OrthonormalBasis (Fin n) ℝ E)
    {s : State E} {u a : E} {r W : ℝ} (hr : 0<r) (hd : 2 ≤ n)
    (hs : s.Valid u r) (ha : a ≠ 0)
    (hc : Metric.closedBall u r ⊆ {x | ⟪a,x-s.center⟫ ≤ 0})
    (B U M : Nat) (hlo : ((2:ℝ)^B)⁻¹ ≤ r) (hW : 0 ≤ W)
    (hbound : TransposeBound s W) (hupper : W ≤ (2:ℝ)^U)
    (hM : rootCap n B U ≤ M) :
    ∃ t : State E, t.Valid u r ∧
      Dense.frame b t=decode (grid n B) (frameWords (grid n B) (gamma n)
        (evalExact (tightCutM M (Dense.frame b s) (Dense.coordinates b a)))) ∧
      |LinearMap.det t.factor| ≤ Real.exp (-1/(8*((n:ℝ)+1)))*|LinearMap.det s.factor| ∧
      TransposeBound t (Real.exp (3/((n:ℝ)+1)^2)*W) := by
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis b.toBasis
  have hd' : 2 ≤ Module.finrank ℝ E := hn ▸ hd
  let v := Dense.normalized b a
  have hv : v ≠ 0 := by
    have hh := (Dense.normalized_spec b ha (0:E)).2.1
    intro he
    change 1 ≤ ‖v‖ at hh
    rw [he,norm_zero] at hh
    norm_num at hh
  have hvcut : Metric.closedBall u r ⊆ {x | ⟪v,x-s.center⟫ ≤ 0} := by
    intro x hx
    exact (Dense.normalized_spec b ha (x-s.center)).1.mpr (hc hx)
  have hne := pullback_ne_zero hr hs hv
  let z := evalExact (shortRootM n M (cutMass s.factor s.transpose v))
  have hb' : TransposeBound s ((2:ℝ)^U) := fun x=>
    (hbound x).trans (mul_le_mul_of_nonneg_right hupper (norm_nonneg _))
  have hz : RootClose (Module.finrank ℝ E) (cutMass s.factor s.transpose v) z := by
    rw [hn]
    exact short_root_range b hr hs ha hlo hb' hM
  let t := roundedAdvance s v z
  have ht : t.Valid u r := rounded_valid hr hd' hs hv hvcut hz
  have htb := rounded_spectral (z:=z) hd' hne hW hbound
  rw [hn] at htb
  have hdet := rounded_progress (z:=z) hd' hne
  rw [hn] at hdet
  obtain ⟨w,hw,hframe,hdw,hbw⟩ := regrid_valid_grid b B hlo ht
  refine ⟨w,hw,?_,?_,?_⟩
  · rw [tightCutM_rep b M s a hs.1 hne hd]
    exact hframe
  · calc
      _  ≤  (1+2*gamma n)^n*|LinearMap.det t.factor| := hdw
      _  ≤  Real.exp (1/(8*((n:ℝ)+1)))*|LinearMap.det t.factor| :=
        mul_le_mul_of_nonneg_right (gamma_volume n) (abs_nonneg _)
      _  ≤  Real.exp (1/(8*((n:ℝ)+1)))*
          (Real.exp (-1/(4*((n:ℝ)+1)))*|LinearMap.det s.factor|) :=
        mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le
      _ = _ := by
        rw [←mul_assoc,←Real.exp_add]
        congr 2
        have hp : (n:ℝ)+1 ≠ 0 := by positivity
        field_simp
        ring
  · intro x
    calc
      _  ≤  (1+2*gamma n)*‖t.transpose x‖ := hbw x
      _  ≤  (1+2*gamma n)*(Real.exp (5/(2*((n:ℝ)+1)^2))*W*‖x‖) :=
        mul_le_mul_of_nonneg_left (htb x) (by linarith only [(gamma_small n).1])
      _ = ((1+2*gamma n)*Real.exp (5/(2*((n:ℝ)+1)^2)))*(W*‖x‖) := by ring
      _  ≤  Real.exp (3/((n:ℝ)+1)^2)*(W*‖x‖) :=
        mul_le_mul_of_nonneg_right (regridded_spectral n) (by positivity)
      _ = _ := by ring

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid

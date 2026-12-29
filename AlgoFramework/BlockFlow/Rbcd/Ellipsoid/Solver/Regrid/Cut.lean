import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.State
import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedRun

/-! # Rounded root plus covariance regrid

The second enlargement fits inside the slack of the original
root range and spends at most half the remaining volume decrease.
Thus the same public root schedule works with dyadic covariance. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine Engine.FixedGrid BlockFlow.Spec
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : Nat}

-- Sketch: retain the sharper intermediate bound already available
-- in the stretch estimate, before relaxing the factor ten to sixteen.
theorem rounded_bound_ten {s : State E} {a : E} {z B : ℝ}
    (hd : 2≤Module.finrank ℝ E) (ha : s.transpose a≠0)
    (hs : TransposeBound s B) :
    TransposeBound (roundedAdvance s a z) (10*B) := by
  have hd' : 2≤(Module.finrank ℝ E:ℝ) := by exact_mod_cast hd
  let d : ℝ := Module.finrank ℝ E
  have ⟨h0,h1⟩ := inflation_upper hd'
  intro v
  change ‖inflation d • stretch d (normal s.transpose a) (s.transpose v)‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
  calc
    _ ≤ 2*(5*‖s.transpose v‖) := mul_le_mul h1
      (stretch_upper hd' (normal_unit s.transpose ha) _) (norm_nonneg _) (by norm_num)
    _ ≤ 2*(5*(B*‖v‖)) := by gcongr; exact hs v
    _ = _ := by ring

theorem gamma_small (n : Nat) : 0≤gamma n ∧ gamma n≤1/32 := by
  unfold gamma
  constructor
  · positivity
  · have hn : (1:ℝ)≤(n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith

-- Sketch: use the exponential upper estimate before taking the
-- dimension-many determinant factors of the shape inflation.
theorem gamma_volume (n : Nat) :
    (1+2*gamma n)^n≤Real.exp (1/(8*((n:ℝ)+1))) := by
  have hg := gamma_small n
  have he : 1+2*gamma n≤Real.exp (2*gamma n) := by
    simpa only [add_comm] using Real.add_one_le_exp (2*gamma n)
  calc
    _ ≤ (Real.exp (2*gamma n))^n := pow_le_pow_left₀ (by linarith only [hg.1]) he _
    _ = Real.exp ((n:ℝ)*(2*gamma n)) := by rw [Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      unfold gamma
      have hp : 0 < (n:ℝ)+1 := by positivity
      field_simp
      nlinarith

-- Sketch: root normalization, containment of the rounded update,
-- then regrid its exact observed frame. Both inflations use only
-- the original public precision parameter, independent of the cut.
theorem cut_valid (b : OrthonormalBasis (Fin n) ℝ E)
    {s : State E} {u a : E} {r : ℝ} (hr : 0<r) (hd : 2≤n)
    (hs : s.Valid u r) (ha : a≠0)
    (hc : Metric.closedBall u r ⊆ {x | ⟪a,x-s.center⟫≤0})
    (B M i : Nat) (hlo : ((2:ℝ)^B)⁻¹≤r)
    (hbound : TransposeBound s ((2:ℝ)^(B+4*i)))
    (hM : Dense.rootExponent n B i≤M) :
    ∃ t : State E, t.Valid u r ∧
      Dense.frame b t=decode (grid n B) (frameWords (grid n B) (gamma n)
        (evalExact (Dense.roundedCutM M (Dense.frame b s) (Dense.coordinates b a)))) ∧
      |LinearMap.det t.factor|≤Real.exp (-1/(8*((n:ℝ)+1)))*|LinearMap.det s.factor| ∧
      TransposeBound t ((2:ℝ)^(B+4*(i+1))) := by
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis b.toBasis
  have hd' : 2≤Module.finrank ℝ E := hn ▸ hd
  let v := Dense.normalized b a
  have hv : v≠0 := by
    have hh := (Dense.normalized_spec b ha (0:E)).2.1
    intro he
    change 1≤‖v‖ at hh
    rw [he,norm_zero] at hh
    norm_num at hh
  have hvcut : Metric.closedBall u r ⊆ {x | ⟪v,x-s.center⟫≤0} := by
    intro x hx
    exact (Dense.normalized_spec b ha (x-s.center)).1.mpr (hc hx)
  have hne := pullback_ne_zero hr hs hv
  let z := evalExact (Root.rootM n M (cutMass s.factor s.transpose v))
  have hz : RootClose (Module.finrank ℝ E) (cutMass s.factor s.transpose v) z := by
    rw [hn]
    exact Dense.root_range b hr hs ha hlo hbound hM
  let t := roundedAdvance s v z
  have ht : t.Valid u r := rounded_valid hr hd' hs hv hvcut hz
  have htb : TransposeBound t (10*((2:ℝ)^(B+4*i))) := rounded_bound_ten hd' hne hbound
  have hdet := rounded_progress (z:=z) hd' hne
  rw [hn] at hdet
  obtain ⟨w,hw,hframe,hdw,hbw⟩ := regrid_valid_grid b B hlo ht
  refine ⟨w,hw,?_,?_,?_⟩
  · rw [Dense.roundedCutM_rep b M s a hs.1 hne hd]
    exact hframe
  · calc
      _ ≤ (1+2*gamma n)^n*|LinearMap.det t.factor| := hdw
      _ ≤ Real.exp (1/(8*((n:ℝ)+1)))*|LinearMap.det t.factor| :=
        mul_le_mul_of_nonneg_right (gamma_volume n) (abs_nonneg _)
      _ ≤ Real.exp (1/(8*((n:ℝ)+1)))*
          (Real.exp (-1/(4*((n:ℝ)+1)))*|LinearMap.det s.factor|) :=
        mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le
      _ = _ := by
        rw [←mul_assoc,←Real.exp_add]
        congr 2
        have hp : (n:ℝ)+1≠0 := by positivity
        field_simp
        ring
  · intro x
    have hg := gamma_small n
    calc
      _ ≤ (1+2*gamma n)*‖t.transpose x‖ := hbw x
      _ ≤ (1+2*gamma n)*(10*(2:ℝ)^(B+4*i)*‖x‖) :=
        mul_le_mul_of_nonneg_left (htb x) (by linarith only [hg.1])
      _ ≤ 16*(2:ℝ)^(B+4*i)*‖x‖ := by
        have hh : (1+2*gamma n)*10≤16 := by linarith only [hg.2]
        calc
          _ = ((1+2*gamma n)*10)*((2:ℝ)^(B+4*i)*‖x‖) := by ring
          _ ≤ 16*((2:ℝ)^(B+4*i)*‖x‖) := mul_le_mul_of_nonneg_right hh (by positivity)
          _ = _ := by ring
      _ = _ := by
        rw [show B+4*(i+1)=B+4*i+4 by omega,pow_add]
        ring

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid

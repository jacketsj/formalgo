import BlockFlow.Core.System
import BlockFlow.Gen.AffineCenter

/-!
# The center of the lifted system (paper Lemma 2.1), task P2

Instance of the generic barrier center (G4, `BlockFlow.Gen.AffineCenter`) for the
lifted system of `BlockFlow.Core.System`. Downstream modules use only the
statements below, phrased with `OnSlice`, `Pos`, `psi`, `residual` of `Core.System`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Center

open BlockFlow Finset

variable (I : BlockInstance)

/-- `gC` is the gradient of the total cost at every strictly positive load vector. -/
def HasCostGrad (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) : Prop :=
  ∀ z : Fin I.J → ℝ, (∀ j, 0 < z j) →
    HasFDerivAt I.totalCost (Gen.AffineCenter.dotCLM (gC z)) z

/-- The standing assumptions of one stage: `τ > 0`, `c ≥ 0`, a cost gradient and a
strictly feasible flow. -/
structure StageOK (st : I.Stage) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) : Prop where
  tau_pos : 0 < st.tau
  c_nonneg : ∀ i, 0 ≤ st.c i
  grad : HasCostGrad I gC
  strict : ∃ f, I.StrictlyFeasible f

/-- `X` is the center of stage `st`: a strictly positive point of the slice minimizing `ψ`
over all strictly positive points of the slice. -/
def IsCenter (st : I.Stage) (X : I.Coord → ℝ) : Prop :=
  I.OnSlice X ∧ I.Pos X ∧ ∀ Z, I.OnSlice Z → I.Pos Z → I.psi st X ≤ I.psi st Z

variable {I}

/-! ## Auxiliary constructions for the generic barrier problem -/

lemma P_add (I : BlockInstance) (f g : Fin I.m → ℝ) :
    I.P (f + g) = I.P f + I.P g := by
  funext j
  unfold BlockInstance.P
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma P_smul (I : BlockInstance) (a : ℝ) (f : Fin I.m → ℝ) :
    I.P (a • f) = a • I.P f := by
  funext j
  unfold BlockInstance.P
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The constraint operator `A` as a linear map. -/
def ALinear (I : BlockInstance) : (I.Coord → ℝ) →ₗ[ℝ] (I.Row → ℝ) where
  toFun := I.A
  map_add' := by
    intro X Y
    funext r
    rcases r with v | e | j
    · show I.G.inflow (I.flowOf (X + Y)) v =
          I.G.inflow (I.flowOf X) v + I.G.inflow (I.flowOf Y) v
      have hf : I.flowOf (X + Y) = I.flowOf X + I.flowOf Y := rfl
      rw [hf, I.G.inflow_add]
    · show I.flowOf (X + Y) e + I.slackOf (X + Y) e =
          (I.flowOf X e + I.slackOf X e) + (I.flowOf Y e + I.slackOf Y e)
      simp [BlockInstance.flowOf, BlockInstance.slackOf, Pi.add_apply]
      ring
    · show I.loadOf (X + Y) j - I.P (I.flowOf (X + Y)) j =
          (I.loadOf X j - I.P (I.flowOf X) j) +
            (I.loadOf Y j - I.P (I.flowOf Y) j)
      have hf : I.flowOf (X + Y) = I.flowOf X + I.flowOf Y := rfl
      have hl : I.loadOf (X + Y) j = I.loadOf X j + I.loadOf Y j := rfl
      rw [hf, P_add I, hl]
      simp only [Pi.add_apply, Pi.add_apply]
      ring
  map_smul' := by
    intro a X
    funext r
    rcases r with v | e | j
    · show I.G.inflow (I.flowOf (a • X)) v =
          a • I.G.inflow (I.flowOf X) v
      have hf : I.flowOf (a • X) = a • I.flowOf X := rfl
      rw [hf, I.G.inflow_smul]
      simp [smul_eq_mul]
    · show I.flowOf (a • X) e + I.slackOf (a • X) e =
          a • (I.flowOf X e + I.slackOf X e)
      simp [BlockInstance.flowOf, BlockInstance.slackOf, Pi.smul_apply, smul_eq_mul]
      ring
    · show I.loadOf (a • X) j - I.P (I.flowOf (a • X)) j =
          a • (I.loadOf X j - I.P (I.flowOf X) j)
      have hf : I.flowOf (a • X) = a • I.flowOf X := rfl
      have hl : I.loadOf (a • X) j = a * I.loadOf X j := rfl
      rw [hf, P_smul I, hl]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

lemma ALinear_eq_rhs_iff (I : BlockInstance) (X : I.Coord → ℝ) :
    ALinear I X = I.rhs ↔ I.OnSlice X := by
  constructor
  · intro h r
    exact congrFun h r
  · intro h
    funext r
    exact h r

/-- The load map as a linear map. -/
def loadLinear (I : BlockInstance) : (I.Coord → ℝ) →ₗ[ℝ] (Fin I.J → ℝ) where
  toFun := I.loadOf
  map_add' := by
    intro X Y
    funext j
    rfl
  map_smul' := by
    intro a X
    funext j
    rfl

/-- The load map as a continuous linear map. -/
noncomputable def loadCLM (I : BlockInstance) :
    (I.Coord → ℝ) →L[ℝ] (Fin I.J → ℝ) :=
  (loadLinear I).toContinuousLinearMap

lemma loadCLM_apply (I : BlockInstance) (X : I.Coord → ℝ) :
    loadCLM I X = I.loadOf X := by
  simp [loadCLM, loadLinear]

/-- The coordinatewise gradient of `G = τ C(z) + cᵀ X`. -/
def gradG (I : BlockInstance) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (X : I.Coord → ℝ) : I.Coord → ℝ
  | .inl e => st.c (.inl e)
  | .inr (.inl e) => st.c (.inr (.inl e))
  | .inr (.inr j) => st.tau * gC (I.loadOf X) j + st.c (.inr (.inr j))

lemma convex_nonneg (J : ℕ) : Convex ℝ (Nonneg J) := by
  have h : Nonneg J = Set.pi Set.univ (fun _ : Fin J => Set.Ici (0 : ℝ)) := by
    ext x
    simp [Nonneg, Pi.le_def]
  rw [h]
  exact convex_pi (fun _ _ => convex_Ici (0 : ℝ))

lemma convexOn_finset_sum_fun {E : Type*} [AddCommMonoid E] [SMul ℝ E] {ι : Type*}
    (s : Finset ι) {S : Set E} (hs : Convex ℝ S) (f : ι → E → ℝ)
    (hf : ∀ b ∈ s, ConvexOn ℝ S (f b)) :
    ConvexOn ℝ S (fun x => ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact convexOn_const 0 hs
  | insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hrest : ConvexOn ℝ S (fun x => ∑ b ∈ s, f b x) :=
        ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      have hfun : (fun x => ∑ b ∈ insert a s, f b x) =
          f a + (fun x => ∑ b ∈ s, f b x) := by
        funext x
        simp [Finset.sum_insert ha]
      rw [hfun]
      exact hfa.add hrest

lemma totalCost_convex (I : BlockInstance) : ConvexOn ℝ (Nonneg I.J) I.totalCost := by
  have h := convexOn_finset_sum_fun (Finset.univ : Finset (Fin I.K)) (convex_nonneg I.J)
    (fun B z => I.cost B z) (fun B _ => I.cost_convex B)
  change ConvexOn ℝ (Nonneg I.J) (fun z => ∑ B, I.cost B z)
  exact h

lemma totalCost_continuous (I : BlockInstance) :
    ContinuousOn I.totalCost (Nonneg I.J) := by
  unfold BlockInstance.totalCost
  have h := continuousOn_finsetSum (Finset.univ : Finset (Fin I.K))
    (fun B _ => I.cost_continuous B)
  simpa using h

lemma Gval_convex (I : BlockInstance) (st : I.Stage) (htau : 0 < st.tau) :
    ConvexOn ℝ (Gen.AffineCenter.nonnegOrthant I.Coord) (I.Gval st) := by
  have htc : ConvexOn ℝ (Nonneg I.J) I.totalCost := totalCost_convex I
  have hcomp : ConvexOn ℝ ((loadLinear I) ⁻¹' Nonneg I.J)
      (I.totalCost ∘ I.loadOf) :=
    htc.comp_linearMap (loadLinear I)
  have hsub : Gen.AffineCenter.nonnegOrthant I.Coord ⊆ (loadLinear I) ⁻¹' Nonneg I.J := by
    intro X hX j
    exact hX (.inr (.inr j))
  have hconv1 : ConvexOn ℝ (Gen.AffineCenter.nonnegOrthant I.Coord)
      (fun X => I.totalCost (I.loadOf X)) :=
    hcomp.subset hsub (Gen.AffineCenter.convex_nonnegOrthant (ι := I.Coord))
  have hconv_tau : ConvexOn ℝ (Gen.AffineCenter.nonnegOrthant I.Coord)
      (fun X => st.tau * I.totalCost (I.loadOf X)) := by
    have h := ConvexOn.smul (c := st.tau) htau.le hconv1
    simpa [smul_eq_mul] using h
  have hconv_lin : ConvexOn ℝ (Gen.AffineCenter.nonnegOrthant I.Coord)
      (fun X : I.Coord → ℝ => ∑ i, st.c i * X i) := by
    have h := (Gen.AffineCenter.dotCLM st.c).toLinearMap.convexOn
      (Gen.AffineCenter.convex_nonnegOrthant (ι := I.Coord))
    change ConvexOn ℝ (Gen.AffineCenter.nonnegOrthant I.Coord)
      (fun X : I.Coord → ℝ => Gen.AffineCenter.dotCLM st.c X) at h
    simp_rw [Gen.AffineCenter.dotCLM_apply] at h
    exact h
  have hadd := hconv_tau.add hconv_lin
  have hfun : ((fun X : I.Coord → ℝ => st.tau * I.totalCost (I.loadOf X)) +
      (fun X : I.Coord → ℝ => ∑ i, st.c i * X i)) = I.Gval st := by
    funext X
    simp [BlockInstance.Gval]
  rw [hfun] at hadd
  exact hadd

lemma Gval_continuous (I : BlockInstance) (st : I.Stage) :
    ContinuousOn (I.Gval st) (Gen.AffineCenter.nonnegOrthant I.Coord) := by
  have htc : ContinuousOn I.totalCost (Nonneg I.J) := totalCost_continuous I
  have hload_cont : Continuous (fun X : I.Coord → ℝ => I.loadOf X) :=
    (loadLinear I).continuous_of_finiteDimensional
  have hload_maps : Set.MapsTo I.loadOf (Gen.AffineCenter.nonnegOrthant I.Coord)
      (Nonneg I.J) := by
    intro X hX j
    exact hX (.inr (.inr j))
  have hcomp : ContinuousOn (fun X : I.Coord → ℝ => I.totalCost (I.loadOf X))
      (Gen.AffineCenter.nonnegOrthant I.Coord) :=
    htc.comp hload_cont.continuousOn hload_maps
  have htau : ContinuousOn (fun X : I.Coord → ℝ => st.tau * I.totalCost (I.loadOf X))
      (Gen.AffineCenter.nonnegOrthant I.Coord) :=
    hcomp.const_mul st.tau
  have hlin : ContinuousOn (fun X : I.Coord → ℝ => ∑ i, st.c i * X i)
      (Gen.AffineCenter.nonnegOrthant I.Coord) := by
    have hcont : Continuous (fun X : I.Coord → ℝ => ∑ i, st.c i * X i) := by
      exact (Gen.AffineCenter.dotCLM st.c).continuous.congr
        (fun X => by simp [Gen.AffineCenter.dotCLM_apply])
    exact hcont.continuousOn
  have hadd := htau.add hlin
  have hfun : ((fun X : I.Coord → ℝ => st.tau * I.totalCost (I.loadOf X)) +
      (fun X : I.Coord → ℝ => ∑ i, st.c i * X i)) = I.Gval st := by
    funext X
    simp [BlockInstance.Gval]
  rw [hfun] at hadd
  exact hadd

lemma Gval_hasGrad (I : BlockInstance) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (hgrad : HasCostGrad I gC) :
    ∀ X ∈ Gen.AffineCenter.posOrthant I.Coord,
      Gen.AffineCenter.HasGradient (I.Gval st) (gradG I gC st X) X := by
  intro X hX
  have hzpos : ∀ j, 0 < I.loadOf X j := fun j => hX (.inr (.inr j))
  have htc_grad := hgrad (I.loadOf X) hzpos
  have hload_deriv : HasFDerivAt (fun Y : I.Coord → ℝ => I.loadOf Y) (loadCLM I) X := by
    have h := (loadCLM I).hasFDerivAt (x := X)
    simpa [loadCLM_apply] using h
  have hcomp := htc_grad.comp X hload_deriv
  have hscaled := hcomp.const_mul st.tau
  have hlin : HasFDerivAt (fun Y : I.Coord → ℝ => ∑ i, st.c i * Y i)
      (Gen.AffineCenter.dotCLM st.c) X := by
    have h := (Gen.AffineCenter.dotCLM st.c).hasFDerivAt (x := X)
    change HasFDerivAt (fun Y : I.Coord → ℝ => Gen.AffineCenter.dotCLM st.c Y)
      (Gen.AffineCenter.dotCLM st.c) X at h
    simp_rw [Gen.AffineCenter.dotCLM_apply] at h
    exact h
  have hsum := hscaled.add hlin
  have hsplit_coord : ∀ (f : I.Coord → ℝ),
      ∑ i : I.Coord, f i =
        (∑ e : Fin I.m, f (Sum.inl e)) +
        ((∑ e : Fin I.m, f (Sum.inr (Sum.inl e))) +
          ∑ j : Fin I.J, f (Sum.inr (Sum.inr j))) := by
    intro f
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hderiv : (st.tau •
        ((Gen.AffineCenter.dotCLM (gC (I.loadOf X))).comp (loadCLM I))) +
        Gen.AffineCenter.dotCLM st.c =
      Gen.AffineCenter.dotCLM (gradG I gC st X) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Gen.AffineCenter.dotCLM_apply, smul_eq_mul, loadCLM_apply, BlockInstance.loadOf]
    rw [hsplit_coord (fun i => st.c i * v i),
      hsplit_coord (fun i => gradG I gC st X i * v i)]
    simp only [gradG]
    rw [Finset.mul_sum]
    have hsum_rewrite : (∑ j : Fin I.J,
        st.tau * (gC (I.loadOf X) j * v (Sum.inr (Sum.inr j)))) =
        ∑ j : Fin I.J,
        st.tau * gC (I.loadOf X) j * v (Sum.inr (Sum.inr j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum_rewrite]
    simp_rw [add_mul, Finset.sum_add_distrib]
    ring
  rw [hderiv] at hsum
  unfold Gen.AffineCenter.HasGradient
  have hsum' : HasFDerivAt
      ((fun y : I.Coord → ℝ => st.tau * I.totalCost (I.loadOf y)) +
        (fun Y : I.Coord → ℝ => ∑ i, st.c i * Y i))
      (Gen.AffineCenter.dotCLM (gradG I gC st X)) X := by
    simpa only [Function.comp_def] using hsum
  have hfun : ((fun y : I.Coord → ℝ => st.tau * I.totalCost (I.loadOf y)) +
      (fun Y : I.Coord → ℝ => ∑ i, st.c i * Y i)) = I.Gval st := by
    funext Y
    simp [BlockInstance.Gval]
  rw [hfun] at hsum'
  exact hsum' 

lemma Gval_nonneg (I : BlockInstance) (st : I.Stage) (htau : 0 < st.tau)
    (hc : ∀ i, 0 ≤ st.c i) {X : I.Coord → ℝ} (hX0 : ∀ i, 0 ≤ X i) :
    0 ≤ I.Gval st X := by
  unfold BlockInstance.Gval BlockInstance.totalCost
  have hload_nonneg : ∀ j, 0 ≤ I.loadOf X j := fun j => hX0 (.inr (.inr j))
  have hcost : 0 ≤ ∑ B, I.cost B (I.loadOf X) := by
    apply Finset.sum_nonneg
    intro B _
    exact I.cost_nonneg B (I.loadOf X) hload_nonneg
  have hlin : 0 ≤ ∑ i, st.c i * X i := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hc i) (hX0 i)
  have htau : 0 ≤ st.tau * ∑ B, I.cost B (I.loadOf X) :=
    mul_nonneg htau.le hcost
  linarith

lemma slice_bounded (I : BlockInstance) :
    Bornology.IsBounded (Gen.AffineCenter.feasibleSet (ALinear I) I.rhs) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  let Bcap : ℝ := ∑ e, I.cap e
  let Bload : ℝ := ∑ e, I.coeff e * I.cap e
  let B : ℝ := max Bcap Bload
  have hcap_pos : ∀ e, 0 < I.cap e := by
    intro e
    unfold BlockInstance.cap
    linarith [I.lower_lt_upper e]
  have hcap_nonneg : ∀ e, 0 ≤ I.cap e := fun e => (hcap_pos e).le
  have hBcap_nonneg : 0 ≤ Bcap := Finset.sum_nonneg (fun e _ => hcap_nonneg e)
  have hBload_nonneg : 0 ≤ Bload :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (le_of_lt (I.coeff_pos e)) (hcap_nonneg e))
  have hB_nonneg : 0 ≤ B := le_trans hBcap_nonneg (le_max_left _ _)
  refine ⟨B, fun X hX => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg hB_nonneg]
  intro i
  have hX0 : ∀ i, 0 ≤ X i := hX.2
  have hAX : I.A X = I.rhs := hX.1
  have hflow_le_cap : ∀ e, I.flowOf X e ≤ I.cap e := by
    intro e
    have hcap_eq : I.flowOf X e + I.slackOf X e = I.cap e := by
      have h := congrFun hAX (.inr (.inl e))
      simpa [BlockInstance.A, BlockInstance.rhs] using h
    have hslack : 0 ≤ I.slackOf X e := hX0 (.inr (.inl e))
    linarith
  rcases i with e | e | j
  · have hflow_le : X (.inl e) ≤ I.cap e := by
      simpa [BlockInstance.flowOf] using hflow_le_cap e
    rw [Real.norm_eq_abs, abs_of_nonneg (hX0 (.inl e))]
    exact le_trans hflow_le (le_trans
      (Finset.single_le_sum (fun e _ => hcap_nonneg e) (Finset.mem_univ e))
      (le_max_left _ _))
  · have hcap_eq : I.flowOf X e + I.slackOf X e = I.cap e := by
      have h := congrFun hAX (.inr (.inl e))
      simpa [BlockInstance.A, BlockInstance.rhs] using h
    have hflow : 0 ≤ I.flowOf X e := hX0 (.inl e)
    have hslack_le : X (.inr (.inl e)) ≤ I.cap e := by
      have hs : I.slackOf X e = X (.inr (.inl e)) := rfl
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (hX0 (.inr (.inl e)))]
    exact le_trans hslack_le (le_trans
      (Finset.single_le_sum (fun e _ => hcap_nonneg e) (Finset.mem_univ e))
      (le_max_left _ _))
  · have hload_eq : I.loadOf X j = I.P (I.flowOf X) j := by
      have h := congrFun hAX (.inr (.inr j))
      simpa [BlockInstance.A, BlockInstance.rhs] using sub_eq_zero.mp h
    have hload_bound : I.P (I.flowOf X) j ≤ Bload := by
      unfold BlockInstance.P
      calc
        (∑ e with I.group e = j, I.coeff e * I.flowOf X e)
            ≤ ∑ e with I.group e = j, I.coeff e * I.cap e := by
              refine Finset.sum_le_sum fun e _ => ?_
              exact mul_le_mul_of_nonneg_left (hflow_le_cap e) (le_of_lt (I.coeff_pos e))
        _ ≤ ∑ e, I.coeff e * I.cap e := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
              intro e _ _
              exact mul_nonneg (le_of_lt (I.coeff_pos e)) (hcap_nonneg e)
    have hXle : X (.inr (.inr j)) ≤ Bload := by
      change I.loadOf X j ≤ Bload
      rw [hload_eq]
      exact hload_bound
    rw [Real.norm_eq_abs, abs_of_nonneg (hX0 (.inr (.inr j)))]
    exact le_trans hXle (le_max_right _ _)

lemma pos_feasible (I : BlockInstance)
    (hstrict : ∃ f, I.StrictlyFeasible f) :
    (Gen.AffineCenter.posFeasibleSet (ALinear I) I.rhs).Nonempty := by
  rcases hstrict with ⟨f, hf⟩
  let X := I.mkCoord (fun e => f e - I.lower e) (fun e => I.upper e - f e) (I.load f)
  refine ⟨X, ?_, ?_⟩
  · have hf' : I.Feasible f :=
      ⟨fun e => ⟨le_of_lt (hf.1 e).1, le_of_lt (hf.1 e).2⟩, hf.2⟩
    have hslice : I.OnSlice X := I.onSlice_of_feasible hf'
    funext r
    exact hslice r
  · intro i
    rcases i with e | e | j
    · change 0 < f e - I.lower e
      linarith [(hf.1 e).1]
    · change 0 < I.upper e - f e
      linarith [(hf.1 e).2]
    · change 0 < I.load f j
      unfold BlockInstance.load
      rcases I.group_nonempty j with ⟨e0, he0⟩
      have hmem : e0 ∈ Finset.univ.filter (fun e : Fin I.m => I.group e = j) := by
        simp [he0]
      have hnonneg : ∀ e ∈ Finset.univ.filter (fun e : Fin I.m => I.group e = j),
          0 ≤ I.coeff e * (f e - I.lower e) := by
        intro e _
        exact mul_nonneg (le_of_lt (I.coeff_pos e)) (sub_nonneg.mpr (le_of_lt (hf.1 e).1))
      have hpos : 0 < I.coeff e0 * (f e0 - I.lower e0) :=
        mul_pos (I.coeff_pos e0) (sub_pos.mpr (hf.1 e0).1)
      exact Finset.sum_pos' hnonneg ⟨e0, hmem, hpos⟩

/-- The barrier problem instantiated at the lifted system of stage `st`. -/
noncomputable def barrierProblem (I : BlockInstance) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (h : StageOK I st gC) :
    Gen.AffineCenter.BarrierProblem I.Coord I.Row where
  A := ALinear I
  b := I.rhs
  k := I.mult
  G := I.Gval st
  gG := gradG I gC st
  hk := I.mult_pos
  hG_convex := Gval_convex I st h.tau_pos
  hG_continuous := Gval_continuous I st
  hG_grad := Gval_hasGrad I st gC h.grad
  hslice_bounded := slice_bounded I
  hpos_feasible := pos_feasible I h.strict

lemma isCenter_iff (I : BlockInstance) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (h : StageOK I st gC) (X : I.Coord → ℝ) :
    IsCenter I st X ↔ Gen.AffineCenter.IsCenter (barrierProblem I st gC h) X := by
  have hpsi : ∀ Y : I.Coord → ℝ,
      Gen.AffineCenter.psi I.mult (I.Gval st) Y = I.psi st Y := by
    intro Y
    simp [Gen.AffineCenter.psi, BlockInstance.psi]
  unfold IsCenter Gen.AffineCenter.IsCenter Gen.AffineCenter.posFeasibleSet
    Gen.AffineCenter.posOrthant
  simp only [Set.mem_setOf_eq, barrierProblem]
  constructor
  · rintro ⟨hslice, hpos, hmin⟩
    refine ⟨⟨(ALinear_eq_rhs_iff I X).mpr hslice, fun i => hpos i⟩, ?_⟩
    intro Z hZ
    rw [hpsi X, hpsi Z]
    exact hmin Z ((ALinear_eq_rhs_iff I Z).mp hZ.1) hZ.2
  · rintro ⟨⟨hfeas, hpos⟩, hmin⟩
    refine ⟨(ALinear_eq_rhs_iff I X).mp hfeas, fun i => hpos i, ?_⟩
    intro Z hZ hZpos
    rw [← hpsi X, ← hpsi Z]
    exact hmin Z ⟨(ALinear_eq_rhs_iff I Z).mpr hZ, fun i => hZpos i⟩

lemma transpose_ALinear (I : BlockInstance) (y : I.Row → ℝ) :
    Gen.AffineCenter.transpose (ALinear I) y = I.AT y := by
  funext i
  have hsum : ∀ X : I.Coord → ℝ,
      ∑ j, Gen.AffineCenter.transpose (ALinear I) y j * X j =
        ∑ j, I.AT y j * X j := by
    intro X
    rw [Gen.AffineCenter.transpose_pairing, I.pairing_AT]
    rfl
  have h := hsum (Pi.single i (1 : ℝ))
  simpa [Pi.single_apply] using h

lemma gradPsi_barrier (I : BlockInstance) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (h : StageOK I st gC) (X : I.Coord → ℝ) :
    Gen.AffineCenter.gradPsi I.mult (gradG I gC st) X = I.gradPsi gC st X := by
  funext i
  rcases i with e | e | j
  · simp [Gen.AffineCenter.gradPsi, BlockInstance.gradPsi, gradG, BlockInstance.mult]
  · simp [Gen.AffineCenter.gradPsi, BlockInstance.gradPsi, gradG, BlockInstance.mult]
  · simp [Gen.AffineCenter.gradPsi, BlockInstance.gradPsi, gradG, BlockInstance.mult]

-- Sketch: Build `Gen.AffineCenter.BarrierProblem I.Coord I.Row` with `A` = `I.A` as a
-- linear map (linearity: unfold `A`, `inflow_add`, `inflow_smul`, `P` linear), `b = I.rhs`,
-- `k = I.mult` (`mult_pos`), `G = I.Gval st`, `gG X` = the coordinatewise gradient
-- `(c_i)` on flows/slacks and `τ gC(z)_j + c_j` on loads. Convexity: totalCost is convex on
-- `Nonneg J` (sum of `cost_convex`), loadOf is linear and maps the orthant into `Nonneg J`,
-- plus a linear term. Continuity likewise. Gradient: chain rule (`HasFDerivAt.comp`) with
-- `StageOK.grad` at `loadOf X > 0`. Boundedness: on the slice `0 ≤ f, s` with `f + s = cap`,
-- so `f, s ≤ cap`, and `z = P f ≤ Σ coeff·cap` (`Metric.isBounded_iff_subset_closedBall`
-- with a sup-norm bound). Positive point: from `StageOK.strict` and `onSlice_of_feasible`
-- (strict inequalities give positivity; loads are positive since groups are nonempty and
-- coefficients positive). Then `IsCenter` here ↔ `Gen.AffineCenter.IsCenter` (unfold;
-- `psi` agrees). Apply `Gen.AffineCenter.exists_unique_center`.
/-- Paper Lemma 2.1: the center exists and is unique. -/
theorem exists_unique_center {st : I.Stage} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    (h : StageOK I st gC) : ∃! X, IsCenter I st X := by
  obtain ⟨X, hX, huniq⟩ :=
    Gen.AffineCenter.exists_unique_center (barrierProblem I st gC h)
  refine ⟨X, (isCenter_iff I st gC h X).mpr hX, ?_⟩
  intro Y hY
  exact huniq Y ((isCenter_iff I st gC h Y).mp hY)

-- Sketch: Same `BarrierProblem` as above; `Gen.AffineCenter.center_kkt` gives `y` with
-- `gradPsi = transpose A y`. Identify `transpose A y` with `I.AT y` coordinatewise
-- (`Gen.AffineCenter.transpose_pairing` against basis vectors and `I.pairing_AT`, or unfold
-- both on `Pi.single`), and the generic `gradPsi` with `I.gradPsi gC st X`.
/-- Paper Lemma 2.1: the center has prices `y*` with `∇ψ(X*) = Aᵀ y*`, i.e. zero residual. -/
theorem center_prices {st : I.Stage} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    (h : StageOK I st gC) {X : I.Coord → ℝ} (hX : IsCenter I st X) :
    ∃ y : I.Row → ℝ, ∀ i, I.residual gC st X y i = 0 := by
  have hX' : Gen.AffineCenter.IsCenter (barrierProblem I st gC h) X :=
    (isCenter_iff I st gC h X).mp hX
  obtain ⟨y, hy⟩ := Gen.AffineCenter.center_kkt (barrierProblem I st gC h) hX'
  refine ⟨y, fun i => ?_⟩
  have hgi : Gen.AffineCenter.gradPsi I.mult (gradG I gC st) X i = I.gradPsi gC st X i :=
    congrFun (gradPsi_barrier I st gC h X) i
  have htr : Gen.AffineCenter.transpose (ALinear I) y i = I.AT y i :=
    congrFun (transpose_ALinear I y) i
  have hy' : Gen.AffineCenter.gradPsi I.mult (gradG I gC st) X =
      Gen.AffineCenter.transpose (ALinear I) y := by
    simpa [barrierProblem] using hy
  have hres : I.gradPsi gC st X i = I.AT y i := by
    have hfun := congrFun hy' i
    rw [hgi, htr] at hfun
    exact hfun
  simp only [BlockInstance.residual]
  exact sub_eq_zero.mpr hres

-- Sketch: `Gen.AffineCenter.center_variational` for the same problem; `Σ k = I.nu`
-- (`I.sum_mult`).
/-- Paper Lemma 2.1: `G(X*) + Σ k_i Z_i / X*_i ≤ G(Z) + ν` for every `Z ≥ 0` on the slice. -/
theorem center_variational {st : I.Stage} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    (h : StageOK I st gC) {X : I.Coord → ℝ} (hX : IsCenter I st X)
    {Z : I.Coord → ℝ} (hZ : I.OnSlice Z) (hZ0 : ∀ i, 0 ≤ Z i) :
    I.Gval st X + ∑ i, I.mult i * Z i / X i ≤ I.Gval st Z + I.nu := by
  have hX' : Gen.AffineCenter.IsCenter (barrierProblem I st gC h) X :=
    (isCenter_iff I st gC h X).mp hX
  have hZ' : Z ∈ Gen.AffineCenter.feasibleSet (barrierProblem I st gC h).A
      (barrierProblem I st gC h).b := by
    refine ⟨?_, ?_⟩
    · change ALinear I Z = I.rhs
      funext r
      exact hZ r
    · exact hZ0
  have hvar := Gen.AffineCenter.center_variational (barrierProblem I st gC h) hX' hZ'
  have hnu : ∑ i, I.mult i = I.nu := I.sum_mult
  simpa [barrierProblem, hnu] using hvar

-- Sketch: From `center_variational`: `mult i * Z i / X i ≤ Gval Z + ν − Gval X` and
-- `Gval X ≥ 0` (τ > 0, totalCost ≥ 0 on loads ≥ 0 via `cost_nonneg`, c ≥ 0, X > 0); the
-- other summands are ≥ 0. Rearrange with `div_le_iff₀` (denominator ≥ ν > 0 when m > 0;
-- if `I.m = 0` then `Coord` has only load coordinates of empty groups — impossible by
-- `group_nonempty` unless `J = 0`, so `Coord` is empty and the claim is vacuous).
/-- Coordinate lower bound (paper §2, "center coordinates are at least inverse
polynomial"): for any strictly positive `Z` on the slice,
`X*_i ≥ k_i Z_i / (G(Z) + ν)`. -/
theorem center_lower {st : I.Stage} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    (h : StageOK I st gC) {X : I.Coord → ℝ} (hX : IsCenter I st X)
    {Z : I.Coord → ℝ} (hZ : I.OnSlice Z) (hZpos : I.Pos Z) (i : I.Coord) :
    I.mult i * Z i / (I.Gval st Z + I.nu) ≤ X i := by
  have hXpos : I.Pos X := hX.2.1
  have hZ0 : ∀ j, 0 ≤ Z j := fun j => (hZpos j).le
  have hvar := center_variational h hX hZ hZ0
  have hGX : 0 ≤ I.Gval st X :=
    Gval_nonneg I st h.tau_pos h.c_nonneg (fun j => (hXpos j).le)
  have hterm_nonneg : ∀ j, 0 ≤ I.mult j * Z j / X j := by
    intro j
    exact div_nonneg (mul_nonneg (I.mult_pos j).le (hZ0 j)) (hXpos j).le
  have hterm_le_sum : I.mult i * Z i / X i ≤ ∑ j, I.mult j * Z j / X j :=
    Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ i)
  have hsum_le : ∑ j, I.mult j * Z j / X j ≤ I.Gval st Z + I.nu := by
    linarith
  have hterm_le_D : I.mult i * Z i / X i ≤ I.Gval st Z + I.nu :=
    le_trans hterm_le_sum hsum_le
  have hterm_pos : 0 < I.mult i * Z i / X i :=
    div_pos (mul_pos (I.mult_pos i) (hZpos i)) (hXpos i)
  have hDpos : 0 < I.Gval st Z + I.nu := lt_of_lt_of_le hterm_pos hterm_le_D
  have hXipos : 0 < X i := hXpos i
  have hmul := (div_le_iff₀ hXipos).mp hterm_le_D
  rw [div_le_iff₀ hDpos]
  calc I.mult i * Z i ≤ (I.Gval st Z + I.nu) * X i := hmul
    _ = X i * (I.Gval st Z + I.nu) := by ring

end BlockFlow.Ipm.Center

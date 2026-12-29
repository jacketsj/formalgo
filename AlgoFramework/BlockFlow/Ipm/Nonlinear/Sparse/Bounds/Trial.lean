import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Boundary
import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Block

/-! # Uniform guarded trial allowance

The checked step count pays every tick. The separate block
cap divides that count by the block width. Combining them
with the weighted tree and boundary fees gives the sparse
near-linear bound even on poor hierarchy samples.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse.Bounds

open BlockFlow.Gen Driver Raw Cache Size

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Raw.Job d a)

local notation "S" => systemFor j
local notation "ell" => (scaleBits d.R : ℝ)
local notation "k" => (width I : ℝ)
local notation "rho" => (d.L / Real.sqrt d.ε)
local notation "C" => hierarchyTrialConstant a

theorem ratio_one : 1 ≤ rho := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 d.eps_pos),one_mul]
  exact (Real.sqrt_le_one.mpr d.eps_le).trans d.curvature.1

theorem ell_one : 1 ≤ ell := by exact_mod_cast scaleBits_pos d.data.two_le

theorem hierarchyConstant_nonneg (a : ℕ) : 0 ≤ hierarchyTrialConstant a := by
  unfold hierarchyTrialConstant trialConstant
  positivity

theorem trial_steps_bound :
    (Raw.steps d a j : ℝ) ≤ 3*C*((I.m : ℝ)*k)*rho*ell^24 := by
  have hs := (step_test d a _).mp j.fits.steps
  have hn : (I.n : ℝ)+I.m ≤ 3*I.m := by
    have hm : 1 ≤ I.m := by exact_mod_cast d.edges
    exact_mod_cast (show I.n + I.m ≤ 3*I.m by have := Work.size_le d.connected hm; omega)
  have hC := hierarchyConstant_nonneg a
  have hρ : 0 ≤ rho := zero_le_one.trans (ratio_one (d := d))
  calc
    _ ≤ stepScale d a / Real.sqrt d.ε := hs
    _ = C*((I.n : ℝ)+I.m)*k*rho*ell^24 := by unfold stepScale; ring
    _ ≤ C*(3*I.m)*k*rho*ell^24 := by gcongr
    _ = _ := by ring

theorem trial_blocks_bound :
    (Raw.blocks d a j : ℝ) ≤ 24*C*(I.m : ℝ)*rho*ell^24 := by
  have hk : 0 < k := Raw.width_pos I
  have hstep := trial_steps_bound j
  unfold Raw.blocks Cap.limit
  calc
    _ ≤ 4*(Raw.steps d a j : ℝ)*(2/k) := Nat.floor_le (by positivity)
    _ ≤ 4*(3*C*((I.m : ℝ)*k)*rho*ell^24)*(2/k) := by gcongr
    _ = _ := by field_simp; ring

noncomputable def trialCoefficient (a : ℕ) : ℝ :=
  boundaryCoefficient a+3*hierarchyTrialConstant a*tickCoefficient a+
    24*hierarchyTrialConstant a*blockCoefficient a

theorem trialCoefficient_nonneg (a : ℕ) : 0 ≤ trialCoefficient a := by
  unfold trialCoefficient
  positivity [hierarchyConstant_nonneg a]

theorem oneTrial_eq (hCost T : ℕ) :
    oneTrial j hCost T =
      boundaryFee (S).N (S).p (S).q (2*cutOverlap d.R+1) hCost T+
      Raw.steps d a j*(1+selectionFee (S).p (S).q (S).q+priceFee (S).p (S).q hCost)+
      Raw.blocks d a j*rawBlockFee (S).p (S).q (width I) (2*cutOverlap d.R+1)
        (Work.bitBudget d a) hCost T := by
  unfold oneTrial trialFee boundaryFee Raw.steps
  ring

theorem oneTrial_le (hCost T : ℕ) (hH : hCost ≤ Work.bitBudget d a) :
    (oneTrial j hCost T : ℝ) ≤ trialCoefficient a * (mass I T : ℝ) * rho * ell^26 := by
  let M : ℝ := mass I T
  let w : ℝ := (I.m : ℝ)*k
  let b : ℝ := boundaryFee (S).N (S).p (S).q (2*cutOverlap d.R+1) hCost T
  let t : ℝ := 1+selectionFee (S).p (S).q (S).q+priceFee (S).p (S).q hCost
  let f : ℝ := rawBlockFee (S).p (S).q (width I) (2*cutOverlap d.R+1)
    (Work.bitBudget d a) hCost T
  have hρ := ratio_one (d := d)
  have he := ell_one (d := d)
  have hC := hierarchyConstant_nonneg a
  have hB : b ≤ (boundaryCoefficient a : ℝ)*M*ell^2 := by
    unfold b M
    exact_mod_cast boundary_le j hCost T hH
  have hT : w*t ≤ (tickCoefficient a : ℝ)*M*ell := by
    unfold w t M
    exact_mod_cast tick_weighted_le j hCost T hH
  have hF : (I.m : ℝ)*f ≤ (blockCoefficient a : ℝ)*M*ell^2 := by
    unfold f M
    exact_mod_cast block_weighted_le j hCost T hH
  have hb : b ≤ (boundaryCoefficient a : ℝ)*M*rho*ell^26 := calc
    _ ≤ (boundaryCoefficient a : ℝ)*M*ell^2 := hB
    _ ≤ (boundaryCoefficient a : ℝ)*M*ell^26 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he (by decide)) (by positivity)
    _ ≤ (boundaryCoefficient a : ℝ)*M*rho*ell^26 := by
      rw [show (boundaryCoefficient a : ℝ)*M*rho*ell^26 =
        ((boundaryCoefficient a : ℝ)*M*ell^26)*rho by ring]
      have hM : 0 ≤ M := Nat.cast_nonneg _
      exact le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) (pow_nonneg (zero_le_one.trans he) _)) hρ
  have ht : (Raw.steps d a j : ℝ)*t ≤ 3*C*tickCoefficient a*M*rho*ell^26 := calc
    _ ≤ (3*C*w*rho*ell^24)*t :=
      mul_le_mul_of_nonneg_right (trial_steps_bound j) (by unfold t; positivity)
    _ = (3*C*rho*ell^24)*(w*t) := by ring
    _ ≤ (3*C*rho*ell^24)*((tickCoefficient a : ℝ)*M*ell) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ = 3*C*tickCoefficient a*M*rho*ell^25 := by ring
    _ ≤ _ := by
      gcongr
      decide
  have hf : (Raw.blocks d a j : ℝ)*f ≤ 24*C*blockCoefficient a*M*rho*ell^26 := calc
    _ ≤ (24*C*(I.m : ℝ)*rho*ell^24)*f :=
      mul_le_mul_of_nonneg_right (trial_blocks_bound j) (by unfold f; positivity)
    _ = (24*C*rho*ell^24)*((I.m : ℝ)*f) := by ring
    _ ≤ (24*C*rho*ell^24)*((blockCoefficient a : ℝ)*M*ell^2) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by ring
  rw [oneTrial_eq]
  push_cast
  change b+(Raw.steps d a j : ℝ)*t+(Raw.blocks d a j : ℝ)*f ≤ _
  exact (add_le_add (add_le_add hb ht) hf).trans_eq (by unfold trialCoefficient M; ring)

end BlockFlow.Ipm.Nonlinear.Sparse.Bounds

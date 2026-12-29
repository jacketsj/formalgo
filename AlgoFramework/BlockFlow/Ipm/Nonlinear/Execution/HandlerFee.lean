import BlockFlow.Ipm.Nonlinear.Execution.Funded
import BlockFlow.Ipm.Nonlinear.Execution.Gate

/-! # A common allowance for the numerical refinement handler

The inspection and two numerical setup passes are lower-order work.
The actual funded sparse retry allowance supplies the largest power of
the scale logarithm. Empty declared blocks are covered by the mass
and the public block exponent used in the sampling alphabet.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Gen Driver Raw Adaptive Parameters Sparse.Bounds

variable {I : BlockInstance}

/-- The complete scalar allowance of one guarded numerical action,
excluding the separately billed hierarchy sample. -/
noncomputable def inspectedFee (d : Problem I) (a T : Nat) : Nat :=
  gateFee I.m I.K (cutDegree a) (Tape.blockExponent I) (scaleBits d.R)+
    fundedFee d a T+inspectFee d

/-- Input-independent coefficient at fixed failure exponent. -/
noncomputable def handlerCoefficient (a : Nat) : ℝ :=
  stepCoefficient a + 200000*(cutDegree a+1:ℝ) + 4*Work.precisionFactor a + 4000

theorem handlerCoefficient_nonneg (a : Nat) : 0 ≤ handlerCoefficient a := by
  unfold handlerCoefficient
  positivity [stepCoefficient_nonneg a]

variable (d : Problem I) (a T : Nat)

local notation "M" => (mass I T : ℝ)
local notation "ell" => (scaleBits d.R : ℝ)
local notation "rho" => (d.L / Real.sqrt d.ε)
local notation "W" => ((Tape.blockExponent I : ℝ)+1)

-- Sketch: The mass contains at least one unit per edge and per
-- declared block, even when the local callback has zero fee.
theorem edge_block_le_mass : (I.m+I.K:ℝ) ≤ M := by
  have h : I.m+I.K ≤ mass I T :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+T)).trans (sizeFee_le_mass I T)
  exact_mod_cast h

theorem mass_one (hm : 1 ≤ (I.m:ℝ)) : 1 ≤ M :=
  hm.trans (by exact_mod_cast edges_le_mass I T)

-- Sketch: The degree and block exponent sum is dominated by
-- their incremented product. The size with one additional
-- record is at most twice the mass. Absorb the fixed eleven
-- setup requests with M,W,ell ≥ 1.
theorem gateFee_scaled :
    (gateFee I.m I.K (cutDegree a) (Tape.blockExponent I) (scaleBits d.R):ℝ) ≤
      (200000*(cutDegree a+1:ℝ)+11)*(M*W*ell) := by
  have hM := mass_one (I:=I) T d.edges
  have hW : 1 ≤ W := by linarith [Nat.cast_nonneg (α:=ℝ) (Tape.blockExponent I)]
  have he := ell_one (d:=d)
  have hprod : 1 ≤ M*W*ell :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hW) he
  have hs : (I.m+I.K:ℝ)+1 ≤ 2*M := by linarith [edge_block_le_mass (I:=I) T]
  have hj : (cutDegree a:ℝ)+(Tape.blockExponent I:ℝ)+1 ≤ (cutDegree a+1:ℝ)*W := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (cutDegree a))
      (Nat.cast_nonneg (α:=ℝ) (Tape.blockExponent I))]
  unfold gateFee Parameters.Dispatch.scaledFee
  push_cast
  calc
    _ ≤ 11+100000*((cutDegree a+1:ℝ)*W)*(2*M)*ell := by
      gcongr
    _ = 11+200000*(cutDegree a+1:ℝ)*(M*W*ell) := by ring
    _ ≤ _ := by nlinarith only [hprod]

-- Sketch: The cached trial setup makes at most two local
-- precision scans per unit of mass. The public precision
-- budget is its coefficient times ell.
theorem controlsFee_scaled :
    (controlsFee (I.m+(I.m+I.K)) (Work.bitBudget d a):ℝ) ≤
      (4*(Work.precisionFactor a:ℝ)+190)*(M*ell) := by
  let F : ℝ := Work.precisionFactor a
  have hM := mass_one (I:=I) T d.edges
  have he := ell_one (d:=d)
  have hp : 1 ≤ M*ell := one_le_mul_of_one_le_of_one_le hM he
  have hq : (I.m:ℝ)+(I.m+I.K:ℝ) ≤ 2*M := by
    linarith [edge_block_le_mass (I:=I) T, show 0 ≤ (I.K:ℝ) by positivity]
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hper : 2*(F*ell)+70 ≤ (2*F+70)*ell := by linarith
  unfold controlsFee Work.bitBudget
  push_cast
  change 50+((I.m:ℝ)+(I.m+I.K:ℝ))*(2*(F*ell)+70) ≤ _
  calc
    _ ≤ 50+(2*M)*((2*F+70)*ell) := by
      gcongr
    _ = 50+(4*F+140)*(M*ell) := by ring
    _ ≤ _ := by nlinarith only [hp]

-- Sketch: The measured trim uses the public depth and one
-- group scan per bisection. Its other scalar work is one
-- sparse readiness scan, and the group count is at most m.
theorem inspectFee_scaled : (inspectFee d:ℝ) ≤ 3146*(M*ell) := by
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have he := ell_one (d:=d)
  have hn : 1 ≤ scaleBits d.R := scaleBits_pos d.data.two_le
  have ht : (nonlinearTrimFee I.m I.J (75*scaleBits d.R):ℝ) ≤ 3130*(I.m:ℝ)*ell := by
    exact_mod_cast nonlinearTrimFee_le hm hJ hn
  have hM := mass_one (I:=I) T d.edges
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hmM : (I.m:ℝ) ≤ M := by exact_mod_cast edges_le_mass I T
  have hJM : (I.J:ℝ) ≤ M := (by exact_mod_cast hJ : (I.J:ℝ) ≤ I.m).trans hmM
  have hME : M ≤ M*ell := le_mul_of_one_le_right hM0 he
  have hME1 : 1 ≤ M*ell := hM.trans hME
  have ht' := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmM (by norm_num : (0:ℝ)≤3130)) (Nat.cast_nonneg _))
  unfold inspectFee
  push_cast
  nlinarith only [ht',hmM,hJM,hME,hME1]

-- Sketch: Reserve the entire cached trial slot and absorb the
-- inspection and both numerical setup passes into its scale.
-- The positive conditioning ratio and block exponent permit
-- multiplication of every lower-order bound by the same factors.
theorem inspectedFee_le :
    (inspectedFee d a T:ℝ) ≤ handlerCoefficient a*M*rho*W*ell^27 := by
  let B : ℝ := M*rho*W*ell^27
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have he := ell_one (d:=d)
  have hr := ratio_one (d:=d)
  have hW : 1 ≤ W := by linarith [Nat.cast_nonneg (α:=ℝ) (Tape.blockExponent I)]
  have hE : ell ≤ ell^27 := by
    simpa using pow_le_pow_right₀ he (by decide : 1 ≤ 27)
  have hBW : M*W*ell ≤ B := by
    unfold B
    calc
      _ ≤ M*W*ell^27 := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ _ := by
        rw [show M*rho*W*ell^27=(M*W*ell^27)*rho by ring]
        exact le_mul_of_one_le_right (by positivity) hr
  have hBE : M*ell ≤ B := calc
    _ ≤ M*W*ell := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM0 hW) (Nat.cast_nonneg _)
    _ ≤ _ := hBW
  have hBS : M*rho*ell^27 ≤ B := by
    unfold B
    rw [show M*rho*W*ell^27=(M*rho*ell^27)*W by ring]
    exact le_mul_of_one_le_right (by positivity) hW
  have hg := (gateFee_scaled d a T).trans
    (mul_le_mul_of_nonneg_left hBW (by positivity))
  have hc := (controlsFee_scaled d a T).trans
    (mul_le_mul_of_nonneg_left hBE (by positivity))
  have hi := (inspectFee_scaled d T).trans
    (mul_le_mul_of_nonneg_left hBE (by norm_num))
  have hS : (slotBudget d a T:ℝ) ≤ stepCoefficient a*B := by
    unfold slotBudget
    refine (Nat.floor_le (by positivity [stepCoefficient_nonneg a])).trans ?_
    rw [show stepCoefficient a*M*rho*ell^27=stepCoefficient a*(M*rho*ell^27) by ring]
    exact mul_le_mul_of_nonneg_left hBS (stepCoefficient_nonneg a)
  unfold inspectedFee fundedFee
  push_cast
  calc
    _ ≤ (200000*(cutDegree a+1:ℝ)+11)*B+
        ((4*(Work.precisionFactor a:ℝ)+190)*B+stepCoefficient a*B)+3146*B :=
      add_le_add (add_le_add hg (add_le_add hc hS)) hi
    _ = (stepCoefficient a+200000*(cutDegree a+1:ℝ)+4*Work.precisionFactor a+3347)*B := by ring
    _ ≤ handlerCoefficient a*B := by
      unfold handlerCoefficient
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity [B])
    _ = _ := by unfold B; ring

end BlockFlow.Ipm.Nonlinear.Execution

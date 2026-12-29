import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Quadratic

/-! # Public precision for repeated covariance regrids

A lower radius bound 2^-B and the public dimension determine a
fixed dyadic grid for both center and shape. Its bit count grows
linearly in B and logarithmically in the dimension. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine Engine.FixedGrid Finset

noncomputable def gamma (n : Nat) : ℝ := 1/(32*((n:ℝ)+1)^2)

def gridBits (n B : Nat) : Nat := 2*B+6+3*Nat.clog 2 (n+1)

def grid (n B : Nat) : Nat := 2^gridBits n B

-- Sketch: the dyadic ceiling of n+1 bounds the cubic dimension
-- factor, leaving two inverse-radius exponents and six extra bits.
theorem grid_lower (n B : Nat) :
    64*((n:ℝ)+1)^3*(2:ℝ)^(2*B)≤(grid n B:ℝ) := by
  have hn : (n:ℝ)+1≤(2:ℝ)^Nat.clog 2 (n+1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (n+1)
  have hh := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1) hn 3
  have hg : (grid n B:ℝ)=64*((2:ℝ)^Nat.clog 2 (n+1))^3*(2:ℝ)^(2*B) := by
    unfold grid gridBits
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_add,
      show 3*Nat.clog 2 (n+1)=Nat.clog 2 (n+1)*3 by omega,pow_mul]
    rw [show (2:ℝ)^6=64 by norm_num]
    ring
  rw [hg]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)

-- Sketch: use the retained radius lower bound to pay both the
-- diagonal error on shape and the displacement of the center.
theorem grid_adequate (n B : Nat) {r : ℝ} (hr : ((2:ℝ)^B)⁻¹≤r) :
    0<grid n B ∧ 2*(n:ℝ)/(grid n B:ℝ)≤gamma n*r^2 ∧
      (n:ℝ)/(grid n B:ℝ)≤gamma n*r := by
  have hg : 0<grid n B := by unfold grid; positivity
  have hgR : 0<(grid n B:ℝ) := by exact_mod_cast hg
  have hγ : 0<gamma n := by unfold gamma; positivity
  have hB : 0<(2:ℝ)^B := by positivity
  have hr0 : 0<r := (inv_pos.mpr hB).trans_le hr
  have hmul : 1≤r*(2:ℝ)^B := (inv_le_iff_one_le_mul₀ hB).mp hr
  have hsq : 1≤r^2*(2:ℝ)^(2*B) := by
    rw [show 2*B=B*2 by omega,pow_mul,←mul_pow]
    exact one_le_pow₀ hmul
  have hpow : 1≤(2:ℝ)^B := one_le_pow₀ (by norm_num)
  have hmul2 : 1≤r*(2:ℝ)^(2*B) := by
    rw [show 2*B=B+B by omega,pow_add,←mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hmul hpow
  have hbase : (n:ℝ)≤(n:ℝ)+1 := by linarith
  have hl := grid_lower n B
  refine ⟨hg,?_,?_⟩
  · apply (div_le_iff₀ hgR).2
    calc
      2*(n:ℝ)≤2*((n:ℝ)+1) := by linarith
      _ ≤ 2*((n:ℝ)+1)*(r^2*(2:ℝ)^(2*B)) :=
        le_mul_of_one_le_right (by positivity) hsq
      _ = gamma n*r^2*(64*((n:ℝ)+1)^3*(2:ℝ)^(2*B)) := by
        unfold gamma
        field_simp
        ring
      _ ≤ (gamma n*r^2)*(grid n B:ℝ) := mul_le_mul_of_nonneg_left hl (by positivity)
  · apply (div_le_iff₀ hgR).2
    calc
      (n:ℝ)≤2*((n:ℝ)+1) := by linarith
      _ ≤ 2*((n:ℝ)+1)*(r*(2:ℝ)^(2*B)) :=
        le_mul_of_one_le_right (by positivity) hmul2
      _ = gamma n*r*(64*((n:ℝ)+1)^3*(2:ℝ)^(2*B)) := by
        unfold gamma
        field_simp
        ring
      _ ≤ (gamma n*r)*(grid n B:ℝ) := mul_le_mul_of_nonneg_left hl (by positivity)

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid

import Mathlib

/-! # Weighted logarithm of an extended index space

The main sparse dimension is u, and v additional coordinates
may be empty blocks. At most w≤u operations use logarithmic
indices. Their extra log(v) cost can be included as one
additive linear v term.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse.Bounds

-- Sketch: Divide the additional size by u. The logarithm
-- grows by at most one plus that quotient. Multiplying by
-- w≤u charges the quotient to the extra size v.
theorem weighted_log_le (w u v : ℕ) (hw : w ≤ u) (hu : 0 < u) :
    w * (Nat.log 2 (u+v)+2) ≤ w * (Nat.clog 2 u+3) + v := by
  let q := v/u
  have hdiv := Nat.div_add_mod v u
  have hmod := Nat.mod_lt v hu
  have hsize : u+v ≤ u*(q+2) := by
    unfold q
    rw [Nat.mul_add]
    omega
  have hq : q+2 ≤ 2^(q+1) := by
    have h := Nat.lt_two_pow_self (n := q+1)
    omega
  have hp : u+v ≤ 2^(Nat.clog 2 u + (q+1)) := by
    rw [pow_add]
    exact hsize.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) u) hq)
  have hl := (Nat.log_le_clog 2 (u+v)).trans (Nat.clog_le_of_le_pow hp)
  have hcharge : w*q ≤ v := calc
    _ ≤ u*q := Nat.mul_le_mul_right q hw
    _ = (v/u)*u := by unfold q; rw [Nat.mul_comm]
    _ ≤ _ := Nat.div_mul_le_self v u
  calc
    _ ≤ w*(Nat.clog 2 u+3+q) := Nat.mul_le_mul_left _ (by omega)
    _ = w*(Nat.clog 2 u+3)+w*q := Nat.mul_add ..
    _ ≤ _ := Nat.add_le_add_left hcharge _

end BlockFlow.Ipm.Nonlinear.Sparse.Bounds

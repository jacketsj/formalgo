import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Scale
import BlockFlow.Ipm.Nonlinear.Cache.RawBoundary

/-! # Uniform seed and residual-check price

A full seed and residual scan visits all sparse coordinates
once. The residual invokes each original cost block once,
so any declared empty blocks have a linear charge as well.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse.Bounds

open Cache Raw BlockFlow.Gen Driver

/-- Coefficient for the two trial boundaries. -/
def boundaryCoefficient (a : ℕ) := 12000+350*Work.precisionFactor a

-- Sketch: Each term fits a constant times w·(1+T)·ell².
-- Price-column work includes one extra ell in its dimension.
theorem boundary_general (N p q w row hCost T ell H : ℕ)
    (hw : 0 < w) (he : 0 < ell)
    (hN : N ≤ 3*w) (hp : p ≤ 337*w*ell) (hq : q ≤ 2*w)
    (hr : row ≤ 225*ell) (hh : hCost ≤ H*ell) :
    boundaryFee N p q row hCost T ≤ (12000+350*H)*(w*(1+T)*ell^2) := by
  let r := w*(1+T)*ell^2
  have he1 : 1 ≤ ell := he
  have hr1 : 1 ≤ r := Nat.succ_le_of_lt (by unfold r; positivity)
  have hpow : ell ≤ ell^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ he
  have hwE : w*ell ≤ r := by
    unfold r
    calc
      _ ≤ w*ell^2 := Nat.mul_le_mul_left _ hpow
      _ ≤ _ := by gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
  have hw0 : w ≤ r := (Nat.le_mul_of_pos_right _ he).trans hwE
  have hwT : w*(1+T) ≤ r := Nat.le_mul_of_pos_right _ (pow_pos he _)
  have hE2 : w*ell^2 ≤ r := by
    unfold r
    gcongr
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hq' : q ≤ 2*r := hq.trans (Nat.mul_le_mul_left _ hw0)
  have hp' : p ≤ 337*r := hp.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hwE)
  have hN' : N ≤ 3*r := hN.trans (Nat.mul_le_mul_left _ hw0)
  have hnrow : N*row ≤ 675*r := calc
    _ ≤ (3*w)*(225*ell) := Nat.mul_le_mul hN hr
    _ = 675*(w*ell) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hwE
  have hc : 5+hCost ≤ (5+H)*ell := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ he) hh
  have hpcheck : p*(5+hCost) ≤ (337*(5+H))*r := calc
    _ ≤ (337*w*ell)*((5+H)*ell) := Nat.mul_le_mul hp hc
    _ = (337*(5+H))*(w*ell^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hE2
  have hqcheck : q*(3+T) ≤ 6*r := calc
    _ ≤ (2*w)*(3*(1+T)) := Nat.mul_le_mul hq (by omega)
    _ = 6*(w*(1+T)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hwT
  have htail : 2*row+6+hCost ≤ (456+H)*ell := by
    rw [Nat.add_mul]
    have hr' := Nat.mul_le_mul_left 2 hr
    have h6 : 6 ≤ 6*ell := Nat.le_mul_of_pos_right _ he
    omega
  have hlast : (2*q+N)*(2*row+6+hCost) ≤ (7*(456+H))*r := calc
    _ ≤ (7*w)*((456+H)*ell) := Nat.mul_le_mul (by omega) htail
    _ = (7*(456+H))*(w*ell) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hwE
  unfold boundaryFee
  calc
    _ ≤ (6*r+8*(2*r)+16*(337*r)+2*(675*r))+
        (r+(337*(5+H))*r+6*r+11*(3*r)+(7*(456+H))*r) := by
      gcongr
      exact Nat.le_mul_of_pos_right 6 (by omega)
    _ = (11681+344*H)*r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Raw.Job d a)

theorem boundary_le (hCost T : ℕ) (hH : hCost ≤ Work.bitBudget d a) :
    boundaryFee (systemFor j).N (systemFor j).p (systemFor j).q
      (2*cutOverlap d.R+1) hCost T ≤
        boundaryCoefficient a * mass I T * (scaleBits d.R)^2 := by
  let w := I.m+I.K
  have hm : 0 < I.m := (show 1 ≤ I.m by exact_mod_cast d.edges)
  have hw : 0 < w := by unfold w; omega
  have hN : (systemFor j).N ≤ 3*w := (primal_le j).trans (Nat.mul_le_mul_left _ (by unfold w; omega))
  have hp : (systemFor j).p ≤ 337*w*scaleBits d.R :=
    (price_le j).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold w; omega)))
  have hq : (systemFor j).q ≤ 2*w := by rw [system_q]; unfold w; omega
  have hb := boundary_general _ _ _ w _ hCost T (scaleBits d.R) (Work.precisionFactor a)
    hw (scaleBits_pos d.data.two_le) hN hp hq (rowBound_le (d := d)) hH
  refine hb.trans ?_
  unfold boundaryCoefficient
  calc
    _ ≤ (12000+350*Work.precisionFactor a)*(mass I T*(scaleBits d.R)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (sizeFee_le_mass I T))
    _ = _ := by ring

end BlockFlow.Ipm.Nonlinear.Sparse.Bounds

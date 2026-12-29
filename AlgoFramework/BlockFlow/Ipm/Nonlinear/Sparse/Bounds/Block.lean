import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Tick

/-! # Weighted sparse block operation

The hard cap on selected blocks removes one width factor from
the allocated step count. Price the remaining block work with
an edge-count weight. The response uses its separately
proved quadratic-dimensional allowance, and the sparse tree
patch again uses the weighted logarithm estimate.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse.Bounds

open BlockFlow.Gen Driver Raw Cache OracleWork

/-- Coefficient of the edge-weighted block fee. -/
def blockCoefficient (a : ℕ) : ℕ :=
  36864+1000*Work.precisionFactor a+400000*(Work.precisionFactor a)^2

-- Sketch: Homogenize the context and patch polynomials using
-- k,ell≥1. Keep tree-dependent work linear in its actual log.
theorem context_patch_le (p q k row hCost ell H : ℕ)
    (hk : 0 < k) (he : 0 < ell) (hr : row ≤ 225*ell) (hh : hCost ≤ H*ell) :
    contextFee (k+2) (k*row) row hCost + blockFeeBound p q k row hCost ≤
      (8000+1000*H)*k*ell^2 + 1804*k*ell*logSpan p q := by
  let z := k*ell^2
  let r := k*ell*logSpan p q
  have hz : 0 < z := by unfold z; positivity
  have hpow : ell ≤ ell^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ he
  have hkE : k*ell ≤ z := Nat.mul_le_mul_left _ hpow
  have h2row : 2*k*row ≤ 450*z := calc
    _ ≤ 2*k*(225*ell) := Nat.mul_le_mul_left _ hr
    _ = 450*(k*ell) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hkE
  have hpredict : (k*row)*(5+2*hCost) ≤ (225*(5+2*H))*z := by
    have h : 5+2*hCost ≤ (5+2*H)*ell := by
      rw [Nat.add_mul,Nat.mul_assoc]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ he) (Nat.mul_le_mul_left _ hh)
    calc
      _ ≤ (k*(225*ell))*((5+2*H)*ell) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) h
      _ = _ := by unfold z; ring
  have hgather : (k+2)*(2*row+4+hCost) ≤ (3*(454+H))*z := by
    have h : 2*row+4+hCost ≤ (454+H)*ell := by
      rw [Nat.add_mul]
      have h4 := Nat.le_mul_of_pos_right 4 he
      have hrow := Nat.mul_le_mul_left 2 hr
      omega
    calc
      _ ≤ (3*k)*((454+H)*ell) := Nat.mul_le_mul (by omega) h
      _ = (3*(454+H))*(k*ell) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hkE
  have hscan : k*(5+2*row) ≤ 455*z := by
    have h5 := Nat.le_mul_of_pos_right 5 he
    have hrow := Nat.mul_le_mul_left 2 hr
    calc
      _ ≤ k*(455*ell) := Nat.mul_le_mul_left _ (by omega)
      _ = 455*(k*ell) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hkE
  have hroot : 5+4*logSpan p q ≤ 5*z+4*r :=
    Nat.add_le_add (Nat.le_mul_of_pos_right _ hz)
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < k*ell)))
  have hpatch : k*row*(18+2*hCost+8*logSpan p q) ≤ (225*(18+2*H))*z+1800*r := by
    have h : 18+2*hCost ≤ (18+2*H)*ell := by
      rw [Nat.add_mul,Nat.mul_assoc]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ he) (Nat.mul_le_mul_left _ hh)
    rw [Nat.mul_add]
    apply Nat.add_le_add
    · calc
        _ ≤ k*(225*ell)*((18+2*H)*ell) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) h
        _ = _ := by unfold z; ring
    · calc
        _ ≤ k*(225*ell)*(8*logSpan p q) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
        _ = _ := by unfold r; ring
  calc
    _ = (6+2*k*row+(k*row)*(5+2*hCost)+(k+2)*(2*row+4+hCost))+
        (6+2*k*row+k*(5+2*row)+(5+4*logSpan p q)+
          k*row*(18+2*hCost+8*logSpan p q)) := by
      unfold contextFee blockFeeBound logSpan
      ring
    _ ≤ (6*z+450*z+(225*(5+2*H))*z+(3*(454+H))*z)+
        (6*z+450*z+455*z+(5*z+4*r)+(225*(18+2*H))*z+1800*r) := by
      have h6 := Nat.le_mul_of_pos_right 6 hz
      have hc := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h6 h2row) hpredict) hgather
      have hp := Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h6 h2row) hscan) hroot) hpatch
      simpa only [Nat.add_assoc] using Nat.add_le_add hc hp
    _ = (7909+903*H)*z+1804*r := by ring
    _ ≤ (8000+1000*H)*z+1804*r := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ = _ := by unfold z r; ring

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Raw.Job d a)

local notation "S" => systemFor j
local notation "ell" => scaleBits d.R
local notation "k" => width I
local notation "row" => (2*cutOverlap d.R+1)

theorem block_weighted_le (hCost T : ℕ) (hH : hCost ≤ Work.bitBudget d a) :
    I.m * rawBlockFee (S).p (S).q k row (Work.bitBudget d a) hCost T ≤
      blockCoefficient a * mass I T * ell^2 := by
  let M := mass I T
  let w := I.m*k
  let P := Work.precisionFactor a
  have he := scaleBits_pos d.data.two_le
  have hw : w ≤ M := width_le_mass I T
  have hK : I.K ≤ M := blocks_le_mass I T
  have hpow : ell ≤ ell^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ he
  have hlog : ell*(w*logSpan (S).p (S).q) ≤ 16*M*ell^2 := calc
    _ ≤ ell*(15*w*ell+I.K) := Nat.mul_le_mul_left _ (weighted_span_le j)
    _ ≤ ell*(15*M*ell+M*ell) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))
        (hK.trans (Nat.le_mul_of_pos_right _ he)))
    _ = _ := by ring
  have hcp := context_patch_le (S).p (S).q k row hCost ell P
    (width_pos_nat I) he (rowBound_le (d := d)) hH
  have hc : I.m * (contextFee (k+2) (k*row) row hCost + blockFeeBound (S).p (S).q k row hCost) ≤
      (36864+1000*P)*M*ell^2 := calc
    _ ≤ I.m*((8000+1000*P)*k*ell^2+1804*k*ell*logSpan (S).p (S).q) :=
      Nat.mul_le_mul_left _ hcp
    _ = (8000+1000*P)*(w*ell^2)+1804*(ell*(w*logSpan (S).p (S).q)) := by unfold w; ring
    _ ≤ (8000+1000*P)*(M*ell^2)+1804*(16*M*ell^2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw)) (Nat.mul_le_mul_left _ hlog)
    _ = _ := by ring
  have hresp : I.m * responseFee k (Work.bitBudget d a) T ≤ (400000*P^2)*M*ell^2 := calc
    _ = (400000*P^2)*(I.m*k^2*(k^2+T))*ell^2 := by unfold responseFee Work.bitBudget P; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (main_le_mass I T))
  calc
    _ = I.m*(contextFee (k+2) (k*row) row hCost+blockFeeBound (S).p (S).q k row hCost)+
        I.m*responseFee k (Work.bitBudget d a) T := by unfold rawBlockFee; ring
    _ ≤ (36864+1000*P)*M*ell^2+(400000*P^2)*M*ell^2 := Nat.add_le_add hc hresp
    _ = _ := by unfold blockCoefficient P M; ring

end BlockFlow.Ipm.Nonlinear.Sparse.Bounds

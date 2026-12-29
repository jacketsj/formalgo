import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Trial
import BlockFlow.Ipm.Nonlinear.Sparse.StepFee

/-! # Setup and final update price

The full local gradient provider, sparse frame construction,
column preparation and final update occur once per refinement.
All their work fits the same size envelope as the retry bills.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse.Bounds

open BlockFlow.Gen Driver Raw

variable {I : BlockInstance}

theorem fullFee_le_mass (hm : 1 ≤ I.m) (T : ℕ) :
    CostTable.fullFee I.J I.K T ≤ 14*mass I T := by
  have hJ := groups_le (I := I)
  unfold CostTable.fullFee
  have hK : 5*I.K+I.K*T ≤ 14*(I.K*(1+T)) := calc
    _ = I.K*(5+T) := by ring
    _ ≤ I.K*(14*(1+T)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hmT : I.m ≤ I.m*(1+T) := Nat.le_mul_of_pos_right _ (by omega)
  calc
    _ ≤ 14*(I.m*(1+T))+14*(I.K*(1+T)) := by omega
    _ = 14*((I.m+I.K)*(1+T)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (sizeFee_le_mass I T)

variable {d : Problem I}

local notation "ell" => scaleBits d.R

-- Sketch: The singleton view has J blocks. Count its whole
-- frame using n≤2m, J≤m and the public overlap bound.
theorem frameFee_le :
    frameCost (singles I) (cutOverlap d.R) ≤ 20765*I.m*ell := by
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hn := Work.size_le d.connected hm
  have hJ := groups_le (I := I)
  have ho := cutOverlap_le d.data.two_le
  have he := scaleBits_pos d.data.two_le
  have hv : 2*I.n+5*I.m ≤ 9*I.m := by omega
  have hc : 20*(cutOverlap d.R*(2*I.n+5*I.m)) ≤ 20160*(I.m*ell) := calc
    _ ≤ 20*((112*ell)*(9*I.m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ho hv)
    _ = _ := by ring
  have h : I.m ≤ I.m*ell := Nat.le_mul_of_pos_right _ he
  change 100*(I.n+I.m+I.J+I.J+1)+20*(cutOverlap d.R*(2*I.n+5*I.m))+
    4*I.m+I.J ≤ _
  rw [Nat.mul_assoc]
  omega

variable {a : ℕ} (j : Raw.Job d a)

-- Sketch: Keep the retry term untouched. The two singleton
-- frame passes, column volume and source table use linear
-- size bounds. Enlarge their total to one common coefficient.
theorem stepFee_additive (hCost T n : ℕ) :
    stepFee j hCost T n ≤ 50000*mass I T*ell + n*oneTrial j hCost T := by
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have he := scaleBits_pos d.data.two_le
  have hj := groups_le (I := I)
  have hN := primal_le j
  rw [system_N] at hN
  have hrow := rowBound_le (d := d)
  have hNrow : (2*I.m+I.J)*(2*cutOverlap d.R+1) ≤ 675*(I.m*ell) := calc
    _ ≤ (3*I.m)*(225*ell) := Nat.mul_le_mul hN hrow
    _ = _ := by ring
  have hp := price_le j
  have hf := frameFee_le (d := d)
  have hs := fullFee_le_mass hm T
  have hmM := edges_le_mass I T
  have hM : mass I T ≤ mass I T*ell := Nat.le_mul_of_pos_right _ he
  have hmw : I.m*ell ≤ mass I T*ell := Nat.mul_le_mul_right _ hmM
  have hmell : I.m ≤ I.m*ell := Nat.le_mul_of_pos_right _ he
  unfold stepFee buildFee finishFee
  rw [system_N]
  simp only [Nat.mul_assoc] at hf hp ⊢
  omega

end BlockFlow.Ipm.Nonlinear.Sparse.Bounds

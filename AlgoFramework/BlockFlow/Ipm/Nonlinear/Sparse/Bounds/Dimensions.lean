import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Log
import BlockFlow.Ipm.Nonlinear.Sparse.TrialFee
import BlockFlow.Ipm.Driver.CutSize

/-! # Sparse dimensions and logarithmic sampler indices

Every guarded raw job has nonempty cuts and bounded overlap,
regardless of cut quality. Its primal and price dimensions
are linear in the edge count times the scale logarithm.
Declared cost blocks may be empty, so the block dimension
contains their full count. The weighted log estimate includes
their contribution as an additive linear term.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse.Bounds

open BlockFlow.Gen Driver Raw Cache

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Raw.Job d a)

local notation "S" => systemFor j
local notation "ell" => scaleBits d.R

theorem groups_le : I.J ≤ I.m := by
  simpa using Fintype.card_le_of_surjective I.group I.group_nonempty

theorem system_N : (S).N = 2*I.m+I.J := by
  change Fintype.card I.Coord = _
  simp [BlockInstance.Coord,two_mul,add_assoc]

theorem system_p : (S).p = j.cuts.length+I.J := by
  change Fintype.card (Fin j.cuts.length ⊕ Fin I.J) = _
  simp

theorem system_q : (S).q = 2*I.m+I.K := by
  change Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K) = _
  simp [two_mul,add_assoc]

theorem primal_le : (S).N ≤ 3*I.m := by
  rw [system_N]
  have h := groups_le (I := I)
  omega

theorem price_le : (S).p ≤ 337*I.m*ell := by
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hnm : I.n+I.m ≤ 3*I.m := by have := Work.size_le d.connected hm; omega
  have hcut := j.fits.sparse.length_le j.fits.live
  have ho := cutOverlap_le d.data.two_le
  have h1 : I.m ≤ I.m*ell := Nat.le_mul_of_pos_right _ (scaleBits_pos d.data.two_le)
  have h2 : j.cuts.length ≤ 336*(I.m*ell) := calc
    _ ≤ (112*ell)*(3*I.m) := hcut.trans (Nat.mul_le_mul ho hnm)
    _ = _ := by ring
  rw [system_p]
  have hJ := groups_le (I := I)
  rw [Nat.mul_assoc]
  omega

theorem rowBound_le : 2*cutOverlap d.R+1 ≤ 225*ell := by
  have h := cutOverlap_le d.data.two_le
  have he := scaleBits_pos d.data.two_le
  omega

def logSpan (p q : ℕ) : ℕ := Nat.log 2 (p+q+p)+2

-- Sketch: The part of the indexing alphabet unrelated to empty
-- blocks is at most 2^(12ell), using k≤m and ell≤2^ell.
theorem log_base_width :
    2*(S).p+2*I.m+I.m*width I ≤ 2^(12*ell) := by
  let P := 2^ell
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hmP : I.m ≤ P := by
    have h := d.data.edges_le.trans (le_dyadicScale d.R)
    rw [dyadicScale] at h
    exact_mod_cast h
  have hkP := (Work.width_le hm).trans hmP
  have heP : ell ≤ P := Nat.le_of_lt Nat.lt_two_pow_self
  have hP : 0 < P := by dsimp [P]; positivity
  have hP2 : P ≤ P*P := Nat.le_mul_of_pos_right _ hP
  have hp : (S).p ≤ 337*(P*P) := calc
    _ ≤ 337*I.m*ell := price_le j
    _ ≤ 337*P*P := Nat.mul_le_mul (Nat.mul_le_mul_left _ hmP) heP
    _ = _ := by ring
  have hm2 := hmP.trans hP2
  have hw2 : I.m*width I ≤ P*P := Nat.mul_le_mul hmP hkP
  calc
    _ ≤ 677*(P*P) := by omega
    _ ≤ 2^10*(P*P) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(10+ell+ell) := by dsimp [P]; rw [pow_add,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := scaleBits_pos d.data.two_le; omega)

/-- Price and selection tree depths, including empty original
blocks, fit the main weighted-log allowance plus I.K. -/
theorem weighted_span_le :
    (I.m*width I) * logSpan (S).p (S).q ≤ 15*(I.m*width I)*ell+I.K := by
  let w := I.m*width I
  let u := 2*(S).p+2*I.m+w
  have hw : w ≤ u := by unfold u; omega
  have hu : 0 < u := by
    have hm : 1 ≤ I.m := by exact_mod_cast d.edges
    unfold u
    omega
  have hc : Nat.clog 2 u ≤ 12*ell := Nat.clog_le_of_le_pow (log_base_width j)
  have hlog : logSpan (S).p (S).q ≤ Nat.log 2 (u+I.K)+2 := by
    unfold logSpan
    apply Nat.add_le_add_right
    apply Nat.log_mono_right
    rw [system_q]
    unfold u
    omega
  have hcoef : Nat.clog 2 u+3 ≤ 15*ell := by
    have he := scaleBits_pos d.data.two_le
    omega
  calc
    _ ≤ w*(Nat.log 2 (u+I.K)+2) := Nat.mul_le_mul_left _ hlog
    _ ≤ w*(Nat.clog 2 u+3)+I.K := weighted_log_le w u I.K hw hu
    _ ≤ w*(15*ell)+I.K := Nat.add_le_add_right (Nat.mul_le_mul_left _ hcoef) _
    _ = _ := by unfold w; ring

end BlockFlow.Ipm.Nonlinear.Sparse.Bounds

import BlockFlow.Approx.Level.BoundsFamily
import BlockFlow.Approx.Level.Scale

/-! # Transfer a sparse cut family through one-sided capacity approximation

For positive capacities rounded down within a factor of two, scale a
cut-feasible zero-sum demand by one half. Every represented cut then
meets the smaller capacity constraint. Restoring the demand incurs a
factor of two in quality, while the family and its membership counts
are retained exactly.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Gen BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) {c w : Fin m → ℝ}

-- Sketch: Compare the crossing-edge contributions pointwise.
theorem boundary_le (h : ∀ e, c e ≤ w e) (S : Finset (Fin n)) :
    G.boundary c S ≤ G.boundary w S := by
  unfold Digraph.boundary
  exact Finset.sum_le_sum fun e _ => by split_ifs <;> simp_all

-- Sketch: Halve the tested demand, which makes it feasible on the
-- smaller cuts by the pointwise capacity assumption. Apply the
-- original guarantee and restore the demand at the larger cuts.
theorem transfer {cuts : List (Finset (Fin n))} {q Q : ℝ} {L : ℕ}
    (hc : ∀ e, 0 ≤ c e) (hle : ∀ e, c e ≤ w e) (hge : ∀ e, w e ≤ 2*c e)
    (hq : 0 ≤ q) (hQ : 2*q ≤ Q) (h : SparseGuarantee G c cuts q L) :
    SparseGuarantee G w cuts Q L := by
  refine ⟨?_, h.cover, h.overlap, h.nonempty⟩
  intro b hb ht S
  have hzero : ZeroSum (fun v => (1/2:ℝ)*b v) := by
    unfold ZeroSum at hb ⊢
    rw [← mul_sum,hb,mul_zero]
  have hd (C : Finset (Fin n)) :
      |cutDemand (fun v => (1/2:ℝ)*b v) C| = (1/2:ℝ)*|cutDemand b C| := by
    rw [cutDemand,← mul_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),cutDemand]
  have htest : ∀ C ∈ cuts, |cutDemand (fun v => (1/2:ℝ)*b v) C| ≤ G.boundary c C := by
    intro C hC
    have hcap := boundary_le G hge C
    change G.boundary w C ≤ G.boundary ((2:ℝ) • c) C at hcap
    rw [BlockFlow.Approx.Fair.boundary_scale] at hcap
    rw [hd]
    linarith [ht C hC]
  have hs := h.quality _ hzero htest S
  rw [hd] at hs
  have hnon : 0 ≤ G.boundary w S := by
    unfold Digraph.boundary
    exact Finset.sum_nonneg fun e _ => by split_ifs <;> simp_all only [le_refl]; exact (hc e).trans (hle e)
  calc
    _ ≤ 2*q*G.boundary c S := by linarith
    _ ≤ 2*q*G.boundary w S := mul_le_mul_of_nonneg_left (boundary_le G hle S) (by positivity)
    _ ≤ Q*G.boundary w S := mul_le_mul_of_nonneg_right hQ hnon

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy

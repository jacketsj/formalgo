import BlockFlow.Impl.Finite.OuterFamilyVolume

/-! Convert all-path sparse-volume bounds into explicit logarithmic
array-index widths. The coarse power envelope is only for word
magnitudes; the leading work retains the linear sparse-volume bound. -/

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl
open BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Sampling BlockFlow.Approx.Level

variable (P : Input) (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)

include hF hcap

/-- The actual reduced vertex-plus-edge count fits in one scale
power, uniformly over the search thresholds. -/
-- Sketch: Combine graph-size bound with the dyadic-scale majorant.
theorem reduced_sizePow (b : P.Setup) (hb : Setup.Rep P F b) : P.n+P.redEdges ≤ 2^b.ell := by
  have h := (P.reduced_graphSize_le F hF hcap).trans (le_dyadicScale P.decisionScale)
  rw [show dyadicScale P.decisionScale = (2:ℝ)^b.ell by rw [hb.bits]; rfl] at h
  change (P.n:ℝ)+P.redEdges ≤ _ at h
  exact_mod_cast h

/-- The uniform sparse record capacity has at most fourteen bits
per scale bit, without requiring cut-family quality. -/
-- Sketch: The actual level count is at most 112ell. Each degree
-- envelope is at most five times the reduced graph mass.
theorem familyCapacity_width (b : P.Setup) (hb : Setup.Rep P F b) :
    P.familyCapacity (levelCountBound (Online.bound b.ell)) ≤ 2^(14*b.ell) := by
  let e := b.ell
  let B := 2^e
  let D := levelCountBound (Online.bound e)
  have he : 1 ≤ e := by unfold e; rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hD : D ≤ 112*e := by
    unfold D
    have h : Online.bound e=cutSize P.decisionScale := by unfold e; rw [hb.bits]; rfl
    rw [h]
    exact (cutOverlap_le P.decisionScale_two_le).trans_eq (by unfold e; rw [hb.bits])
  have hs : P.n+P.redEdges ≤ B := P.reduced_sizePow F hF hcap b hb
  have hm : P.redEdges ≤ B := (Nat.le_add_left _ _).trans hs
  have hv : 2*P.n+5*P.redEdges ≤ 5*B := by omega
  have heB : e ≤ B := Nat.lt_two_pow_self.le
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  change P.familyCapacity D ≤ _
  calc
    _ ≤ 4*((112*e)*(5*B))+4*B := Nat.add_le_add
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hD hv)) (Nat.mul_le_mul_left 4 hm)
    _ ≤ 4096*(B*B) := by nlinarith only [Nat.mul_le_mul_right B heB,Nat.mul_le_mul_right B hB]
    _ = 2^(12+2*e) := by
      rw [show 12+2*e=12+e*2 by omega,pow_add,pow_mul,pow_two]
      rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end BlockFlow.MaxFlow.Input

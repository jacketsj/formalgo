import BlockFlow.Applications.Circuit.Precision.Accuracy
import BlockFlow.Applications.Circuit.Precision.Magnitude

/-! # A common inverse-polynomial local precision

If the circuit size, maximal vertex degree and reciprocal input
margins are at most R, the same local accuracy η at all three
arithmetic interfaces gives value error O(η R² C(x)) and absolute
gradient error O(η R⁵ C(x)). Thus polynomial accuracy is sufficient
without requiring a relative bound against a possibly cancelling
partial derivative.
-/
namespace BlockFlow.Applications.Circuit.Precision

open Gen.Curvature

variable {J : Nat}

theorem common_accuracy (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (Q : Nat) (hQ : 1 ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (R : ℝ) (hR : 1 ≤ R) (hn : (c.size : ℝ) ≤ R) (hQR : (Q : ℝ) ≤ R)
    (hmargin : ∀ j, 1/R ≤ x j)
    (round split transfer : ℝ → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hr : Rounds η round) (hsp : Split η split) (ht : AbsRounds η transfer)
    (hsmall : 2*η*R^2 ≤ 1) :
    |value c x round-c.cost x| ≤ 3*η*R^2*c.cost x ∧
      ∀ j, |gradient c x round split transfer j-costGrad c.cost x j| ≤
        67*η*R^5*c.cost x := by
  let S := (c.size : ℝ)*Q
  let E := (c.size : ℝ)*η*Q
  let B := 2*(c.size : ℝ)*Q*(6*E+η+η)
  have hy := c.nonneg hs (fun j => (hx j).le)
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hS : S ≤ R^2 := by
    dsimp [S]
    rw [pow_two]
    exact mul_le_mul hn hQR (Nat.cast_nonneg _) (by linarith)
  have hE : E = η*S := by dsimp [E,S]; ring
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hE' : E ≤ η*R^2 := by rw [hE]; exact mul_le_mul_of_nonneg_left hS hη
  have he : 2*E ≤ 1 := by linarith
  have hdeg : (c.formalDegree : ℝ) ≤ Q := by exact_mod_cast hdegree c.out
  have hrel : Rel E (c.cost x) (value c x round) :=
    (value_rel c x round hη hr hs (fun j => (hx j).le)).mono
      (mul_le_mul_of_nonneg_left hdeg (by positivity))
  constructor
  · have hv := hrel.abs_error hE0 (by linarith)
    exact hv.trans (mul_le_mul_of_nonneg_right (by linarith) hy)
  · intro j
    have hg := gradient_error c x hs hx Q hQ hdegree round split transfer hη hη hη hr hsp ht he j
    have hg' : |gradient c x round split transfer j-costGrad c.cost x j| ≤
        (4*B+3*E*Q)*c.cost x/x j := hg
    have hB0 : 0 ≤ B := by dsimp [B]; positivity
    have hK0 : 0 ≤ 4*B+3*E*Q := by positivity
    have hS2 : S^2 ≤ R^4 := by
      calc
        _ ≤ (R^2)^2 := pow_le_pow_left₀ hS0 hS _
        _ = _ := by ring
    have hSQ : S*Q ≤ R^3 := by
      calc
        _ ≤ R^2*R := mul_le_mul hS hQR (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    have hpow2 : R^2 ≤ R^4 := pow_le_pow_right₀ hR (by decide)
    have hpow3 : R^3 ≤ R^4 := pow_le_pow_right₀ hR (by decide)
    have hK : 4*B+3*E*Q ≤ 67*η*R^4 := by
      calc
        _ = η*(48*S^2+16*S+3*(S*Q)) := by dsimp [B,E,S]; ring
        _ ≤ η*(67*R^4) := mul_le_mul_of_nonneg_left (by linarith) hη
        _ = _ := by ring
    have hRi : (x j)⁻¹ ≤ R := by
      have h := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
        (show 0 < 1/R by positivity) (hmargin j)
      simpa only [one_div,inv_inv] using h
    calc
      _ ≤ (4*B+3*E*Q)*c.cost x/x j := hg'
      _ ≤ (67*η*R^4*c.cost x)*R := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hK hy) hRi
          (inv_nonneg.mpr (hx j).le) (by positivity)
      _ = _ := by ring

end BlockFlow.Applications.Circuit.Precision

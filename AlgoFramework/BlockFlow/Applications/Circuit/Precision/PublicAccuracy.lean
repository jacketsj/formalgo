import BlockFlow.Applications.Circuit.Precision.FiniteWork

/-! # One common accuracy parameter for value and gradient

R bounds the number of gates and every degree. A sufficient binary
scale is 512 R⁴ divided by the requested relative tolerance. -/
namespace BlockFlow.Applications.Circuit.Precision

theorem error_budget {n R d S ε : ℝ} (hr : 1 ≤ R) (hn : n ≤ R)
    (hn' : 0 ≤ n) (hd : d ≤ R) (hd' : 0 ≤ d)
    (hs : 0 < S) (hε : ε ≤ 1) (hb : 512*R^4 ≤ ε*S) :
    let η := 2/S
    let E := n*η*R
    let B := 2*n*R*(6*E+η+η)
    let M := d+2*n*η*R
    2*E ≤ 1 ∧ 3*E ≤ ε ∧ 4*B + 3*E*R + 12*η*M + 16*(7/S)*M ≤ ε := by
  intro η E B M
  have hR : 0 < R := by linarith
  have hη : 0 ≤ η := by unfold η; positivity
  have h1 : 1 ≤ R^2 := one_le_pow₀ hr
  have h2 : R^2 ≤ R^4 := pow_le_pow_right₀ hr (by decide)
  have h3 : R^3 ≤ R^4 := pow_le_pow_right₀ hr (by decide)
  have h4 : R ≤ R^4 := le_self_pow₀ hr (by decide)
  have budget : 256 * η * R^4 ≤ ε := by
    rw [show 256*η*R^4 = 512*R^4/S by unfold η; ring]
    exact (div_le_iff₀ hs).mpr hb
  have e : E ≤ η * R^2 := by
    calc
      E ≤ R*η*R := by unfold E; gcongr
      _ = _ := by ring
  have small : 2*E ≤ 1 := by
    nlinarith only [e,mul_le_mul_of_nonneg_left h2 hη,budget,hε,
      show 0 ≤ η*R^4 by positivity]
  have val : 3*E ≤ ε := by
    nlinarith only [e,mul_le_mul_of_nonneg_left h2 hη,budget,
      show 0 ≤ η*R^4 by positivity]
  have he : 0 ≤ E := by unfold E; positivity
  have hm : M ≤ 2*R := by unfold M; unfold E at small; linarith
  have h0 : 0 ≤ M := by unfold M; positivity
  have hB : B ≤ 16*η*R^4 := by
    calc
      B ≤ 2*R*R*(8*(η*R^2)) := by
        unfold B
        have : 6*E+η+η ≤ 8*(η*R^2) := by
          nlinarith only [e,mul_le_mul_of_nonneg_left h1 hη]
        gcongr
      _ = _ := by ring
  have h7 : 7/S = 7/2 * η := by unfold η; ring
  refine ⟨small,val,?_⟩
  rw [h7]
  nlinarith only [hB, mul_le_mul_of_nonneg_left hm hη,
    mul_le_mul_of_nonneg_right e hR.le, mul_le_mul_of_nonneg_left h3 hη,
    mul_le_mul_of_nonneg_left h4 hη,budget,show 0 ≤ η*R^4 by positivity]

end BlockFlow.Applications.Circuit.Precision

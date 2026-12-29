import BlockFlow.Impl.Finite.Serialization.Payload
import BlockFlow.Impl.BuildRep.Coefs
import BlockFlow.Ipm.Scalar

/-!
# Signed barrier data from the sparse builder

Read the three scalar coefficient arrays in explicit coordinate order.
The closed form at zero identifies the signed origin and multiplying
the two positive factors gives the coefficient in the local solve.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Ipm.Saddle BlockFlow.Rbcd

variable {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ} {st : I.Stage}
variable {w : Fin I.J → ℝ} {cuts : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
variable (hyp : Hyp I X cuts (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)

include hyp in
private theorem product (c : I.Coord) :
    coefA X α h c * coefK X c = I.mult c / (α * h) := by
  have hx := (hyp.pos c).ne'
  have hp := (mul_pos hyp.α_pos hyp.h_pos).ne'
  rcases c with e | e | j
  all_goals
    simp only [coefA, coefK, BlockInstance.mult]
    field_simp [hx, hp]

-- Sketch: Evaluate the closed form at zero, then cancel the
-- coordinate permutation in each field.
theorem coefficients_of_build (x : IpmIn ℝ I.n I.m I.J cuts.length I.K)
    (hx : x.Rep I X y st w cuts α h mu) {f : FCoefs ℚ (I.m + (I.m + I.J))}
    (he : realCoefs f = (buildVal x).2) :
    Coefficients (scalarData_num X y st w cuts hyp hτ) f := by
  have hc := buildRep_coefs I X y st w cuts hyp hτ x hx
  rw [← he] at hc
  simp only [realCoefs] at hc
  constructor
  · intro c
    have hz := F_closed X y st w cuts hyp hτ
      (Fintype.equivFin I.Coord ((numC I).symm c)) 0
    simp only [Equiv.symm_apply_apply, show fac h 0 = 1 by simp [fac], div_one] at hz
    rw [origin, Rat.cast_mul, Rat.cast_sub, (hc c).1, (hc c).2.1, (hc c).2.2]
    exact hz.symm
  · intro c
    rw [barrier, Rat.cast_mul, (hc c).1, (hc c).2.2, product hyp]
    change _ = I.mult ((Fintype.equivFin I.Coord).symm
      (Fintype.equivFin I.Coord ((numC I).symm c))) / (α * h)
    rw [Equiv.symm_apply_apply]

end BlockFlow.Impl.Finite.Serialization

import BlockFlow.Applications.Circuit.Precision.Live
import BlockFlow.Applications.Circuit.Precision.SignedRound

/-! Recover ordinary partial derivatives by multiplying the
normalized adjoint by the forward output and dividing by the
input coordinate. The stored input may itself have relative error.
The final signed rounding error and the divisor perturbation are
both included, even when the derivative vanishes.
-/
namespace BlockFlow.Applications.Circuit.Precision

open Gen.Curvature

variable {J : Nat}

theorem final_gradient_error (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (Q : Nat) (hQ : 1 ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (round split transfer : ℝ → ℝ) {η δ ε θ : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hθ : 0 ≤ θ)
    (hr : Rounds η round) (hsp : Split δ split) (ht : AbsRounds ε transfer)
    (hsmall : 2*((c.size : ℝ)*η*Q) ≤ 1) (j : Fin J)
    (X Z : ℝ) (hX : Rel η (x j) X)
    (hZ : SignedRel θ (value c x round*(normalized c x round split transfer)[j.val]/X) Z) :
    let E := (c.size : ℝ)*η*Q
    let B := 2*(c.size : ℝ)*Q*(6*E+δ+ε)
    let M := (c.formalDegree : ℝ)+2*(c.size : ℝ)*ε*Q
    |Z-costGrad c.cost x j| ≤ (4*B+3*E*Q+12*η*M+16*θ*M)*c.cost x/x j := by
  let E := (c.size : ℝ)*η*Q
  let B := 2*(c.size : ℝ)*Q*(6*E+δ+ε)
  let M := (c.formalDegree : ℝ)+2*(c.size : ℝ)*ε*Q
  let C := c.cost x
  let Y := value c x round
  let T := (normalized c x round split transfer)[j.val]
  have hC : 0 ≤ C := c.nonneg hs (fun i => (hx i).le)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hrel : Rel E C Y := (value_rel c x round hη hr hs (fun i => (hx i).le)).mono
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hdegree c.out) (by positivity))
  have hy := hrel.approx_nonneg
  have he := hrel.abs_error (by positivity) (by linarith)
  have hY : Y ≤ 4*C := by
    have hm := mul_le_mul_of_nonneg_right (show 3*E ≤ 3 by linarith) hC
    linarith [(abs_le.mp he).2]
  have hT : |T| ≤ M :=
    normalized_abs c x hs hx Q hQ hdegree round split transfer hη hε hr hsp ht j
  have hYT : |Y*T| ≤ 4*C*M := by
    rw [abs_mul,abs_of_nonneg hy]
    exact mul_le_mul hY hT (abs_nonneg _) (by positivity)
  have hXi := (Rel.refl (show (0 : ℝ) ≤ 1 by norm_num)).div hX (hx j)
  have hXi' : Rel η (1/x j) (1/X) := by simpa only [zero_add] using hXi
  have hXerr := hXi'.abs_error hη hη1
  have hXpos := hX.approx_pos (hx j)
  have hXbound : 1/X ≤ 4/x j := by
    have h := (abs_le.mp hXerr).2
    have hm := mul_le_mul_of_nonneg_right (show 3*η ≤ 3 by linarith)
      (div_nonneg zero_le_one (hx j).le)
    calc
      1/X ≤ 1/x j+3*η*(1/x j) := by linarith only [h]
      _ ≤ 1/x j+3*(1/x j) := add_le_add le_rfl hm
      _ = _ := by ring
  have hpert : |Y*T/X-Y*T/x j| ≤ 12*η*M*C/x j := by
    rw [show Y*T/X-Y*T/x j = Y*T*(1/X-1/x j) by ring,abs_mul]
    calc
      _ ≤ (4*C*M)*(3*η*(1/x j)) := mul_le_mul hYT hXerr (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hsize : |Y*T/X| ≤ 16*M*C/x j := by
    rw [show Y*T/X = Y*T*(1/X) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/X)]
    calc
      _ ≤ (4*C*M)*(4/x j) := mul_le_mul hYT hXbound (by positivity) (by positivity)
      _ = _ := by ring
  have hZ' : |Z-Y*T/X| ≤ 16*θ*M*C/x j := by
    calc
      _ ≤ θ*|Y*T/X| := hZ
      _ ≤ θ*(16*M*C/x j) := mul_le_mul_of_nonneg_left hsize hθ
      _ = _ := by ring
  have hg : |Y*T/x j-costGrad c.cost x j| ≤ (4*B+3*E*Q)*C/x j :=
    gradient_error c x hs hx Q hQ hdegree round split transfer hη hδ hε hr hsp ht hsmall j
  calc
    _ ≤ |Z-Y*T/X|+|Y*T/X-costGrad c.cost x j| := abs_sub_le _ _ _
    _ ≤ |Z-Y*T/X|+(|Y*T/X-Y*T/x j|+|Y*T/x j-costGrad c.cost x j|) :=
      add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ 16*θ*M*C/x j+(12*η*M*C/x j+(4*B+3*E*Q)*C/x j) :=
      add_le_add hZ' (add_le_add hpert hg)
    _ = _ := by ring

end BlockFlow.Applications.Circuit.Precision

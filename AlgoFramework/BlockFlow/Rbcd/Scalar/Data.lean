import BlockFlow.Rbcd.System

/-!
# Scalar barrier form for the saddle system

Paper §5.2, "Size of local solutions". The local scalar equation in the
linear-cost case has one common factor `1 + h r_c` and positive barrier
coefficient `B_c`. The constant term is expressed using `F(0)` so that
arbitrary translations of absolute prices do not enter its bounds. All
identities are required only in the open domain.
-/

namespace BlockFlow.Rbcd

structure ScalarData (S : SaddleSystem) where
  h : ℝ
  B : Fin S.N → ℝ
  h_pos : 0 < h
  B_pos : ∀ c, 0 < B c
  lo_eq : ∀ c, S.lo c = -1 / h
  F_eq : ∀ r, S.Dom r → ∀ c,
    S.F r c = S.F 0 c + B c - B c / (1 + h * r c)

namespace ScalarData

variable {S : SaddleSystem} (a : ScalarData S)

/-- Uniform bounds on the barrier coefficients. -/
structure Bounds (Bmin Bmax : ℝ) : Prop where
  min_pos : 0 < Bmin
  max_nonneg : 0 ≤ Bmax
  lower : ∀ c, Bmin ≤ a.B c
  upper : ∀ c, a.B c ≤ Bmax

/-- The common scalar domain is precisely positivity of each denominator. -/
theorem dom_iff (r : Fin S.N → ℝ) : S.Dom r ↔ ∀ c, 0 < 1 + a.h * r c := by
  constructor
  · intro hr c
    have hc : -1 / a.h < r c := a.lo_eq c ▸ hr c
    have hx : (-1 : ℝ) < a.h * r c := by
      calc (-1 : ℝ) = (-1 / a.h) * a.h := by field_simp [a.h_pos.ne']
        _ < r c * a.h := mul_lt_mul_of_pos_right hc a.h_pos
        _ = a.h * r c := mul_comm _ _
    linarith
  · intro hr c
    rw [a.lo_eq c]
    rw [div_lt_iff₀ a.h_pos]
    linarith [hr c, mul_comm a.h (r c)]

/-- Difference of two scalar entries with a common strictly positive
barrier margin. -/
theorem F_lip_coord {r r' : Fin S.N → ℝ} (hr : S.Dom r) (hr' : S.Dom r')
    {θ Bmax : ℝ} (hθ : 0 < θ) (c : Fin S.N) (hB : a.B c ≤ Bmax)
    (hx : θ ≤ 1 + a.h * r c) (hy : θ ≤ 1 + a.h * r' c) :
    |S.F r c - S.F r' c| ≤ (Bmax * a.h / θ ^ 2) * |r c - r' c| := by
  have hdx : 0 < 1 + a.h * r c := hθ.trans_le hx
  have hdy : 0 < 1 + a.h * r' c := hθ.trans_le hy
  have hB0 := (a.B_pos c).le
  rw [a.F_eq r hr c, a.F_eq r' hr' c]
  have heq : S.F 0 c + a.B c - a.B c / (1 + a.h * r c) -
      (S.F 0 c + a.B c - a.B c / (1 + a.h * r' c)) =
      (a.B c * a.h) * (r c - r' c) /
        ((1 + a.h * r c) * (1 + a.h * r' c)) := by
    field_simp [hdx.ne', hdy.ne']
    ring
  rw [heq, abs_div, abs_mul, abs_of_nonneg (mul_nonneg hB0 a.h_pos.le),
    abs_of_pos (mul_pos hdx hdy)]
  have hden : θ ^ 2 ≤ (1 + a.h * r c) * (1 + a.h * r' c) := by
    simpa [pow_two] using mul_le_mul hx hy hθ.le hdx.le
  calc _ ≤ a.B c * a.h * |r c - r' c| / θ ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hB0 a.h_pos.le) (abs_nonneg _)) (by positivity) hden
    _ ≤ Bmax * a.h * |r c - r' c| / θ ^ 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB a.h_pos.le) (abs_nonneg _))
        (by positivity)
    _ = _ := by ring

end ScalarData
end BlockFlow.Rbcd

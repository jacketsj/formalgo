import BlockFlow.Rbcd.Scalar.Data
import BlockFlow.Gen.PhiSearch

/-!
# Correctness of the searched scalar equation on the open domain

Paper §5.2. The implementation's scalar function and its rational form agree
only above the open barrier. The doubling, halving and bisection searches
never query outside that interval, so agreement there suffices to transport
the cap theorem of `Gen.PhiSearch` to the actual response.
-/

namespace BlockFlow.Rbcd.ScalarData

open BlockFlow BlockFlow.Impl BlockFlow.Ipm.Bracket Gen.Bisection SaddleSystem

private theorem up_agree {φ ψ : ℝ → ℝ} {lo t : ℝ} (hlo : lo < 0)
    (ht : 0 < t) (h : ∀ x, lo < x → φ x = ψ x) (k : ℕ) :
    searchUp φ t k = searchUp ψ t k ∧ 0 < searchUp φ t k := by
  induction k generalizing t with
  | zero => exact ⟨rfl, ht⟩
  | succ k ih =>
    simp only [searchUp, h t (hlo.trans ht)]
    split_ifs
    · exact ih (by positivity)
    · exact ⟨rfl, ht⟩

private theorem down_agree {φ ψ : ℝ → ℝ} {lo t : ℝ}
    (ht : lo < t) (h : ∀ x, lo < x → φ x = ψ x) (k : ℕ) :
    searchDown φ lo t k = searchDown ψ lo t k ∧ lo < searchDown φ lo t k := by
  induction k generalizing t with
  | zero => exact ⟨rfl, ht⟩
  | succ k ih =>
    simp only [searchDown, h t ht]
    split_ifs
    · exact ⟨rfl, ht⟩
    · exact ih (by linarith)

private theorem bisect_agree {φ ψ : ℝ → ℝ} {lo x y : ℝ}
    (hx : lo < x) (hy : lo < y) (h : ∀ t, lo < t → φ t = ψ t) (k : ℕ) :
    @bisectInterval ℝ _ x y (fun t => φ t ≤ 0) (Classical.decPred _) k =
      @bisectInterval ℝ _ x y (fun t => ψ t ≤ 0) (Classical.decPred _) k := by
  classical
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [bisectInterval, bisectInterval, Function.iterate_succ_apply,
      Function.iterate_succ_apply]
    have hm : lo < mid x y := by unfold mid; linarith
    simp only [bisectStep, h (mid x y) hm]
    split_ifs
    · exact ih hm hy
    · exact ih hx hm

/-- The implementation makes the same search when the equation is replaced
by one agreeing throughout the open domain. -/
theorem respVal_congr {φ ψ : ℝ → ℝ} {lo : ℝ} (hlo : lo < 0)
    (h : ∀ t, lo < t → φ t = ψ t) (nUp nDown nBis : ℕ) :
    respVal φ lo nUp nDown nBis = respVal ψ lo nUp nDown nBis := by
  have hu := up_agree hlo (by norm_num : (0 : ℝ) < 1) h nUp
  have hd := down_agree hlo h nDown
  unfold respVal
  rw [← hu.1, ← hd.1]
  unfold bisect
  exact congrArg Prod.fst (bisect_agree hd.2 (hlo.trans hu.2) h nBis)

variable {S : SaddleSystem} (a : ScalarData S)

/-- Scalar right side of the block equation. -/
noncomputable def rhs (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (c : Fin S.N) : ℝ :=
  H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / S.blockRate r v (S.blk c)

/-- Within the domain the actual response equation has the rational form
with constant term `F(0) + B`. -/
theorem phi1_eq {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    (c : Fin S.N) (t : ℝ) (ht : S.lo c < t) :
    S.phi1 r v c t = phiS (S.F 0 c + a.B c) (a.B c)
      (S.blockRate r v (S.blk c)) a.h (rhs S r v c) t := by
  have ht' : S.Dom (Function.update r c t) := by
    intro d
    by_cases hd : d = c
    · subst d; simpa using ht
    · simpa [Function.update_of_ne hd] using hr d
  unfold phi1 phiS rhs
  rw [a.F_eq _ ht' c, Function.update_self]

/-- The explicit search caps suffice for the actual scalar response. The
lower bracket is strictly in the domain, even when the halving cap is zero. -/
theorem search_root {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    (c : Fin S.N) (nUp nDown nBis : ℕ) {ω : ℝ}
    (hR : 0 < S.blockRate r v (S.blk c))
    (hF : |S.F 0 c| ≤ S.blockRate r v (S.blk c))
    (hup : ⌈|rhs S r v c|⌉₊ + 2 ≤ nUp)
    (hdown : |S.F 0 c + a.B c| + S.blockRate r v (S.blk c) * |rhs S r v c| ≤
      a.B c * 2 ^ nDown)
    (hbis : (1 + a.B c * a.h * 4 ^ nDown / S.blockRate r v (S.blk c)) *
      (2 ^ nUp + 1 / a.h) / 2 ^ nBis ≤ ω) :
    let t := respVal (S.phi1 r v c) (S.lo c) nUp nDown nBis
    S.lo c < t ∧ t ≤ 2 ^ nUp ∧ |S.phi1 r v c t| ≤ ω := by
  dsimp only
  let φ := phiS (S.F 0 c + a.B c) (a.B c)
    (S.blockRate r v (S.blk c)) a.h (rhs S r v c)
  have hag : ∀ t, S.lo c < t → S.phi1 r v c t = φ t := a.phi1_eq hr c
  have he := respVal_congr (S.lo_neg c) hag nUp nDown nBis
  have hcap := Gen.PhiSearch.caps_root (A := S.F 0 c + a.B c)
    (a.B_pos c) hR a.h_pos (by simpa using hF) nUp nDown nBis hup hdown hbis
  dsimp only at hcap
  have ht : S.lo c < respVal φ (S.lo c) nUp nDown nBis := by
    rw [a.lo_eq c]
    have hq : 0 < (1 / 2 : ℝ) ^ nDown := by positivity
    have hl : -1 / a.h < 0 := div_neg_of_neg_of_pos (by norm_num) a.h_pos
    have hmul : (-1 / a.h) < (-1 / a.h) * (1 - (1 / 2 : ℝ) ^ nDown) := by
      nlinarith [mul_neg_of_neg_of_pos hl hq]
    exact hmul.trans_le hcap.1
  rw [he, hag _ ht]
  exact ⟨ht, by simpa [a.lo_eq c, φ] using hcap.2.1,
    by simpa [a.lo_eq c, φ] using hcap.2.2⟩

end BlockFlow.Rbcd.ScalarData

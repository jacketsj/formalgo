import BlockFlow.Applications.Scaling.SmoothClip.SearchContract
import BlockFlow.Applications.Scaling.Search.Controller

/-! # Cached endpoint invariant for the weaker comparison contract

The search's implementation and geometry are shared with the
linear clipped solver. Only its numerical certificate changes:
each good reply is bounded in terms of every competitor's
normalized original energy.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

open Search

variable {α ι : Type} [Fintype ι]
variable {Feasible : α → Prop} {base : α → ι → ℝ} {p : ℕ}
  {ε lower upper : ℝ}

structure PowerValid (Feasible : α → Prop) (base : α → ι → ℝ) (p : ℕ)
    (ε l w : ℝ) (s : Bracket α) : Prop where
  lower : l ≤ s.a
  order : s.a ≤ s.b
  width : s.b - s.a ≤ w
  lower_good : PowerGood Feasible base p ε s.a s.rejected
  upper_good : PowerGood Feasible base p ε s.b s.accepted
  rejected : 1 / 2 < trial p s.a (base s.rejected)
  accepted : trial p s.b (base s.accepted) ≤ 1 / 2

-- Sketch: At the lower scale even a feasible accepted reply
-- would contradict the given positive lower power bound. The
-- upper witness from ScaleBounds has normalized energy at most
-- 9/32 at the upper scale, so its good reply is accepted.
theorem power_initial (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1)
    {x y : α} (hx : PowerGood Feasible base p ε (lower / 2) x)
    (hy : PowerGood Feasible base p ε (4 * upper) y) :
    PowerValid Feasible base p ε (lower / 2) (4 * upper - lower / 2)
      ⟨lower / 2,x,4 * upper,y⟩ := by
  have hl : 0 < lower/2 := by linarith [h.lower_pos]
  have hu : 0 < upper := h.lower_pos.trans_le h.order
  have hr : 0 < 4*upper := by positivity
  refine ⟨le_rfl,?_,le_rfl,hx,hy,?_,?_⟩
  · change lower/2 ≤ 4*upper
    linarith [h.order]
  · change 1/2 < trial p (lower/2) (base x)
    by_contra! ha
    have hE := accepted_exact hl (hn x hx.1) (by linarith : trial p (lower/2) (base x) < 1)
    rw [hE,div_le_iff₀ (pow_pos hl p)] at ha
    linarith [h.lower_bound x hx.1,pow_pos h.lower_pos p,
      pow_le_pow_left₀ hl.le (by linarith [h.lower_pos] : lower/2 ≤ lower) p]
  · obtain ⟨z,hz,hzu⟩ := h.upper_witness
    have hp4 : (4 : ℝ) ≤ 4^p := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hp
    have hfour : 4*upper^p ≤ (4*upper)^p := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hp4 (pow_nonneg hu.le _)
    have hb : energy p (base z)/(4*upper)^p ≤ 9/32 := by
      rw [div_le_iff₀ (pow_pos hr p)]
      linarith
    have ht := (hy.2 z hz).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1+ε/2)) _)
    exact ht.trans (by linarith)

namespace PowerValid

theorem record {l w : ℝ} {s : Bracket α} {x : α}
    (hs : PowerValid Feasible base p ε l w s) (hx : PowerGood Feasible base p ε s.mid x) :
    PowerValid Feasible base p ε l (w/2) (s.record base p x) := by
  have hg := s.record_geometry base p hs.order x
  dsimp only at hg
  refine ⟨hs.lower.trans hg.1,hg.2.1,?_,?_,?_,?_,?_⟩
  · rw [hg.2.2]
    linarith [hs.width]
  all_goals
    unfold Bracket.record
    split_ifs with h
    · first | exact hs.lower_good | exact hx | exact hs.rejected | exact h
    · first | exact hx | exact hs.upper_good | exact lt_of_not_ge h | exact hs.accepted

theorem relative {w : ℝ} {s : Bracket α}
    (hs : PowerValid Feasible base p ε (lower / 2) w s)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hl : 0 < lower) (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hw : w ≤ lower / (4 * (p : ℝ))) :
    Relative Feasible base p ε s.accepted := by
  have ha : 0 < s.a := by linarith [hs.lower]
  have hb : 0 < s.b := ha.trans_le hs.order
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hwidth := hs.width.trans hw
  rw [le_div_iff₀ (by positivity : 0 < 4 * (p : ℝ))] at hwidth
  have hnear : s.b / s.a ≤ 1 + 1 / (2 * (p : ℝ)) := by
    rw [div_le_iff₀ ha,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    have hdiff : s.b - s.a ≤ s.a / (2 * (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * (p : ℝ))]
      nlinarith only [hwidth,hs.lower]
    linarith
  exact power_relative ha hb hp hnear he he' hn hs.lower_good hs.upper_good hs.rejected hs.accepted

end PowerValid
end BlockFlow.Applications.Scaling.SmoothClip

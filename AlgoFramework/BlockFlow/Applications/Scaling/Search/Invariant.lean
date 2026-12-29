import BlockFlow.Applications.Scaling.Search.Controller

/-! # Correct endpoints and the width invariant

The two endpoint certificates concern the actual replies so far.
Geometry and the remaining width allowance are independent of
those certificates.
-/
namespace BlockFlow.Applications.Scaling.Search

variable {α ι : Type} [Fintype ι]
variable {Feasible : α → Prop} {base : α → ι → ℝ} {p : ℕ}
  {ε lower upper : ℝ}

structure Valid (Feasible : α → Prop) (base : α → ι → ℝ) (p : ℕ)
    (ε l w : ℝ) (s : Bracket α) : Prop where
  lower : l ≤ s.a
  order : s.a ≤ s.b
  width : s.b - s.a ≤ w
  lower_good : Good Feasible base p ε s.a s.rejected
  upper_good : Good Feasible base p ε s.b s.accepted
  rejected : 1 / 2 < trial p s.a (base s.rejected)
  accepted : trial p s.b (base s.accepted) ≤ 1 / 2

-- The two initial solves establish the bracket without assuming
-- an optimum is attained by either returned candidate.
theorem initial_valid (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1)
    {x y : α} (hx : Good Feasible base p ε (lower / 2) x)
    (hy : Good Feasible base p ε (4 * upper) y) :
    Valid Feasible base p ε (lower / 2) (4 * upper - lower / 2)
      ⟨lower / 2,x,4 * upper,y⟩ := by
  refine ⟨le_rfl,?_,le_rfl,hx,hy,reject_lower h hn hx,accept_upper h hn hp he he' hy⟩
  change lower / 2 ≤ 4 * upper
  linarith [h.lower_pos,h.order]

namespace Valid

-- Sketch: Reuse the unchanged endpoint certificate and the new
-- reply's certificate. The midpoint's comparison gives the new
-- acceptance or rejection exactly.
theorem record {l w : ℝ} {s : Bracket α} {x : α}
    (hs : Valid Feasible base p ε l w s) (hx : Good Feasible base p ε s.mid x) :
    Valid Feasible base p ε l (w / 2) (s.record base p x) := by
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

-- Sketch: Since a ≥ lower/2, the final width lower/(4p) gives
-- (b-a)/a ≤ 1/(2p). The two certified trials now imply the
-- purely relative bound for every feasible competitor.
theorem relative {w : ℝ} {s : Bracket α}
    (hs : Valid Feasible base p ε (lower / 2) w s)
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
  refine ⟨hs.upper_good.1,?_⟩
  intro z hz
  exact Scaling.relative ha hb hp hnear he he'
    (hn s.accepted hs.upper_good.1) (hn z hz)
    (hs.lower_good.2 z hz) (hs.upper_good.2 z hz) hs.rejected hs.accepted

end Valid
end BlockFlow.Applications.Scaling.Search

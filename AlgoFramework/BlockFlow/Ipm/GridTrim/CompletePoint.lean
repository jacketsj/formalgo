import BlockFlow.Ipm.GridTrim.Complete

/-! The entire rounded point is decoded by replacing just the flow
coordinates with the new array. Slack and lifted-load numerators are
preserved. For a rounded slack input, every coordinate of this point is
positive and close to the exact trimmed point. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

variable {I : BlockInstance} {C : Nat}

/-- Decode the new flow array and the original slack/load arrays into a
single lifted point. -/
noncomputable def decodedPoint (x : IpmIn Nat I.n I.m I.J C I.K)
    (S : Nat) (out : FixedGridTrim.Complete.Output) : I.Coord → ℝ
  | .inl e => point S (out.2.getD e.val 0)
  | .inr (.inl e) => point S (x.slack e)
  | .inr (.inr j) => point S (x.load j)

/-- Every decoded coordinate is positive and has absolute error at most
B^-40 and relative error at most B^-15 with respect to the exact trim.
The original slack and load coordinates are rounded but not recomputed. -/
theorem active_decodedPoint {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (gridScale R))
    (hg : x.group = I.group)
    (hslack : ∀ e, |point (gridScale R) (x.slack e) - I.slackOf s.X e| ≤ 1 / (gridScale R : ℝ))
    (out : FixedGridTrim.Complete.Output)
    (hv : FixedGridTrim.Complete.Valid (completeInput x (gridScale R) (depth R)) out) :
    let lam := decodeBatch (gridScale R) out.1
    let t := (trimState s lam).X
    let z := decodedPoint x (gridScale R) out
    TrimOK s lam ∧ I.Pos z ∧ ∀ i,
      |z i - t i| ≤ 1 / dyadicScale R ^ 40 ∧ |z i - t i| ≤ (1 / dyadicScale R ^ 15) * t i := by
  let B := dyadicScale R
  let S := gridScale R
  let lam : Fin I.J → ℝ := decodeBatch S out.1
  let t := (trimState s lam).X
  let z := decodedPoint x S out
  have hc := active_complete_good hf0 hcurv hm h hs hr hg out hv
  have hB := h.mono (le_dyadicScale R)
  have hBpos : 0 < B := by linarith [hB.two_le]
  have ht := trimmed_point_bounds hf0 hcurv hm h hs hc.1
  have hunit : 1 / (S : ℝ) ≤ 1 / B ^ 40 := by
    rw [gridScale_cast]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide))
  have habs (i : I.Coord) : |z i - t i| ≤ 1 / B ^ 40 := by
    rcases i with e | (e | j)
    · exact (hc.2 e).1
    · exact (hslack e).trans hunit
    · change |point S (x.load j) - I.loadOf s.X j| ≤ _
      apply le_trans _ hunit
      rw [abs_of_nonneg (sub_nonneg.mpr (hr.loadLower j))]
      linarith [hr.loadError j]
  have hrelative (i : I.Coord) : 1 / B ^ 40 ≤ (1 / B ^ 15) * t i := calc
    _ = (1 / B ^ 15) * (1 / B ^ 25) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (ht i).1 (by positivity)
  refine ⟨hc.1, ?_, fun i => ⟨habs i, (habs i).trans (hrelative i)⟩⟩
  intro i
  change 0 < z i
  have htpos : 0 < 1 / B ^ 25 := by positivity
  linarith [(abs_le.mp (habs i)).1, (ht i).1, apply_error_half B hB.two_le]

end BlockFlow.Ipm.GridTrim

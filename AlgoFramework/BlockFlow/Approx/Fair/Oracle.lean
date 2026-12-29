import BlockFlow.Approx.Fair.Response
import BlockFlow.Approx.Fair.Accuracy
import BlockFlow.Approx.Fair.Average

/-!
# L8: approximate routing for a directed box

D26. For any zero-sum target, return a violating cut or a feasible
augmentation with small errors on every row. The learning rate η/36
bounds both signed average gains by η/12.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen BlockFlow.Gen.CutCoords

variable {n m : ℕ} {I : Type} [Fintype I]
    (G : Digraph n m) (b : Fin n → ℝ) (u : Box m) (rows : I → Row n m)

/-- Solve for all constraints at once. The certificate branch
returns its cut directly. The other branch averages the actions. -/
noncomputable def routeOrCut (η : ℝ) : Finset (Fin n) ⊕ (Fin m → ℝ) :=
  ((rowGame G b u rows).solve (η / 36)).map id meanFlow

/-- Postcondition independent of the implementation of the row solver. -/
def RoutingAnswer (η : ℝ) : Finset (Fin n) ⊕ (Fin m → ℝ) → Prop
  | .inl X => Violation G b u X
  | .inr h => u.Fits h ∧ ∀ i, Accurate G b h (rows i).cap (rows i).cut η

-- Sketch: Apply the generic response theorem. Both signs of the
-- mean of all returned actions satisfy the normalized error bound.
-- Convert this to absolute error on each row.
theorem routeOrCut_correct [Nonempty I] {c : Fin m → ℝ} (hu : u.Valid c)
    (hb : ZeroSum b) (hw : ∀ i e, u.width e ≤ (rows i).cap e)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    RoutingAnswer G b u rows η (routeOrCut G b u rows η) := by
  have hc := rowGame_contract G b u rows hu hb hw
  have ha := hc.solve_answer (by positivity : 0 < η / 36) (by linarith)
  unfold routeOrCut
  cases he : (rowGame G b u rows).solve (η / 36) with
  | inl X =>
    rw [he] at ha
    exact ha
  | inr xs =>
    rw [he] at ha
    obtain ⟨_, hn, hxs, hg⟩ := ha
    have hh := Box.fits_mean xs hxs hn
    refine ⟨hh, fun i => (rows i).accurate_of_gain G b hu hh (hw i) hη hη1 ?_⟩
    intro s
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (xs.length : ℝ))
    rw [Row.gain_mean _ _ _ _ hn, show η / 12 = 3 * (η / 36) by ring]
    exact hg (i, s)

end BlockFlow.Approx.Fair

import BlockFlow.Impl.Fair.MWU

/-!
# Logarithmic payoff bound for actual directed responses

The generic multiplicative-weights potential argument needs only
bounded actions and nonpositive weighted gain. The actual opaque
response satisfies this contract. Apply the same result-cons and
weight-update inequalities by induction over the executable loop;
the chosen violated threshold need not be the same one as the
mathematical reference oracle.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords BlockFlow.Gen Finset

variable {n m L : ℕ} (G : Digraph n m) (d : RowData n m L)
variable (u : BoxData ℝ m) (b : Fin n → ℝ) (caps : Fin L → Fin m → ℝ)

/-- Decode the actual certificate/action-list result. -/
def decodeWeights (out : Sum (Vector Bool n) (List (Fin m → ℝ))) :
    Sum (Finset (Fin n)) (List (Fin m → ℝ)) := out.map cutSet id

-- Sketch: The loop consumes exactly K successful actions or stops
-- with a violated cut. Every actual action is bounded and has
-- nonpositive weighted payoff. Log-update and total-mass monotonicity
-- give the generic MWU result for its actual chosen list.
theorem runWeightsM_correct (hd : d.WellFormed G) {c : Fin m → ℝ}
    (hu : u.model.Valid c) (hb : ZeroSum b) (hcap : ∀ i e, u.model.width e ≤ caps i e)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (K : ℕ) (w : Fin L → ℝ × ℝ) (hw : ∀ i, 0 < signed w i)
    {M : ℝ} (hm : ∑ i, signed w i ≤ M) :
    (rowGame G b u.model (d.model caps)).Result ρ u.model.Fits (Violation G b u.model)
      M K (signed w) (decodeWeights
        (evalExact (runWeightsM G d d.members u b 0 1 ρ (rowInv G b d caps) K w))) := by
  let game := rowGame G b u.model (d.model caps)
  have hcontract := rowGame_contract G b u.model (d.model caps) hu hb hcap
  induction K generalizing w with
  | zero =>
    change game.Result ρ u.model.Fits (Violation G b u.model) M 0 (signed w) (.inr [])
    refine ⟨rfl, by simp, ?_⟩
    intro i
    have hle : signed w i ≤ M :=
      (single_le_sum (fun j _ => (hw j).le) (mem_univ i)).trans hm
    simpa [Weights.Game.total] using Real.log_le_log (hw i) hle
  | succ K ih =>
    let out := evalExact (responseM G d d.members u b 0 (rowInv G b d caps) w)
    have ho : ResponsePost G b u d caps w out := responseM_correct G b u d caps w hu hb
    unfold runWeightsM
    rw [evalExact_bind]
    cases he : out with
    | inl S =>
      rw [he] at ho
      erw [show evalExact (responseM G d d.members u b 0 (rowInv G b d caps) w) = .inl S from he]
      exact ho
    | inr a =>
      erw [show evalExact (responseM G d d.members u b 0 (rowInv G b d caps) w) = .inr a from he]
      rw [he] at ho
      obtain ⟨haf, hae, hpay⟩ := ho
      let w' := evalExact (updateM d 0 1 ρ (rowInv G b d caps) a.error w)
      have hw' : signed w' = Weights.update ρ (signed w) (game.gain a.flow) := by
        change signed (evalExact (updateM d 0 1 ρ (rowInv G b d caps) a.error w)) = _
        rw [hae]
        exact updateM_eval (G := G) (b := b) (d := d) (caps := caps) hd w ρ a.flow
      have hg := hcontract.bounded a.flow haf
      have hpos : ∀ i, 0 < signed w' i := by
        rw [hw']
        exact Weights.update_pos hρ hρ1 hw hg
      have hmass : ∑ i, signed w' i ≤ M := by
        rw [hw']
        exact (Weights.mass_le hρ hpay).trans hm
      have hi := ih w' hpos hmass
      rw [hw'] at hi
      have hc := Weights.Game.result_cons (d := game) hρ hρ1 hw haf hg hi
      simp only [evalExact_bind, evalExact_pure]
      change game.Result ρ u.model.Fits (Violation G b u.model) M (K + 1) (signed w)
        (decodeWeights ((evalExact (runWeightsM G d d.members u b 0 1 ρ (rowInv G b d caps) K w')).map
          id (List.cons a.flow)))
      cases hrun : evalExact (runWeightsM G d d.members u b 0 1 ρ (rowInv G b d caps) K w') <;>
        rw [hrun] at hc <;> exact hc

end BlockFlow.Impl.Fair

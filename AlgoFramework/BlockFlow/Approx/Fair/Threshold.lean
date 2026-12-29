import BlockFlow.Approx.Fair.ResidualBox

/-!
# Active capacities and the stopping threshold

Li and Li, *A Simple and Fast Algorithm for Fair Cuts*, §2. Every
mutable crossing edge has directed residual capacity strictly above
θ times its original capacity. Hence the active boundary is at most
R/θ, and every positive residual exceeds θ times the minimum positive
capacity. Zero residual implies all crossing edges meet the required
forward saturation.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: The failed freezing test means the forward flow is less than
-- (1−θ)c. Subtracting it from c gives the strict lower bound.
theorem residualBox_active_edge {c f : Fin m → ℝ} {S : Finset (Fin n)} {θ : ℝ} {e : Fin m}
    (he : G.Crosses S e) (hactive : ¬ frozen G c f S θ e) :
    θ * c e < residualEdge G (residualBox G c f S θ) S e := by
  rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have hlt : f e < (1 - θ) * c e := by
      exact lt_of_not_ge fun h => hactive (Or.inl ⟨ht, hh, h⟩)
    simp [residualEdge, residualBox, hactive, ht, hh]
    linarith
  · have hlt : -f e < (1 - θ) * c e := by
      exact lt_of_not_ge fun h => hactive (Or.inr ⟨hh, ht, h⟩)
    simp [residualEdge, residualBox, hactive, ht, hh]
    linarith

-- Sketch: Frozen edges have zero residual arms. A noncrossing edge contributes
-- zero to the directed boundary regardless of its residual box.
theorem residualBox_inactive_edge_zero {c f : Fin m → ℝ} {S : Finset (Fin n)}
    {θ : ℝ} {e : Fin m} (he : frozen G c f S θ e ∨ ¬ G.Crosses S e) :
    residualEdge G (residualBox G c f S θ) S e = 0 := by
  rcases he with hf | hx
  · simp [residualEdge, residualBox, hf]
  · by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
      simp [residualEdge, Digraph.Crosses, ht, hh] at hx ⊢

-- Sketch: Sum the active-edge inequality over crossing mutable edges. All other
-- terms have width or boundary contribution zero.
theorem residualBox_active_boundary (c f : Fin m → ℝ) (S : Finset (Fin n)) (θ : ℝ) :
    θ * G.boundary (residualBox G c f S θ).width S ≤
      residual G (residualBox G c f S θ) S := by
  unfold Digraph.boundary
  rw [mul_sum]
  change (∑ e, θ * (if G.Crosses S e then (residualBox G c f S θ).width e else 0)) ≤
    ∑ e, residualEdge G (residualBox G c f S θ) S e
  apply sum_le_sum
  intro e _
  by_cases hx : G.Crosses S e
  · rw [if_pos hx, residualBox_width]
    by_cases he : frozen G c f S θ e
    · rw [if_pos he, mul_zero, residualBox_inactive_edge_zero G (Or.inl he)]
    · rw [if_neg he]
      exact (residualBox_active_edge G hx he).le
  · rw [if_neg hx, mul_zero, residualBox_inactive_edge_zero G (Or.inr hx)]

-- Sketch: A residual edge contribution is at most the sum of both available
-- directional arm weights, bounded by twice the original capacity.
theorem residualEdge_le_two_cap {u : Box m} {c : Fin m → ℝ} (hu : u.Valid c)
    (S : Finset (Fin n)) (e : Fin m) : residualEdge G u S e ≤ 2 * c e := by
  refine le_trans ?_ (hu.bound e)
  unfold residualEdge
  exact add_le_add (by split_ifs; exacts [le_rfl, hu.fwd e])
    (by split_ifs; exacts [le_rfl, hu.back e])

-- Sketch: Select an edge of positive residual contribution. It is mutable,
-- crossing, and has positive original capacity, so its residual contribution
-- exceeds θ times the minimum positive capacity. Nonnegativity of the others
-- bounds that contribution by the full residual.
theorem residualBox_positive_lower {c f : Fin m → ℝ} (hf : ∀ e, |f e| ≤ c e)
    (S : Finset (Fin n)) {θ δ : ℝ} (hθ : 0 < θ) (hδ : ∀ e, 0 < c e → δ ≤ c e)
    (hR : 0 < residual G (residualBox G c f S θ) S) :
    θ * δ < residual G (residualBox G c f S θ) S := by
  let u := residualBox G c f S θ
  have hu := residualBox_valid G hf S θ
  have hnn : ∀ e ∈ (univ : Finset (Fin m)), 0 ≤ residualEdge G u S e :=
    fun e _ => residualEdge_nonneg G hu S e
  change 0 < ∑ e, residualEdge G u S e at hR
  obtain ⟨e, he, hpos⟩ := (Finset.sum_pos_iff_of_nonneg hnn).mp hR
  have hcx : G.Crosses S e := by
    by_contra hnot
    have hz := residualBox_inactive_edge_zero G (c := c) (f := f) (θ := θ) (Or.inr hnot)
    exact (ne_of_gt hpos) hz
  have ha : ¬ frozen G c f S θ e := by
    intro hfr
    exact (ne_of_gt hpos) (residualBox_inactive_edge_zero G (Or.inl hfr))
  have hc : 0 < c e := by linarith [residualEdge_le_two_cap G hu S e]
  calc
    θ * δ ≤ θ * c e := mul_le_mul_of_nonneg_left (hδ e hc) hθ.le
    _ < residualEdge G u S e := residualBox_active_edge G hcx ha
    _ ≤ residual G u S := Finset.single_le_sum hnn he

-- Sketch: If a crossing edge were mutable, its positive residual contribution
-- would contradict a total residual of zero. The lower bound is strict even on
-- zero-capacity edges, which are always frozen whenever they cross the cut.
theorem residualBox_all_frozen {c f : Fin m → ℝ} (hf : ∀ e, |f e| ≤ c e)
    (S : Finset (Fin n)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hR : residual G (residualBox G c f S θ) S = 0) :
    ∀ e, G.Crosses S e → frozen G c f S θ e := by
  intro e he
  by_contra ha
  have hu := residualBox_valid G hf S θ
  have hpos := residualBox_active_edge G he ha
  have hnonneg : 0 ≤ θ * c e := mul_nonneg hθ ((abs_nonneg _).trans (hf e))
  have hle : residualEdge G (residualBox G c f S θ) S e ≤
      residual G (residualBox G c f S θ) S :=
    Finset.single_le_sum (fun e _ => residualEdge_nonneg G hu S e) (mem_univ e)
  linarith

-- Sketch: Every crossing edge is frozen, and its orientation uniquely determines
-- the sign of the forward saturation inequality.
theorem residualBox_saturation {c f : Fin m → ℝ} (hf : ∀ e, |f e| ≤ c e)
    (S : Finset (Fin n)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hR : residual G (residualBox G c f S θ) S = 0) :
    ∀ e, (G.tail e ∈ S → G.head e ∉ S → (1 - θ) * c e ≤ f e) ∧
      (G.head e ∈ S → G.tail e ∉ S → (1 - θ) * c e ≤ -f e) := by
  intro e
  constructor
  · intro ht hh
    have hfr := residualBox_all_frozen G hf S hθ hR e (Or.inl ⟨ht, hh⟩)
    simpa [frozen, ht, hh] using hfr
  · intro hh ht
    have hfr := residualBox_all_frozen G hf S hθ hR e (Or.inr ⟨ht, hh⟩)
    simpa [frozen, ht, hh] using hfr

end BlockFlow.Approx.Fair

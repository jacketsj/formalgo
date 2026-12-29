import BlockFlow.Ipm.Saddle

/-!
# Local Lipschitz bound for the refinement operator (paper §5.2 "Local smoothness"), task P6a

For the system of P8c, coordinate `c` of `F` is
`X_c/(αh)·(c_c + [τ gC(z')]_c − k_c/(X_c(1 + h r_c)) − (Aᵀy)_c)` with `z'` the moved loads.
If two points both keep `1 + h r ≥ θ > 0` and differ by at most `δ` per coordinate, and the cost
gradient is `L_C`-Lipschitz (sup norm) on the moved loads, then
`|F r c − F r' c| ≤ (k_max/(α θ²) + τ X_max² L_C/α) · δ`.
For linear costs (max flow) `L_C = 0`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow Finset

variable {I : BlockInstance}

-- Sketch: unfold `system`'s F at both points (on the domain `moved` is X(1 + h r)). The c-terms
-- and Aᵀy-terms cancel. Barrier term: X_c/(αh)·k_c/X_c·|1/(1 + h r'_c) − 1/(1 + h r_c)| =
-- k_c/(αh)·h|r_c − r'_c|/((1+hr_c)(1+hr'_c)) ≤ k_c/(α θ²)·δ ≤ kmax/(αθ²)·δ. Cost term (load
-- coordinates only): X_c/(αh)·τ|gC(z) − gC(z')|_j ≤ X_c τ L_C max_j |z_j − z'_j|/(αh) and
-- |z_j − z'_j| = X_j h |r_j − r'_j| ≤ X_max h δ, giving τ X_max² L_C δ/α.
/-- Local Lipschitz bound of the refinement operator `F`. -/
theorem F_lipschitz (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    {θ δ kmax Xmax LC : ℝ} (hθ : 0 < θ) (hδ : 0 ≤ δ) (hLC : 0 ≤ LC)
    (hk : ∀ i, I.mult i ≤ kmax) (hX : ∀ i, X i ≤ Xmax)
    (hgC : ∀ z z' : Fin I.J → ℝ, (∀ j, 0 < z j) → (∀ j, 0 < z' j) → ∀ d : ℝ,
      (∀ j, |z j - z' j| ≤ d) → ∀ j, |gC z j - gC z' j| ≤ LC * d)
    (r r' : Fin (Fintype.card I.Coord) → ℝ)
    (hr : ∀ c, θ ≤ 1 + h * r c) (hr' : ∀ c, θ ≤ 1 + h * r' c)
    (hclose : ∀ c, |r c - r' c| ≤ δ) (c : Fin (Fintype.card I.Coord)) :
    |(system X y st gC 𝒞 hyp hτ).F r c - (system X y st gC 𝒞 hyp hτ).F r' c| ≤
      (kmax / (α * θ ^ 2) + st.tau * Xmax ^ 2 * LC / α) * δ := by
  classical
  let c' : I.Coord := (Fintype.equivFin I.Coord).symm c
  let rC : I.Coord → ℝ := fun d => r (Fintype.equivFin I.Coord d)
  let rC' : I.Coord → ℝ := fun d => r' (Fintype.equivFin I.Coord d)
  let a : I.Coord → ℝ := moved I X h rC
  let b : I.Coord → ℝ := moved I X h rC'
  have hα : 0 < α := hyp.α_pos
  have hh : 0 < h := hyp.h_pos
  have hXpos : ∀ i, 0 < X i := hyp.pos
  have hXc' : 0 < X c' := hXpos c'
  have hXmax : 0 < Xmax := lt_of_lt_of_le hXc' (hX c')
  have hfac : ∀ d : I.Coord, θ ≤ 1 + h * rC d := by
    intro d
    simpa [rC] using hr (Fintype.equivFin I.Coord d)
  have hfac' : ∀ d : I.Coord, θ ≤ 1 + h * rC' d := by
    intro d
    simpa [rC'] using hr' (Fintype.equivFin I.Coord d)
  have ha_eq : ∀ d : I.Coord, a d = X d * (1 + h * rC d) := by
    intro d
    have hpos : 0 < 1 + h * rC d := lt_of_lt_of_le hθ (hfac d)
    simp only [a, moved, if_pos hpos]
  have hb_eq : ∀ d : I.Coord, b d = X d * (1 + h * rC' d) := by
    intro d
    have hpos : 0 < 1 + h * rC' d := lt_of_lt_of_le hθ (hfac' d)
    simp only [b, moved, if_pos hpos]
  have hclose_all : ∀ d : I.Coord, |rC d - rC' d| ≤ δ := by
    intro d
    simpa [rC, rC'] using hclose (Fintype.equivFin I.Coord d)
  have hαh : 0 < α * h := mul_pos hα hh
  have hcost_nonneg : 0 ≤ st.tau * Xmax ^ 2 * LC / α :=
    div_nonneg (mul_nonneg (mul_nonneg hτ (sq_nonneg Xmax)) hLC) hα.le
  -- rewrite the two F values
  have hFr : (system X y st gC 𝒞 hyp hτ).F r c =
      X c' / (α * h) * (I.gradPsi gC st a c' - I.AT y c') := by
    simp only [system, systemWith]
    rfl
  have hFr' : (system X y st gC 𝒞 hyp hτ).F r' c =
      X c' / (α * h) * (I.gradPsi gC st b c' - I.AT y c') := by
    simp only [system, systemWith]
    rfl
  rw [hFr, hFr']
  have hdiff : X c' / (α * h) * (I.gradPsi gC st a c' - I.AT y c') -
      X c' / (α * h) * (I.gradPsi gC st b c' - I.AT y c') =
      X c' / (α * h) * (I.gradPsi gC st a c' - I.gradPsi gC st b c') := by ring
  rw [hdiff]
  -- generic barrier estimate
  have hbar : ∀ (d : I.Coord) (k : ℝ), 0 ≤ k → k ≤ kmax →
      |X d / (α * h) * (k * (1 / b d - 1 / a d))| ≤
        (kmax / (α * θ ^ 2)) * δ := by
    intro d k hk0 hkk
    have hXne : X d ≠ 0 := (hXpos d).ne'
    have hfa : 0 < 1 + h * rC d := lt_of_lt_of_le hθ (hfac d)
    have hfb : 0 < 1 + h * rC' d := lt_of_lt_of_le hθ (hfac' d)
    have hval : 1 / b d - 1 / a d =
        h * (rC d - rC' d) / (X d * ((1 + h * rC d) * (1 + h * rC' d))) := by
      rw [hb_eq d, ha_eq d]
      field_simp [hXne, hfa.ne', hfb.ne']
      ring
    rw [hval]
    have heq : X d / (α * h) *
        (k * (h * (rC d - rC' d) /
          (X d * ((1 + h * rC d) * (1 + h * rC' d))))) =
        k * (rC d - rC' d) /
          (α * ((1 + h * rC d) * (1 + h * rC' d))) := by
      field_simp [hXne, hα.ne', hh.ne', hfa.ne', hfb.ne']
    rw [heq]
    have hden : 0 < α * ((1 + h * rC d) * (1 + h * rC' d)) := by positivity
    rw [abs_div, abs_of_pos hden]
    have hnum : |k * (rC d - rC' d)| = k * |rC d - rC' d| := by
      rw [abs_mul, abs_of_nonneg hk0]
    rw [hnum]
    have hθ2 : 0 < θ ^ 2 := by positivity
    have hden_ge : α * θ ^ 2 ≤ α * ((1 + h * rC d) * (1 + h * rC' d)) := by
      apply mul_le_mul_of_nonneg_left _ hα.le
      nlinarith [hfac d, hfac' d, hθ]
    have hstep1 : k * |rC d - rC' d| /
        (α * ((1 + h * rC d) * (1 + h * rC' d))) ≤
        k * δ / (α * ((1 + h * rC d) * (1 + h * rC' d))) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact mul_le_mul_of_nonneg_left (hclose_all d) hk0
    have hstep2 : k * δ / (α * ((1 + h * rC d) * (1 + h * rC' d))) ≤
        kmax * δ / (α * θ ^ 2) := by
      rw [div_le_div_iff₀ hden (mul_pos hα hθ2)]
      have h1 : k * δ * (α * θ ^ 2) ≤ kmax * δ * (α * θ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hα.le hθ2.le)
        exact mul_le_mul_of_nonneg_right hkk hδ
      have h2 : kmax * δ * (α * θ ^ 2) ≤
          kmax * δ * (α * ((1 + h * rC d) * (1 + h * rC' d))) := by
        apply mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (hk0.trans hkk) hδ)
      exact h1.trans h2
    have hstep3 : kmax * δ / (α * θ ^ 2) = (kmax / (α * θ ^ 2)) * δ := by ring
    exact hstep1.trans (hstep2.trans hstep3.le)
  -- coordinate-wise estimate
  have key : ∀ d : I.Coord,
      |X d / (α * h) * (I.gradPsi gC st a d - I.gradPsi gC st b d)| ≤
        (kmax / (α * θ ^ 2) + st.tau * Xmax ^ 2 * LC / α) * δ := by
    intro d
    rcases d with e | e | j
    · -- flow coordinate
      simp only [BlockInstance.gradPsi]
      have hsub : (st.c (.inl e) - 1 / a (.inl e)) -
          (st.c (.inl e) - 1 / b (.inl e)) =
          (1 : ℝ) * (1 / b (.inl e) - 1 / a (.inl e)) := by ring
      rw [hsub]
      have hk1 : (1 : ℝ) ≤ kmax := by
        have h := hk (.inl e)
        simpa [BlockInstance.mult] using h
      have hb1 := hbar (.inl e) 1 zero_le_one hk1
      calc |X (.inl e) / (α * h) *
            ((1 : ℝ) * (1 / b (.inl e) - 1 / a (.inl e)))|
          ≤ (kmax / (α * θ ^ 2)) * δ := hb1
        _ ≤ (kmax / (α * θ ^ 2) + st.tau * Xmax ^ 2 * LC / α) * δ := by
            apply mul_le_mul_of_nonneg_right _ hδ
            linarith [hcost_nonneg]
    · -- slack coordinate
      simp only [BlockInstance.gradPsi]
      have hsub : (st.c (.inr (.inl e)) - 1 / a (.inr (.inl e))) -
          (st.c (.inr (.inl e)) - 1 / b (.inr (.inl e))) =
          (1 : ℝ) * (1 / b (.inr (.inl e)) - 1 / a (.inr (.inl e))) := by ring
      rw [hsub]
      have hk1 : (1 : ℝ) ≤ kmax := by
        have h := hk (.inr (.inl e))
        simpa [BlockInstance.mult] using h
      have hb1 := hbar (.inr (.inl e)) 1 zero_le_one hk1
      calc |X (.inr (.inl e)) / (α * h) *
            ((1 : ℝ) * (1 / b (.inr (.inl e)) - 1 / a (.inr (.inl e))))|
          ≤ (kmax / (α * θ ^ 2)) * δ := hb1
        _ ≤ (kmax / (α * θ ^ 2) + st.tau * Xmax ^ 2 * LC / α) * δ := by
            apply mul_le_mul_of_nonneg_right _ hδ
            linarith [hcost_nonneg]
    · -- load coordinate
      let z : Fin I.J → ℝ := I.loadOf a
      let z' : Fin I.J → ℝ := I.loadOf b
      have hz_pos : ∀ j', 0 < z j' := by
        intro j'
        change 0 < a (.inr (.inr j'))
        rw [ha_eq]
        apply mul_pos (hXpos _)
        exact lt_of_lt_of_le hθ (hfac (.inr (.inr j')))
      have hz'_pos : ∀ j', 0 < z' j' := by
        intro j'
        change 0 < b (.inr (.inr j'))
        rw [hb_eq]
        apply mul_pos (hXpos _)
        exact lt_of_lt_of_le hθ (hfac' (.inr (.inr j')))
      have hzdiff : ∀ j', |z j' - z' j'| ≤ Xmax * h * δ := by
        intro j'
        have hzeq : z j' - z' j' =
            X (.inr (.inr j')) *
              (h * (rC (.inr (.inr j')) - rC' (.inr (.inr j')))) := by
          change a (.inr (.inr j')) - b (.inr (.inr j')) = _
          rw [ha_eq, hb_eq]
          ring
        rw [hzeq]
        have hXne : 0 < X (.inr (.inr j')) := hXpos _
        rw [abs_mul, abs_of_pos hXne, abs_mul, abs_of_pos hh]
        calc X (.inr (.inr j')) * (h * |rC (.inr (.inr j')) - rC' (.inr (.inr j'))|)
            ≤ X (.inr (.inr j')) * (h * δ) := by
              apply mul_le_mul_of_nonneg_left _ hXne.le
              exact mul_le_mul_of_nonneg_left (hclose_all _) hh.le
          _ ≤ Xmax * (h * δ) := by
              apply mul_le_mul_of_nonneg_right (hX _) (mul_nonneg hh.le hδ)
          _ = Xmax * h * δ := by ring
      have hg := hgC z z' hz_pos hz'_pos (Xmax * h * δ) hzdiff j
      have hcost_abs :
          |X (.inr (.inr j)) / (α * h) * (st.tau * (gC z j - gC z' j))| ≤
            (st.tau * Xmax ^ 2 * LC / α) * δ := by
        have hXnon : 0 ≤ X (.inr (.inr j)) := (hXpos _).le
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hXnon hαh.le),
          abs_of_nonneg hτ]
        calc X (.inr (.inr j)) / (α * h) * (st.tau * |gC z j - gC z' j|)
            ≤ X (.inr (.inr j)) / (α * h) *
                (st.tau * (LC * (Xmax * h * δ))) := by
              apply mul_le_mul_of_nonneg_left _ (div_nonneg hXnon hαh.le)
              exact mul_le_mul_of_nonneg_left hg hτ
          _ = X (.inr (.inr j)) * st.tau * LC * Xmax * δ / α := by
              field_simp [hα.ne', hh.ne']
          _ ≤ Xmax * st.tau * LC * Xmax * δ / α := by
              apply div_le_div_of_nonneg_right _ hα.le
              calc X (.inr (.inr j)) * st.tau * LC * Xmax * δ
                  = X (.inr (.inr j)) * (st.tau * LC * Xmax * δ) := by ring
                _ ≤ Xmax * (st.tau * LC * Xmax * δ) := by
                    apply mul_le_mul_of_nonneg_right (hX _)
                    exact mul_nonneg (mul_nonneg (mul_nonneg hτ hLC) hXmax.le) hδ
                _ = Xmax * st.tau * LC * Xmax * δ := by ring
          _ = (st.tau * Xmax ^ 2 * LC / α) * δ := by ring
      have hsplit :
          I.gradPsi gC st a (.inr (.inr j)) - I.gradPsi gC st b (.inr (.inr j)) =
          st.tau * (gC z j - gC z' j) +
            (I.groupSize j : ℝ) *
              (1 / b (.inr (.inr j)) - 1 / a (.inr (.inr j))) := by
        simp only [BlockInstance.gradPsi]
        ring
      rw [hsplit]
      have htri :
          |X (.inr (.inr j)) / (α * h) *
              (st.tau * (gC z j - gC z' j) +
                (I.groupSize j : ℝ) *
                  (1 / b (.inr (.inr j)) - 1 / a (.inr (.inr j))))| ≤
          |X (.inr (.inr j)) / (α * h) * (st.tau * (gC z j - gC z' j))| +
          |X (.inr (.inr j)) / (α * h) *
              ((I.groupSize j : ℝ) *
                (1 / b (.inr (.inr j)) - 1 / a (.inr (.inr j))))| := by
        have hring : X (.inr (.inr j)) / (α * h) *
              (st.tau * (gC z j - gC z' j) +
                (I.groupSize j : ℝ) *
                  (1 / b (.inr (.inr j)) - 1 / a (.inr (.inr j)))) =
            X (.inr (.inr j)) / (α * h) * (st.tau * (gC z j - gC z' j)) +
            X (.inr (.inr j)) / (α * h) *
              ((I.groupSize j : ℝ) *
                (1 / b (.inr (.inr j)) - 1 / a (.inr (.inr j)))) := by ring
        rw [hring]
        exact abs_add_le _ _
      have hk_grp : (I.groupSize j : ℝ) ≤ kmax := by
        have h := hk (.inr (.inr j))
        simpa [BlockInstance.mult] using h
      have hbar_j := hbar (.inr (.inr j)) (I.groupSize j : ℝ)
        (by positivity) hk_grp
      calc |X (.inr (.inr j)) / (α * h) *
            (st.tau * (gC z j - gC z' j) +
              (I.groupSize j : ℝ) *
                (1 / b (.inr (.inr j)) - 1 / a (.inr (.inr j))))|
          ≤ |X (.inr (.inr j)) / (α * h) * (st.tau * (gC z j - gC z' j))| +
            |X (.inr (.inr j)) / (α * h) *
              ((I.groupSize j : ℝ) *
                (1 / b (.inr (.inr j)) - 1 / a (.inr (.inr j))))| := htri
        _ ≤ (st.tau * Xmax ^ 2 * LC / α) * δ +
              (kmax / (α * θ ^ 2)) * δ := add_le_add hcost_abs hbar_j
        _ = (kmax / (α * θ ^ 2) + st.tau * Xmax ^ 2 * LC / α) * δ := by ring
  exact key c'

end BlockFlow.Ipm.Saddle

import BlockFlow.Ipm.Saddle

/-!
# Closed form of the block function for linear costs (task P11a)

For a constant cost gradient `gC ≡ w` (linear costs, the max-flow case), the saddle system's
`F` at a constant argument `t` is `a_c (b_c − κ_c / fac(t))` with `fac(t) = 1 + h t` on the
domain and `1` off it (the clamp of `moved`), and explicit coefficients:
`a = X/(αh)`, `κ = k/X` (`k = 1` for flows/slacks, the group size for loads),
`b = c − (Aᵀy)` plus `τ w_j` for load `j`. An implementation evaluates it with O(1) scalar
operations from precomputed coefficient arrays.

Frozen (manager-written, PLAN D11).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow

variable {I : BlockInstance}

/-- The clamp factor of `moved`. -/
noncomputable def fac (h t : ℝ) : ℝ := if 0 < 1 + h * t then 1 + h * t else 1

/-- `a_c = X_c / (α h)`. -/
noncomputable def coefA (X : I.Coord → ℝ) (α h : ℝ) (c : I.Coord) : ℝ := X c / (α * h)

/-- `κ_c = k_c / X_c`. -/
noncomputable def coefK (X : I.Coord → ℝ) : I.Coord → ℝ
  | .inl e => 1 / X (.inl e)
  | .inr (.inl e) => 1 / X (.inr (.inl e))
  | .inr (.inr j) => (I.groupSize j : ℝ) / X (.inr (.inr j))

/-- `b_c = c_c − (Aᵀy)_c (+ τ w_j for loads)`. -/
noncomputable def coefB (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ) : I.Coord → ℝ
  | .inl e => st.c (.inl e) - I.AT y (.inl e)
  | .inr (.inl e) => st.c (.inr (.inl e)) - I.AT y (.inr (.inl e))
  | .inr (.inr j) => st.tau * w j + st.c (.inr (.inr j)) - I.AT y (.inr (.inr j))

-- Sketch: unfold `system` (its `F` field), `moved`, `BlockInstance.gradPsi`, `fac`; the
-- argument `fun d => (fun _ => t) (equivFin d)` is the constant `t`; `moved X h (const t) c'
-- = X c' * fac h t`; for loads `gC = fun _ => w` makes the cost term `τ w j`; then
-- `field_simp`/`ring` (X c' > 0 from `hyp.pos`, fac > 0).
/-- **Closed form.** -/
theorem F_closed (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ} (hyp : Hyp I X 𝒞 (fun _ => w) h α mu)
    (hτ : 0 ≤ st.tau) (c : Fin (Fintype.card I.Coord)) (t : ℝ) :
    (system X y st (fun _ => w) 𝒞 hyp hτ).F (fun _ => t) c =
      coefA X α h ((Fintype.equivFin I.Coord).symm c) *
        (coefB y st w ((Fintype.equivFin I.Coord).symm c) -
          coefK X ((Fintype.equivFin I.Coord).symm c) / fac h t) := by
  have hfac_pos : 0 < fac h t := by
    unfold fac
    split_ifs with hf
    · exact hf
    · norm_num
  have hXpos : ∀ d, 0 < X d := hyp.pos
  have hαh : α * h ≠ 0 := ne_of_gt (mul_pos hyp.α_pos hyp.h_pos)
  have hmoved : ∀ d, moved I X h (fun _ => t) d = X d * fac h t := by
    intro d
    rfl
  unfold system systemWith
  dsimp only
  set c' := (Fintype.equivFin I.Coord).symm c
  rcases c' with e | e | j
  · simp only [coefA, coefB, coefK, BlockInstance.gradPsi, hmoved]
    have hX : X (.inl e) ≠ 0 := ne_of_gt (hXpos (.inl e))
    have hfa : fac h t ≠ 0 := ne_of_gt hfac_pos
    field_simp
    ring
  · simp only [coefA, coefB, coefK, BlockInstance.gradPsi, hmoved]
    have hX : X (.inr (.inl e)) ≠ 0 := ne_of_gt (hXpos (.inr (.inl e)))
    have hfa : fac h t ≠ 0 := ne_of_gt hfac_pos
    field_simp
    ring
  · simp only [coefA, coefB, coefK, BlockInstance.gradPsi, hmoved]
    have hX : X (.inr (.inr j)) ≠ 0 := ne_of_gt (hXpos (.inr (.inr j)))
    have hfa : fac h t ≠ 0 := ne_of_gt hfac_pos
    field_simp
    ring

end BlockFlow.Ipm.Saddle

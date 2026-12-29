import BlockFlow.Ipm.Saddle

/-!
# A3c-f: infeasibility of the moved point against the price columns (task A3f; part of C-A3)

For the saddle system of the refinement step and `r` in the domain, the moved point
`X' = X ∘ (1 + h r)` satisfies, for every price column `k`,
`⟨colQ_k, A X' − b'⟩ = h · (priceResidual_k(r, v) − µ H(v_k))`.
So a solution with price residual ≤ η leaves infeasibility ≤ h(η + µ|H(v_k)|) against every
price column (cut indicators over their weights, and loads).

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow

variable {I : BlockInstance}

-- Sketch: priceResidual = g_k + (Mᵀr)_k + µ H(v_k) (Rbcd `priceResidual`, `MT`); g_k =
-- Σ_row colQ_k row (A X − b')_row / h (the `g` field of `system`); (Mᵀ r)_k = Σ_c X_c (Aᵀ colQ_k)_c r_c
-- = ⟨colQ_k, A(X ∘ r)⟩ (`BlockInstance.pairing_AT`-style identity, reindex by `Fintype.equivFin`);
-- on the domain `moved I X h r = X + h X ∘ r`, so A X' = A X + h A(X ∘ r) (A linear).
theorem infeas_moved (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J)) → ℝ)
    (hr : ∀ c, -1 / h < r c) (k : Fin (Fintype.card (Fin 𝒞.length ⊕ Fin I.J))) :
    ∑ row, colQ I X 𝒞 ((Fintype.equivFin _).symm k) row *
        (I.A (moved I X h (fun d => r (Fintype.equivFin I.Coord d))) row - I.rhs row) =
      h * ((system X y st gC 𝒞 hyp hτ).priceResidual r v k - mu * H (v k)) := by
  let k' : Fin 𝒞.length ⊕ Fin I.J := (Fintype.equivFin _).symm k
  have hk : Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J) k' = k :=
    Equiv.apply_symm_apply _ k
  have hres := priceResidual_eq X y st gC 𝒞 hyp hτ r v k' hr
  rw [hk] at hres
  have hh : h ≠ 0 := hyp.h_pos.ne'
  change ∑ row, colQ I X 𝒞 k' row *
      (I.A (moved I X h (fun d => r (Fintype.equivFin I.Coord d))) row - I.rhs row) =
    h * ((system X y st gC 𝒞 hyp hτ).priceResidual r v k - mu * H (v k))
  rw [hres]
  field_simp
  ring


end BlockFlow.Ipm.Saddle

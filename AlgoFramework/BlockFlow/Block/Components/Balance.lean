import BlockFlow.Block.Components.Graph

/-! # Recovering the original balance equations -/
namespace BlockFlow.Digraph

variable {n m : ℕ} (G : Digraph n m)

theorem joinedWith_inflow {k : ℕ} (num : G.Hub ≃ Fin k) {v : Fin n} (hv : G.root v ≠ v)
    (f : Fin m → ℝ) :
    (G.joinedWith num).inflow f (G.collapseWith num v) = G.inflow f v := by
  simp only [joinedWith, inflow, Function.comp_apply, G.collapseWith_eq num hv]

theorem joined_inflow {v : Fin n} (hv : G.root v ≠ v) (f : Fin m → ℝ) :
    G.joined.inflow f (G.collapse v) = G.inflow f v :=
  G.joinedWith_inflow G.number hv f

-- Sketch: The indicator of any component has zero difference on every edge.
theorem component_sum (v : Fin n) (f : Fin m → ℝ) :
    ∑ w, (if G.root w = v then 1 else 0) * G.inflow f w = 0 := by
  rw [G.sum_mul_inflow (fun w => if G.root w = v then 1 else 0)]
  apply Finset.sum_eq_zero
  intro e _
  have h : G.root (G.tail e) = G.root (G.head e) :=
    G.root_eq (.single ⟨e, Or.inl ⟨rfl,rfl⟩⟩)
  simp [grad, h]

-- Sketch: The only equation lost in each component follows by summing
-- the discrepancies in that component. Every non-root discrepancy vanishes.
theorem recover_balance_with {k : ℕ} (num : G.Hub ≃ Fin k) {f g : Fin m → ℝ}
    (h : ∀ w, (G.joinedWith num).inflow f w = (G.joinedWith num).inflow g w) (v : Fin n) :
    G.inflow f v = G.inflow g v := by
  have ok (w) (hw : G.root w ≠ w) : G.inflow f w = G.inflow g w := by
    rw [← G.joinedWith_inflow num hw, ← G.joinedWith_inflow num hw, h]
  by_cases hv : G.root v = v
  · have hz := congrArg₂ (· - ·) (G.component_sum v f) (G.component_sum v g)
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v] at hz
    · simpa [hv, sub_eq_zero] using hz
    · intro w _ hw
      by_cases hroot : G.root w = v
      · rw [ok w (fun he => hw (he.symm.trans hroot)), sub_self]
      · simp [hroot]
    · simp
  · exact ok v hv

theorem recover_balance {f g : Fin m → ℝ}
    (h : ∀ w, G.joined.inflow f w = G.joined.inflow g w) (v : Fin n) :
    G.inflow f v = G.inflow g v :=
  G.recover_balance_with G.number h v

end BlockFlow.Digraph

import BlockFlow.Approx.Fair.Oracle

/-!
# L8: residual primitive with a single additional progress row

D26. The auxiliary graph's fixed cut list uses its original
capacities. One extra row uses the half-widths of the box.
The directed sweep can return a separating cut at any round.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (cuts : List (Finset (Fin n))) (u : Box m) (S : Finset (Fin n))

/-- The extra row has its own index, even when S already appears
in the fixed list. -/
noncomputable def constraints : Option (Fin cuts.length) → Row n m
  | none => ⟨S, u.width⟩
  | some i => ⟨cuts.get i, c⟩

/-- Route the requested terminal demand, or find a cheap directed cut. -/
noncomputable def primitive (s t : Fin n) (τ η : ℝ) : Finset (Fin n) ⊕ (Fin m → ℝ) :=
  routeOrCut G (target s t τ) u (constraints c cuts u S) η

variable {u c}

-- Sketch: Nonnegative capacity rules out every configuration
-- except a source-side cut carrying strictly less than τ forward.
theorem Violation.separates (hu : u.Valid c) {s t : Fin n} {τ : ℝ} (hτ : 0 < τ)
    {X : Finset (Fin n)} (hx : Violation G (target s t τ) u X) :
    s ∈ X ∧ t ∉ X ∧ residual G u X < τ := by
  unfold Violation at hx
  rw [target_cutDemand] at hx
  have hnonneg := residual_nonneg G hu X
  by_cases hs : s ∈ X <;> by_cases ht : t ∈ X
  all_goals simp only [hs, ht, if_true, if_false, not_true_eq_false, not_false_eq_true,
    true_and, false_and] at hx ⊢
  all_goals linarith

-- Sketch: Every reference capacity dominates the box half-width.
-- Use the row solver with the terminal target and read off the
-- progress row and the cut-list rows separately.
theorem primitive_correct (hu : u.Valid c) (s t : Fin n) {τ η : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (hη1 : η ≤ 1) :
    Reply G c cuts u S s t τ η (primitive G c cuts u S s t τ η) := by
  have hw : ∀ i e, u.width e ≤ (constraints c cuts u S i).cap e := by
    intro i e
    cases i with
    | none => exact le_rfl
    | some _ => exact hu.width_le e
  have ha := routeOrCut_correct G _ u _ hu (target_zeroSum s t τ) hw hη hη1
  unfold primitive
  cases he : routeOrCut G (target s t τ) u (constraints c cuts u S) η with
  | inl X =>
    rw [he] at ha
    exact Violation.separates G hu hτ ha
  | inr h =>
    rw [he] at ha
    obtain ⟨hh, hc⟩ := ha
    refine ⟨hh, ?_, hc none⟩
    intro C hC
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hC
    exact hc (some i)

end BlockFlow.Approx.Fair

import BlockFlow.Approx.Fair.Residual

/-!
# Residual augmentation boxes with threshold freezing

Li and Li, *A Simple and Fast Algorithm for Fair Cuts*, §2. An edge
crossing the current cut is frozen when its signed forward flow is at
least (1−θ) times its capacity. All other edges have the full residual
interval that preserves feasibility of the current flow.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m)

/-- An edge leaving the cut has already reached the required forward saturation. -/
def frozen (c f : Fin m → ℝ) (S : Finset (Fin n)) (θ : ℝ) (e : Fin m) : Prop :=
  (G.tail e ∈ S ∧ G.head e ∉ S ∧ (1 - θ) * c e ≤ f e) ∨
  (G.head e ∈ S ∧ G.tail e ∉ S ∧ (1 - θ) * c e ≤ -f e)

noncomputable instance (c f : Fin m → ℝ) (S : Finset (Fin n)) (θ : ℝ) :
    DecidablePred (frozen G c f S θ) := Classical.decPred _

/-- The residual box after freezing saturated crossing edges. -/
noncomputable def residualBox (c f : Fin m → ℝ) (S : Finset (Fin n)) (θ : ℝ) : Box m where
  fwd e := if frozen G c f S θ e then 0 else c e - f e
  back e := if frozen G c f S θ e then 0 else c e + f e

-- Sketch: Feasibility of f makes c−f and c+f nonnegative. The width before
-- freezing is exactly c; freezing replaces both capacities by zero.
theorem residualBox_valid {c f : Fin m → ℝ} (hf : ∀ e, |f e| ≤ c e)
    (S : Finset (Fin n)) (θ : ℝ) : (residualBox G c f S θ).Valid c := by
  constructor
  · intro e
    have h := (abs_le.mp (hf e)).2
    simp only [residualBox]
    split_ifs <;> linarith
  · intro e
    have h := (abs_le.mp (hf e)).1
    simp only [residualBox]
    split_ifs <;> linarith
  · intro e
    have hc := (abs_nonneg (f e)).trans (hf e)
    simp only [residualBox]
    split_ifs <;> linarith

-- Sketch: The sum of the two residual arm weights is 2c on mutable edges
-- and zero on frozen edges.
theorem residualBox_width (c f : Fin m → ℝ) (S : Finset (Fin n)) (θ : ℝ) (e : Fin m) :
    (residualBox G c f S θ).width e = if frozen G c f S θ e then 0 else c e := by
  simp only [Box.width, residualBox]
  split_ifs <;> ring

-- Sketch: On a frozen edge the augmentation interval has two zero endpoints.
theorem residualBox_frozen_zero {c f h : Fin m → ℝ} {S : Finset (Fin n)} {θ : ℝ}
    (hh : (residualBox G c f S θ).Fits h) {e : Fin m} (he : frozen G c f S θ e) : h e = 0 := by
  have hb := hh e
  simp only [residualBox, he, if_true, neg_zero] at hb
  exact le_antisymm hb.2 hb.1

-- Sketch: The residual box constraints on a mutable edge are precisely the
-- inequalities −c ≤ f+h ≤ c. A frozen edge receives no additional flow.
theorem residualBox_add_feasible {c f h : Fin m → ℝ} {S : Finset (Fin n)} {θ : ℝ}
    (hf : ∀ e, |f e| ≤ c e) (hh : (residualBox G c f S θ).Fits h) :
    ∀ e, |f e + h e| ≤ c e := by
  intro e
  by_cases he : frozen G c f S θ e
  · rw [residualBox_frozen_zero G hh he, add_zero]
    exact hf e
  · have hb := hh e
    simp only [residualBox, he, if_false] at hb
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- The contribution of an edge to the residual directed capacity of a cut. -/
noncomputable def residualEdge (u : Box m) (S : Finset (Fin n)) (e : Fin m) : ℝ :=
  (if G.tail e ∈ S ∧ G.head e ∉ S then u.fwd e else 0) +
  (if G.head e ∈ S ∧ G.tail e ∉ S then u.back e else 0)

-- Sketch: Sum nonnegative directional capacities, with absent directions zero.
theorem residualEdge_nonneg {u : Box m} {c : Fin m → ℝ} (hu : u.Valid c)
    (S : Finset (Fin n)) (e : Fin m) : 0 ≤ residualEdge G u S e := by
  unfold residualEdge
  apply add_nonneg
  · split_ifs; exacts [hu.fwd e, le_rfl]
  · split_ifs; exacts [hu.back e, le_rfl]

-- Sketch: Initially f=0, so each direction has residual capacity at most c,
-- irrespective of the freezing threshold. A crossing edge contributes only once.
theorem residualBox_initial_le (c : Fin m → ℝ) (hc : ∀ e, 0 ≤ c e)
    (S : Finset (Fin n)) (θ : ℝ) : residual G (residualBox G c (fun _ => 0) S θ) S ≤
      ∑ e, c e := by
  unfold residual
  apply sum_le_sum
  intro e _
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
    by_cases he : frozen G c (fun _ => 0) S θ e <;>
    simp [residualBox, ht, hh, he, hc e]

end BlockFlow.Approx.Fair

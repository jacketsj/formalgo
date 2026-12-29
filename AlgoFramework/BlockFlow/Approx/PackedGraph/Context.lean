import BlockFlow.Approx.PackedGraph.Routing
import BlockFlow.Approx.CMGAlmost

/-!
# Cut-matching context on the compact incident graph

The packed context uses the original round count and sparsity parameter.
Parent weights are preserved, including their exterior-edge contribution.
The degree-gap assumption transfers through the parent bijection. Volumes
and balance tests therefore agree for all lifted cuts.
-/

namespace BlockFlow.Gen.IncidentPack

open BlockFlow.Approx BlockFlow.Gen.CutCoords Finset

variable {n m k l : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable {C : CMGContext G c} (p : IncidentPack G C.A k l)

/-- Compact context with the same game budget and sparsity parameter. -/
noncomputable def context : CMGContext p.graph (p.cap c) where
  Ptop := p.restrict C.Ptop
  A := p.localA
  T := C.T
  φ := C.φ
  cap_pos := fun i => C.cap_pos (p.edge i)
  degree_gap := by
    intro w hw
    by_cases h : w ∈ p.localA
    · obtain ⟨v, hv, rfl⟩ := p.covers w h
      rw [p.weight_eq c C.Ptop v hv] at hw ⊢
      exact C.degree_gap v hw
    · simp [dW, h] at hw
  rounds_ge := C.rounds_ge
  phi_pos := C.phi_pos

-- Sketch: On an original parent vertex the compact context's weight is
-- the preserved weighted degree.
theorem context_weight (v : Fin n) (hv : v ∈ C.A) :
    p.context.weight (p.pack v) = C.weight v :=
  p.weight_eq c C.Ptop v hv

-- Sketch: Sum the inverse-image weights using the bijective parent cut.
theorem context_volume (U : Finset (Fin k)) (hU : U ⊆ p.localA) :
    p.context.volume U = C.volume (p.liftSet U) := by
  unfold CMGContext.volume cutDemand
  rw [p.sum_lift U hU]
  exact sum_congr rfl (fun v hv => p.context_weight v (p.liftSet_subset U hv))

-- Sketch: Lifting the whole local parent returns exactly the original one.
theorem context_total : p.context.volume p.localA = C.volume C.A := by
  rw [p.context_volume p.localA Subset.rfl, p.lift_parent]

-- Sketch: The volume and budget of a packed cut and its lift are identical.
theorem context_balanced (U : Finset (Fin k)) (hU : U ⊆ p.localA) :
    p.context.balanced U ↔ C.balanced (p.liftSet U) := by
  unfold CMGContext.balanced
  change p.context.volume p.localA / (6 * C.T) ≤ p.context.volume U ↔ _
  rw [p.context_total, p.context_volume U hU]

-- Sketch: The zero extension of the compact weight agrees with the original
-- weight, which itself vanishes outside the parent.
theorem expand_weight : p.expand p.context.weight = C.weight := by
  funext v
  by_cases hv : v ∈ C.A
  · rw [expand, if_pos hv, p.context_weight v hv]
  · rw [expand, if_neg hv, C.weight_outside hv]

-- Sketch: Inside the parent, a vertex survives precisely when its packed
-- index survives. Outside the parent, both weight functions are zero.
theorem expand_remaining (U : Finset (Fin k)) :
    p.expand (fun w => if w ∈ p.localA \ U then p.context.weight w else 0) =
      fun v => if v ∈ C.A \ p.liftSet U then C.weight v else 0 := by
  funext v
  by_cases hv : v ∈ C.A
  · have hp := (p.inside v).mp hv
    simp [expand, hv, hp, liftSet, p.context_weight v hv]
  · simp [expand, hv]

-- Sketch: The sign-tail parameter and inverse potential threshold both
-- enlarge the required budget when the vertex count increases.
theorem cmgRoundBudget_mono_vertices {a b : ℕ} (hab : a ≤ b) {D δ : ℝ}
    (hD : 0 ≤ D) (hδ : 0 < δ) :
    cmgRoundBudget a D δ ≤ cmgRoundBudget b D δ := by
  have hlam : cmgLambdaNat a ≤ cmgLambdaNat b := by
    unfold cmgLambdaNat
    have h := Nat.clog_mono_right 2 (Nat.add_le_add_right hab 1)
    omega
  have hcast : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hz : cmgZeta b ≤ cmgZeta a := by
    unfold cmgZeta
    apply pow_le_pow_left₀ (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hnum : (a : ℝ) * D ≤ (b : ℝ) * D := mul_le_mul_of_nonneg_right hcast hD
  have hden : cmgZeta b * δ ≤ cmgZeta a * δ := mul_le_mul_of_nonneg_right hz hδ.le
  have hdiv : (a : ℝ) * D / (cmgZeta a * δ) ≤ (b : ℝ) * D / (cmgZeta b * δ) := by
    exact (div_le_div_of_nonneg_right hnum (mul_nonneg (cmgZeta_pos a).le hδ.le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg b) hD)
        (mul_pos (cmgZeta_pos b) hδ) hden)
  unfold cmgRoundBudget BlockFlow.Gen.halvingsFor
  exact max_le_max le_rfl (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ hlam) (Nat.clog_mono_right _ (Nat.ceil_mono hdiv)))

-- Sketch: The local vertex count is at most the original size and the
-- parent volume is identical, so the original round budget suffices.
theorem context_budget {δ : ℝ} (hδ : 0 < δ)
    (hT : cmgRoundBudget n (C.volume C.A) δ ≤ C.T) :
    cmgRoundBudget k (p.context.volume p.context.A) δ ≤ p.context.T := by
  change cmgRoundBudget k (p.context.volume p.localA) δ ≤ C.T
  rw [p.context_total]
  exact (cmgRoundBudget_mono_vertices p.vertex_le (C.volume_nonneg _) hδ).trans hT

end BlockFlow.Gen.IncidentPack

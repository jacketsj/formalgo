import BlockFlow.Approx.CMGCert.Subflow
import BlockFlow.Approx.Hierarchy

/-!
# Source adjustment and sink-budget cancellation

LRW §5.4, Claim `algo-property-3`. A flow of divergence b already has a
prescribed nonnegative source vector s whenever b+s is pointwise at most
a nonnegative sink budget q. Decompose with source max(s,−b) and sink
max(b+s,0), then prune the source down to s. In particular, if a routing
of s receives at most η(s+d), rescaling cancels the part ηs and gives
an exact routing of s to sinks at most η/(1−η) times d.
-/

namespace BlockFlow.Approx.Repair

open BlockFlow Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

-- Sketch: The given flow routes t₀−s₀ with s₀=max(s,−b) and t₀=max(b+s,0).
-- Since s₀≥s and t₀≤q, prune s₀ to the exact desired amount by `x4h_subflow`.
theorem adjust_sources {b s q : Fin n → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hr : Routable G c b κ) (hs : ∀ v, 0 ≤ s v) (hq : ∀ v, 0 ≤ q v)
    (hbudget : ∀ v, b v + s v ≤ q v) :
    ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ q v) ∧
      Routable G c (fun v => t v - s v) κ := by
  let s₀ : Fin n → ℝ := fun v => max (s v) (-b v)
  let t₀ : Fin n → ℝ := fun v => max (b v + s v) 0
  have hs₀ : ∀ v, 0 ≤ s₀ v := fun v => (hs v).trans (le_max_left _ _)
  have ht₀ : ∀ v, 0 ≤ t₀ v := fun v => le_max_right _ _
  have heq : ∀ v, t₀ v - s₀ v = b v := by
    intro v
    unfold t₀ s₀
    rcases le_total (s v) (-b v) with hh | hh
    · rw [max_eq_right hh, max_eq_right (by linarith : b v + s v ≤ 0)]
      ring
    · rw [max_eq_left hh, max_eq_left (by linarith : 0 ≤ b v + s v)]
      ring
  obtain ⟨f, hfdiv, hfedge⟩ := hr
  have hr₀ : Routable G c (fun v => t₀ v - s₀ v) κ :=
    ⟨f, fun v => (hfdiv v).trans (heq v).symm, hfedge⟩
  obtain ⟨t, ht, hroute⟩ := X4hAux.x4h_subflow G c hκ hs₀ ht₀ hr₀
    (fun v => ⟨hs v, le_max_left _ _⟩)
  refine ⟨t, fun v => ⟨(ht v).1, (ht v).2.trans ?_⟩, hroute⟩
  exact max_le (hbudget v) (hq v)

-- Sketch: Scale by a=1/(1−η). The scaled divergence plus the desired original
-- source s is at most aηd, since aηs−as+s=0. Use `adjust_sources` to route the
-- exact original source to sinks bounded by aηd, with congestion aκ.
theorem cancel_sink_budget {s d : Fin n → ℝ} {η κ : ℝ}
    (hs : ∀ v, 0 ≤ s v) (hd : ∀ v, 0 ≤ d v) (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hr : ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ η * (s v + d v)) ∧
      Routable G c (fun v => t v - s v) κ) :
    ∃ t : Fin n → ℝ, (∀ v, 0 ≤ t v ∧ t v ≤ η / (1 - η) * d v) ∧
      Routable G c (fun v => t v - s v) (κ / (1 - η)) := by
  obtain ⟨t, ht, f, hfdiv, hfedge⟩ := hr
  let a : ℝ := 1 / (1 - η)
  have hden : 0 < 1 - η := by linarith
  have ha : 0 ≤ a := div_nonneg (by norm_num) hden.le
  let b : Fin n → ℝ := fun v => a * (t v - s v)
  have hroute : Routable G c b (κ / (1 - η)) := by
    refine ⟨a • f, fun v => ?_, fun e => ?_⟩
    · rw [G.inflow_smul, hfdiv]
    · change |a * f e| ≤ κ / (1 - η) * c e
      rw [abs_mul, abs_of_nonneg ha]
      calc
        _ ≤ a * (κ * c e) := mul_le_mul_of_nonneg_left (hfedge e) ha
        _ = _ := by unfold a; ring
  apply adjust_sources G c (div_nonneg hκ hden.le) hroute hs
    (fun v => mul_nonneg (div_nonneg hη0 hden.le) (hd v))
  intro v
  calc
    b v + s v ≤ a * (η * (s v + d v) - s v) + s v := by
      unfold b
      exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right (ht v).2 _) ha) _
    _ = η / (1 - η) * d v := by unfold a; field_simp [hden.ne']; ring

end BlockFlow.Approx.Repair

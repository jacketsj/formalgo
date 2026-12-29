import BlockFlow.Approx.Fair.Symmetric

/-!
# L8: one contraction of a known routable demand

Use the row solver on a symmetric box, with no designated
progress cut. The vacuous empty row supplies a uniform index type
even for an empty approximator. A routable demand excludes the
failure branch regardless of the chosen rows.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (cuts : List (Finset (Fin n))) (q : ℝ)

/-- Partial routing at fixed accuracy. The zero fallback makes
the call total on demands outside the routability hypothesis. -/
noncomputable def contractFlow (κ : ℝ) (b : Fin n → ℝ) : Fin m → ℝ :=
  let u := symmetric c κ
  match routeOrCut G b u (constraints (κ • c) cuts u ∅) (1 / (2 * q)) with
  | .inl _ => 0
  | .inr f => f

variable {G c cuts q}

-- Sketch: Feasibility excludes every violated cut. The remaining
-- branch lies in the box and meets the fixed cut tolerances, hence
-- half as much congestion suffices for its residual demand.
theorem Fixed.contract (h : Fixed G c cuts q) (hc : ∀ e, 0 ≤ c e) (hq : 1 ≤ q)
    {κ : ℝ} (hk : 0 < κ) {b : Fin n → ℝ} (hb : Routable G c b κ) :
    let f := contractFlow G c cuts q κ b
    (∀ e, |f e| ≤ κ * c e) ∧ Routable G c (remainder G b f) (κ / 2) := by
  let u := symmetric c κ
  let rows := constraints (κ • c) cuts u ∅
  have hu : u.Valid (κ • c) := symmetric_valid hc hk.le
  have hw : ∀ i e, u.width e ≤ (rows i).cap e := by
    intro i e
    cases i with
    | none => exact le_rfl
    | some _ => exact hu.width_le e
  have hq' : 0 < q := by linarith
  have heta : 1 / (2 * q) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have ha := routeOrCut_correct G b u rows hu (sum_zero_of_route hb) hw (by positivity) heta
  simp only [contractFlow]
  cases he : routeOrCut G b u rows (1 / (2 * q)) with
  | inl X =>
    rw [he] at ha
    exact (symmetric_no_violation hb X ha).elim
  | inr f =>
    rw [he] at ha
    obtain ⟨hf, hi⟩ := ha
    refine ⟨fun e => abs_le.mpr (hf e), h.half hq hk hb ?_⟩
    intro C hC
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hC
    exact hi (some i)

end BlockFlow.Approx.Fair

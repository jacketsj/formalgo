import BlockFlow.Approx.CMGCapacity
import BlockFlow.Approx.CMGRound.Basic

/-!
# L10: final fair cut after cut-matching (D22)

LRW §5.4 and App. B, with paths allowed to traverse removed vertices
inside the parent. The original vertex and edge indices are retained.
The source at a remaining vertex counts the edges from it into R. The
extra εφd covers a possible loss through the auxiliary vertex x.
-/

namespace BlockFlow.Approx.Repair

open BlockFlow Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- Boundary degrees on the surviving side of the split of A by R. -/
noncomputable def outer (A R : Finset (Fin n)) (v : Fin n) : ℝ :=
  if v ∈ A \ R then capTo G (indCap G c A) R v else 0

/-- Source capacities on the auxiliary graph. -/
noncomputable def source (P : Fin n → ℕ) (A R : Finset (Fin n)) (ε φ : ℝ)
    (v : Fin n) : ℝ :=
  outer G c A R v + ε * φ * dW G c P A v

/-- Only vertices still active at the end of the game can absorb flow. -/
noncomputable def sink (P : Fin n → ℕ) (A R : Finset (Fin n)) (φ : ℝ)
    (v : Fin n) : ℝ :=
  if v ∈ A \ R then 12 * φ * dW G c P A v else 0

/-- Contract supplied by the fair-cut service on the repair instance. -/
structure Setting (P : Fin n → ℕ) (A R : Finset (Fin n)) (ε φ : ℝ)
    (S : Finset (Fin (n + 3))) (f : Fin (m + (n + (n + n))) → ℝ) : Prop where
  hc : ∀ e, 0 < c e
  hRA : R ⊆ A
  hε0 : 0 < ε
  hε1 : ε ≤ 1
  hφ : 0 < φ
  fair : FairPair (auxGraph G)
    (auxCap G c P A (ε * φ / 2) (source G c P A R ε φ) (sink G c P A R φ))
    (Fin.natAdd n 1) (Fin.natAdd n 2) (1 + ε) S f

/-- A boundary routing in the parent graph. U denotes the entire removed
side R ∪ B. Only A ∖ U can receive flow, which allows the mixing proof to
use the active weighting from the game. -/
def Routing (P : Fin n → ℕ) (A U : Finset (Fin n)) (φ : ℝ) : Prop :=
  ∃ t : Fin n → ℝ,
    (∀ v, 0 ≤ t v ∧ t v ≤ (if v ∈ A \ U then 24 * φ * dW G c P A v else 0)) ∧
    Routable G (indCap G c A) (fun v => t v - outer G c A U v) 2

-- Sketch: This is either a sum of nonnegative induced capacities or zero.
theorem outer_nonneg (hc : ∀ e, 0 ≤ c e) (A R : Finset (Fin n)) (v : Fin n) :
    0 ≤ outer G c A R v := by
  unfold outer
  split
  · exact cmg_capTo_nonneg G _ (cmg_indCap_nonneg G c hc A) R v
  · exact le_rfl

-- Sketch: The boundary term and the additional degree term are nonnegative.
theorem source_nonneg (hc : ∀ e, 0 < c e) (P : Fin n → ℕ) (A R : Finset (Fin n))
    {ε φ : ℝ} (hε : 0 ≤ ε) (hφ : 0 ≤ φ) (v : Fin n) : 0 ≤ source G c P A R ε φ v :=
  add_nonneg (outer_nonneg G c (fun e => (hc e).le) A R v)
    (mul_nonneg (mul_nonneg hε hφ) (x4e_dW_nonneg G c hc P A v))

-- Sketch: Restricting a nonnegative weighting preserves nonnegativity.
theorem sink_nonneg (hc : ∀ e, 0 < c e) (P : Fin n → ℕ) (A R : Finset (Fin n))
    {φ : ℝ} (hφ : 0 ≤ φ) (v : Fin n) : 0 ≤ sink G c P A R φ v := by
  unfold sink
  split
  · exact mul_nonneg (by positivity) (x4e_dW_nonneg G c hc P A v)
  · exact le_rfl

end BlockFlow.Approx.Repair

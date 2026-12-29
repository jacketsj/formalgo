import BlockFlow.Rbcd.Existence
import BlockFlow.Rbcd.Bounds

/-!
# Nonlinear refinement: unrestricted block responses

Paper §5.2, equation (6). Choose the unique mathematical response on
each interior state. A numerical service can subsequently approximate
this response on a block of any dimension.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow.Rbcd BlockFlow.Rbcd.SaddleSystem Finset

abbrev Response (S : SaddleSystem) :=
  (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ

/-- Exact block response supplied by existence for a convex potential. -/
noncomputable def exactResponse {S : SaddleSystem} {φ : (Fin S.N → ℝ) → ℝ}
    (hφ : S.Potential φ) : Response S := by
  classical
  exact fun r v i => if hr : S.Dom r then
    Classical.choose (S.exists_unique_blockResponse hφ hr v i).exists else r

-- Sketch: Choose the witness to the unique block equation.
theorem exactResponse_spec {S : SaddleSystem} {φ : (Fin S.N → ℝ) → ℝ}
    (hφ : S.Potential φ) (r v) (hr : S.Dom r) (i) :
    S.IsBlockResponse r v i (exactResponse hφ r v i) := by
  classical
  unfold exactResponse
  rw [dif_pos hr]
  exact Classical.choose_spec (S.exists_unique_blockResponse hφ hr v i).exists

-- Sketch: The one-step norm estimate bounds every individual coordinate.
theorem exact_response_bound {S : SaddleSystem} {resp : Response S}
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    {r v} (hr : S.Dom r) {Bcut Y : ℝ}
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < Bcut)
    (hY : 7 * (S.N + S.p + Bcut) ≤ Y) (i : Fin S.q) :
    (∀ c, |resp r v i c| ≤ Y) ∧
      ∀ j, |(S.blockStep r v i (resp r v i)).2 j| ≤ Y := by
  have hn := S.norm_after_option hr (resp r v) (hresp r v hr) (Fin.natAdd S.p i)
  simp only [optStep, Fin.addCases_right] at hn
  change (∑ c, |resp r v i c|) + ∑ j, |(S.blockStep r v i (resp r v i)).2 j| ≤ _ at hn
  have ht : (∑ c, |resp r v i c|) + ∑ j, |(S.blockStep r v i (resp r v i)).2 j| ≤ Y := by
    linarith
  constructor
  · intro c
    have hc := single_le_sum (f := fun c => |resp r v i c|) (fun _ _ => abs_nonneg _) (mem_univ c)
    linarith [sum_nonneg (s := univ) (f := fun j => |(S.blockStep r v i (resp r v i)).2 j|)
      (fun _ _ => abs_nonneg _)]
  · intro j
    have hj := single_le_sum (f := fun j => |(S.blockStep r v i (resp r v i)).2 j|)
      (fun _ _ => abs_nonneg _) (mem_univ j)
    linarith [sum_nonneg (s := univ) (f := fun c => |resp r v i c|) (fun _ _ => abs_nonneg _)]

end BlockFlow.Ipm.Nonlinear.Refine

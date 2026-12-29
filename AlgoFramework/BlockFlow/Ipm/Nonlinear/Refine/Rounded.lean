import BlockFlow.Ipm.Nonlinear.Refine.Backend
import BlockFlow.Ipm.Nonlinear.Refine.LocalRegular
import BlockFlow.Rbcd.BlockSolver.Rounded

/-! # Inexact nonlinear trials using rounded ellipsoid search

The upper bound on the norm of exact responses leaves a unit of
slack for the retained ball. Every selected block is solved to the
tolerance of this call's actual retry budget.
-/
namespace BlockFlow.Ipm.Nonlinear.Refine

open Rbcd Rbcd.Budget Finset

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap)

abbrev Services (S : SaddleSystem) :=
  ∀ (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q), BlockSolver.Implementation S i r v

-- Sketch: Both terms in bCoef are bounded by their full sums.
-- The chosen cap has a factor seven while the response uses five.
theorem search_bounds {S : SaddleSystem} {rs vs U} (hu : Initial S rs vs U)
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (hreg : (∑ a, |r a|) + ∑ j, |v j| < cutoff U) (i : Fin S.q) :
    5 * S.bCoef r i + 1 ≤ responseBound U ∧ ∀ a, |r a| ≤ responseBound U := by
  have hcard : ((univ.filter fun a => S.blk a = i).card : ℝ) ≤ S.N := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  have hsum : (∑ a with S.blk a = i, |r a|) ≤ ∑ a, |r a| :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have hv : 0 ≤ ∑ j, |v j| := by positivity
  have hn : 0 ≤ (S.p : ℝ) := by positivity
  have hr : (∑ a, |r a|) ≤ cutoff U := by linarith
  unfold responseBound
  unfold cutoff at *
  constructor
  · unfold SaddleSystem.bCoef
    linarith only [hcard, hsum, hr, hu.one_le, hu.dim, hn]
  · intro a
    have h := single_le_sum (f := fun c => |r c|) (fun _ _ => abs_nonneg _) (mem_univ a)
    linarith only [h, hr, hu.one_le]

noncomputable def roundedResponse (k : ℕ) (m : Services c.saddle) : Response c.saddle :=
  fun r v i => (m r v i).response (responseBound (initialBound c))
    (rootError (initialBound c) k (callPlan c k)) (blockRadius c k) (blockLip c k)

-- Sketch: The exact response witnesses the local estimates, while
-- all answers are obtained from the finite rounded controller.
theorem rounded_callApprox (k : ℕ) (hk : BlockWidth I k) (m : Services c.saddle) :
    CallApprox c k (roundedResponse c k m) := by
  intro r v hr hreg i
  have hw := callResponse_spec c r v hr i
  obtain ⟨rs, vs, _, hu⟩ := call_initial c
  obtain ⟨hsize,hrb⟩ := search_bounds hu hreg i
  have hU : 0 < initialBound c := zero_lt_one.trans_le hu.one_le
  have hR : 0 < responseBound (initialBound c) := by unfold responseBound cutoff; positivity
  have hY : 0 ≤ priceBound (initialBound c) := by unfold priceBound; positivity
  have hω := rootError_pos (S := c.saddle) (k := k) (Lc := k * (2 * overlap + 1))
    hU.le hY (callRadius_pos c) c.valid.eta_pos (callLip_nonneg c)
    (show 0 ≤ (2 * overlap + 1 : ℝ) by positivity)
  exact (m r v i).correct hr hw (call_regular c k hk hr hreg hw) hR hω hsize hrb

noncomputable def roundedBackend (d : Problem I) (q : ℝ) (overlap t k : ℕ)
    (hk : BlockWidth I k) (m : ∀ c : Call d q overlap, Services c.saddle) :
    Solver d q overlap t :=
  approxBackend d q overlap t k hk (fun c => roundedResponse c k (m c))
    (fun c => rounded_callApprox c k hk (m c))

end BlockFlow.Ipm.Nonlinear.Refine

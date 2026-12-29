import BlockFlow.Approx.CMGConclusion
import BlockFlow.Approx.Repair.Cut

/-!
# L10: the cost of repairing an unbalanced game cut

LRW §5.4 with the final fair-cut rule in D22. If the game stops with
a small removed set R, repair the boundary before using the mixing
alternative. The repair increases the removed volume to at most 1/(4T)
of the parent and creates at most 4φ/(3T) times the parent's volume in
boundary capacity.
-/

namespace BlockFlow.Approx.Repair

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

-- Sketch: Use x as a common unit of volume. The initial cut costs
-- at most 2φx and the repair costs at most 6φx, including new sinks.
private theorem cost_bounds {x r b φ δR δB ε w : ℝ}
    (hφ : 0 < φ) (hr : r ≤ x) (hb : 0 ≤ b)
    (hδ : 0 ≤ δB) (hδR : δR ≤ φ * r + φ * x)
    (hw : w ≤ φ * x) (hε₀ : 0 < ε) (hε : ε ≤ 1) (hx : 0 ≤ x)
    (hcut : δB + 12 * φ * b ≤ (1 + ε) * (δR + w)) :
    r + b ≤ 3 / 2 * x ∧ δR + δB ≤ 8 * φ * x := by
  have hsmall := mul_le_mul_of_nonneg_left hr hφ.le
  have hd : δR ≤ 2 * φ * x := by linarith
  have hsum : δB + 12 * φ * b ≤ 6 * φ * x := by
    have haux := mul_le_mul_of_nonneg_left
      (show δR + w ≤ 3 * φ * x by linarith) (show 0 ≤ 1 + ε by positivity)
    linarith [mul_le_mul_of_nonneg_right hε (show 0 ≤ 3 * φ * x by positivity)]
  constructor
  · apply le_of_mul_le_mul_left _ hφ
    linarith
  · linarith [mul_nonneg hφ.le hb]

-- Sketch: The game fairness error is at most 1/(6T), so the extra
-- source budget is at most φ times the balance threshold.
theorem repair_size {C : CMGContext G c} {R : Finset (Fin n)}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (hR : CMGDeterministic C R) (hsmall : ¬ C.balanced R)
    (h : Setting G c C.Ptop C.A R C.ε C.φ S f) :
    C.volume (R ∪ trimB C.A S) ≤ C.volume C.A / (4 * C.T) ∧
    G.boundary (indCap G c C.A) (R ∪ trimB C.A S) ≤ 4 * C.φ * C.volume C.A / (3 * C.T) := by
  let B := trimB C.A S
  let x := C.volume C.A / (6 * C.T)
  have ht : 3 ≤ (C.T : ℝ) := by exact_mod_cast C.rounds_ge
  have he : C.ε ≤ 1 / (6 * C.T : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hx : 0 ≤ x := div_nonneg (C.volume_nonneg _) (by positivity)
  have hw : C.ε * C.φ * C.volume C.A ≤ C.φ * x := by
    calc
      _ ≤ 1 / (6 * C.T) * C.φ * C.volume C.A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he C.phi_pos.le)
          (C.volume_nonneg _)
      _ = _ := by unfold x; ring
  have hd : 0 ≤ G.boundary (indCap G c C.A) B := by
    rw [← outer_sum_boundary]
    exact sum_nonneg fun v _ => outer_nonneg G c (fun e => (h.hc e).le) _ _ v
  have hsp : G.boundary (indCap G c C.A) R ≤ C.φ * C.volume R + C.φ * x := by
    refine hR.sparse.trans (le_of_eq ?_)
    unfold x
    ring
  have hb := cost_bounds C.phi_pos (show C.volume R ≤ x from (lt_of_not_ge hsmall).le)
    (C.volume_nonneg (B \ R)) hd hsp hw h.hε0 h.hε1 hx (repair_cut G c h)
  constructor
  · rw [CMGState.volume_union]
    exact hb.1.trans (le_of_eq (by unfold x; ring))
  · exact (repair_boundary_union G c h).trans (hb.2.trans (le_of_eq (by unfold x; ring)))

end BlockFlow.Approx.Repair

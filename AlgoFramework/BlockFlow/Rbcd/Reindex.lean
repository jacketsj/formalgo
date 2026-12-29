import BlockFlow.Rbcd.System

/-!
# Reindexing a saddle system (task R7)

`S.reindex σN σp σq` is the same system with coordinates, price columns and blocks renumbered
by permutations. Residuals and the domain transfer: at `(r, v)` they equal those of `S` at
`(r ∘ σN, v ∘ σp)`. Use: `Ipm.Saddle.system` numbers through the unspecified
`Fintype.equivFin`; an implementation computes data for an explicit numbering, i.e. for a
reindexed system, and the transfer lets the refinement lemma (P8) apply to its output.

Frozen (manager-written, PLAN D11; the proof fields of `reindex` are yours).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset

variable (S : SaddleSystem)

/-- The renumbered system. -/
def reindex (σN : Fin S.N ≃ Fin S.N) (σp : Fin S.p ≃ Fin S.p) (σq : Fin S.q ≃ Fin S.q) :
    SaddleSystem where
  N := S.N
  p := S.p
  q := S.q
  blk c := σq (S.blk (σN.symm c))
  M c k := S.M (σN.symm c) (σp.symm k)
  g k := S.g (σp.symm k)
  mu := S.mu
  F r c := S.F (fun d => r (σN d)) (σN.symm c)
  lo c := S.lo (σN.symm c)
  mu_pos := S.mu_pos
  mu_le_one := S.mu_le_one
  -- Sketch: reindex the sum by σN (`Equiv.sum_comp`), then `S.col_sum`.
  col_sum := by
    intro j
    have h : ∑ c : Fin S.N, |S.M (σN.symm c) (σp.symm j)|
        = ∑ d : Fin S.N, |S.M d (σp.symm j)| := by
      simpa using (Equiv.sum_comp σN (fun c => |S.M (σN.symm c) (σp.symm j)|)).symm
    exact h.trans_le (S.col_sum (σp.symm j))
  lo_neg := fun c => S.lo_neg _
  -- Sketch: `S.F_local` with r ∘ σN, r' ∘ σN (blocks correspond through σq, injective).
  F_local := by
    intro r r' c h
    change S.F (fun d => r (σN d)) (σN.symm c) =
      S.F (fun d => r' (σN d)) (σN.symm c)
    apply S.F_local (fun d => r (σN d)) (fun d => r' (σN d)) (σN.symm c)
    intro d hd
    apply h (σN d)
    change σq (S.blk (σN.symm (σN d))) = σq (S.blk (σN.symm c))
    simpa using congrArg (fun i => σq i) hd
  -- Sketch: reindex the sum by σN, then `S.F_mono` at r ∘ σN, r' ∘ σN.
  F_mono := by
    intro r r' hr hr'
    change 0 ≤ ∑ c : Fin S.N,
      (S.F (fun d => r (σN d)) (σN.symm c) - S.F (fun d => r' (σN d)) (σN.symm c)) *
        (r c - r' c)
    have hdom : ∀ d, S.lo d < r (σN d) := by
      intro d
      simpa using hr (σN d)
    have hdom' : ∀ d, S.lo d < r' (σN d) := by
      intro d
      simpa using hr' (σN d)
    have h := S.F_mono (fun d => r (σN d)) (fun d => r' (σN d)) hdom hdom'
    have hsum : ∑ c : Fin S.N,
        (S.F (fun d => r (σN d)) (σN.symm c) - S.F (fun d => r' (σN d)) (σN.symm c)) *
          (r c - r' c) =
        ∑ d : Fin S.N,
          (S.F (fun d => r (σN d)) d - S.F (fun d => r' (σN d)) d) *
            (r (σN d) - r' (σN d)) := by
      simpa using (Equiv.sum_comp σN (fun c : Fin S.N =>
        (S.F (fun d => r (σN d)) (σN.symm c) - S.F (fun d => r' (σN d)) (σN.symm c)) *
          (r c - r' c))).symm
    exact hsum.symm ▸ h

variable {S}

-- Sketch: unfold `priceResidual`, `MT`; reindex the sum over c by σN (`Equiv.sum_comp`).
theorem reindex_priceResidual (σN : Fin S.N ≃ Fin S.N) (σp : Fin S.p ≃ Fin S.p)
    (σq : Fin S.q ≃ Fin S.q) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (k : Fin S.p) :
    (S.reindex σN σp σq).priceResidual r v k =
      S.priceResidual (fun d => r (σN d)) (fun j => v (σp j)) (σp.symm k) := by
  change S.g (σp.symm k) + (∑ c, S.M (σN.symm c) (σp.symm k) * r c) +
      S.mu * H (v k) =
    S.g (σp.symm k) + (∑ d, S.M d (σp.symm k) * r (σN d)) +
      S.mu * H (v (σp (σp.symm k)))
  have hsum : ∑ c : Fin S.N, S.M (σN.symm c) (σp.symm k) * r c
      = ∑ d : Fin S.N, S.M d (σp.symm k) * r (σN d) := by
    simpa using (Equiv.sum_comp σN
      (fun c : Fin S.N => S.M (σN.symm c) (σp.symm k) * r c)).symm
  rw [hsum]
  simp

-- Sketch: unfold `primalResidual`, `Mv`; reindex the sum over k by σp.
theorem reindex_primalResidual (σN : Fin S.N ≃ Fin S.N) (σp : Fin S.p ≃ Fin S.p)
    (σq : Fin S.q ≃ Fin S.q) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (c : Fin S.N) :
    (S.reindex σN σp σq).primalResidual r v c =
      S.primalResidual (fun d => r (σN d)) (fun j => v (σp j)) (σN.symm c) := by
  change S.F (fun d => r (σN d)) (σN.symm c) -
      (∑ k, S.M (σN.symm c) (σp.symm k) * v k) + S.mu * H (r c) =
    S.F (fun d => r (σN d)) (σN.symm c) -
      (∑ j, S.M (σN.symm c) j * v (σp j)) + S.mu * H (r (σN (σN.symm c)))
  have hsum : ∑ k : Fin S.p, S.M (σN.symm c) (σp.symm k) * v k
      = ∑ j : Fin S.p, S.M (σN.symm c) j * v (σp j) := by
    simpa using (Equiv.sum_comp σp
      (fun k : Fin S.p => S.M (σN.symm c) (σp.symm k) * v k)).symm
  rw [hsum]
  simp

theorem reindex_dom (σN : Fin S.N ≃ Fin S.N) (σp : Fin S.p ≃ Fin S.p)
    (σq : Fin S.q ≃ Fin S.q) (r : Fin S.N → ℝ) :
    (S.reindex σN σp σq).Dom r ↔ S.Dom (fun d => r (σN d)) := by
  constructor
  · intro h d
    simpa [Dom, reindex] using h (σN d)
  · intro h c
    simpa [Dom, reindex] using h (σN.symm c)

end BlockFlow.Rbcd.SaddleSystem

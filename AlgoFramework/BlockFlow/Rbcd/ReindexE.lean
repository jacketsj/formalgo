import BlockFlow.Rbcd.Reindex

/-!
# Reindexing a saddle system onto other index types (task R7e)

`S.reindexE eN ep eq` renumbers coordinates, columns and blocks by equivalences onto `Fin N'`,
`Fin p'`, `Fin q'` (so the dimensions can be stated in any syntactic form, e.g.
`m + (m + J)`). Residual and domain transfer as for `reindex` (R7).

Frozen (manager-written; proof fields of `reindexE` are yours).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset

variable (S : SaddleSystem)

/-- The renumbered system. -/
def reindexE {N' p' q' : ℕ} (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p')
    (eq : Fin S.q ≃ Fin q') : SaddleSystem where
  N := N'
  p := p'
  q := q'
  blk c := eq (S.blk (eN.symm c))
  M c k := S.M (eN.symm c) (ep.symm k)
  g k := S.g (ep.symm k)
  mu := S.mu
  F r c := S.F (fun d => r (eN d)) (eN.symm c)
  lo c := S.lo (eN.symm c)
  mu_pos := S.mu_pos
  mu_le_one := S.mu_le_one
  col_sum := by
    intro j
    have h : ∑ c : Fin N', |S.M (eN.symm c) (ep.symm j)|
        = ∑ d : Fin S.N, |S.M d (ep.symm j)| := by
      simpa using (Equiv.sum_comp eN (fun c => |S.M (eN.symm c) (ep.symm j)|)).symm
    exact h.trans_le (S.col_sum (ep.symm j))
  lo_neg := fun c => S.lo_neg _
  F_local := by
    intro r r' c h
    change S.F (fun d => r (eN d)) (eN.symm c) =
      S.F (fun d => r' (eN d)) (eN.symm c)
    apply S.F_local (fun d => r (eN d)) (fun d => r' (eN d)) (eN.symm c)
    intro d hd
    apply h (eN d)
    change eq (S.blk (eN.symm (eN d))) = eq (S.blk (eN.symm c))
    simpa using congrArg (fun i => eq i) hd
  F_mono := by
    intro r r' hr hr'
    change 0 ≤ ∑ c : Fin N',
      (S.F (fun d => r (eN d)) (eN.symm c) - S.F (fun d => r' (eN d)) (eN.symm c)) *
        (r c - r' c)
    have hdom : ∀ d, S.lo d < r (eN d) := by
      intro d
      simpa using hr (eN d)
    have hdom' : ∀ d, S.lo d < r' (eN d) := by
      intro d
      simpa using hr' (eN d)
    have h := S.F_mono (fun d => r (eN d)) (fun d => r' (eN d)) hdom hdom'
    have hsum : ∑ c : Fin N',
        (S.F (fun d => r (eN d)) (eN.symm c) - S.F (fun d => r' (eN d)) (eN.symm c)) *
          (r c - r' c) =
        ∑ d : Fin S.N,
          (S.F (fun d => r (eN d)) d - S.F (fun d => r' (eN d)) d) *
            (r (eN d) - r' (eN d)) := by
      simpa using (Equiv.sum_comp eN (fun c : Fin N' =>
        (S.F (fun d => r (eN d)) (eN.symm c) - S.F (fun d => r' (eN d)) (eN.symm c)) *
          (r c - r' c))).symm
    exact hsum.symm ▸ h

variable {S}

theorem reindexE_priceResidual {N' p' q' : ℕ} (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p')
    (eq : Fin S.q ≃ Fin q') (r : Fin N' → ℝ) (v : Fin p' → ℝ) (k : Fin p') :
    (S.reindexE eN ep eq).priceResidual r v k =
      S.priceResidual (fun d => r (eN d)) (fun j => v (ep j)) (ep.symm k) := by
  change S.g (ep.symm k) + (∑ c, S.M (eN.symm c) (ep.symm k) * r c) +
      S.mu * H (v k) =
    S.g (ep.symm k) + (∑ d, S.M d (ep.symm k) * r (eN d)) +
      S.mu * H (v (ep (ep.symm k)))
  have hsum : ∑ c : Fin N', S.M (eN.symm c) (ep.symm k) * r c
      = ∑ d : Fin S.N, S.M d (ep.symm k) * r (eN d) := by
    simpa using (Equiv.sum_comp eN
      (fun c : Fin N' => S.M (eN.symm c) (ep.symm k) * r c)).symm
  rw [hsum]
  simp

theorem reindexE_primalResidual {N' p' q' : ℕ} (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p')
    (eq : Fin S.q ≃ Fin q') (r : Fin N' → ℝ) (v : Fin p' → ℝ) (c : Fin N') :
    (S.reindexE eN ep eq).primalResidual r v c =
      S.primalResidual (fun d => r (eN d)) (fun j => v (ep j)) (eN.symm c) := by
  change S.F (fun d => r (eN d)) (eN.symm c) -
      (∑ k, S.M (eN.symm c) (ep.symm k) * v k) + S.mu * H (r c) =
    S.F (fun d => r (eN d)) (eN.symm c) -
      (∑ j, S.M (eN.symm c) j * v (ep j)) + S.mu * H (r (eN (eN.symm c)))
  have hsum : ∑ k : Fin p', S.M (eN.symm c) (ep.symm k) * v k
      = ∑ j : Fin S.p, S.M (eN.symm c) j * v (ep j) := by
    simpa using (Equiv.sum_comp ep
      (fun k : Fin p' => S.M (eN.symm c) (ep.symm k) * v k)).symm
  rw [hsum]
  simp

theorem reindexE_dom {N' p' q' : ℕ} (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p')
    (eq : Fin S.q ≃ Fin q') (r : Fin N' → ℝ) :
    (S.reindexE eN ep eq).Dom r ↔ S.Dom (fun d => r (eN d)) := by
  constructor
  · intro h d
    simpa [Dom, reindexE] using h (eN d)
  · intro h c
    simpa [Dom, reindexE] using h (eN.symm c)

end BlockFlow.Rbcd.SaddleSystem

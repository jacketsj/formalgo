import BlockFlow.Rbcd.System

/-! # Local conditions needed by block search

The reference vector agrees with the exact response on this block
and is zero elsewhere. The two constants are uniform over calls to
the block solver inside one refinement trial.
-/
namespace BlockFlow.Rbcd.BlockSolver

variable (S : SaddleSystem) (i : Fin S.q)

def restrict (w : Fin S.N → ℝ) (c : Fin S.N) := if S.blk c = i then w c else 0

structure Regular (w : Fin S.N → ℝ) (ρ L : ℝ) : Prop where
  radius_pos : 0 < ρ
  lip_nonneg : 0 ≤ L
  interior : ∀ z : Fin S.N → ℝ, (∀ c, |z c - restrict S i w c| ≤ ρ) → S.Dom z
  lip : ∀ z : Fin S.N → ℝ, S.Dom z → (∀ c, |z c - restrict S i w c| ≤ ρ) →
    ∀ δ, (∀ c, |z c - restrict S i w c| ≤ δ) →
      ∀ c, |S.F z c - S.F (restrict S i w) c| ≤ L * δ

end BlockFlow.Rbcd.BlockSolver

import BlockFlow.Ipm.Nonlinear.Words.Runtime.Image
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Guarantee
import BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalResidual
import BlockFlow.Ipm.Nonlinear.Words.Sampler.Grid

/-! # Assemble the installed program from sparse rows and block routines

The data definitions describe the integer tables for this call. Their
materialization is separate from the clock of the repeated trials. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

open BlockFlow.Gen.NaturalSampler

namespace Setup

noncomputable def bits (t : Trial S D K) :=
  max (max t.sampleBits t.predictBits) (max t.priceResidualBits t.primalResidualBits)

theorem sample_grid (hn : 2^bits t ≤ n) : 2^t.sampleBits ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0<2) ((le_max_left _ _).trans (le_max_left _ _))).trans hn

/-- The members of each block, in ascending order, so that a program can list them
(PLAN D78). -/
noncomputable def members (S : SaddleSystem) : Seed.Rows S :=
  fun i => (List.finRange S.N).filter fun c => decide (S.blk c=i)

theorem members_eq (S : SaddleSystem) (i : Fin S.q) :
    members S i = (List.finRange S.N).filter fun c => decide (S.blk c=i) := rfl

theorem members_nodup (S : SaddleSystem) (i : Fin S.q) : (members S i).Nodup :=
  (List.nodup_finRange _).filter _

@[simp] theorem mem_members (S : SaddleSystem) (i : Fin S.q) (c : Fin S.N) :
    c ∈ members S i ↔ S.blk c=i := by
  simp [members]

theorem length_members (S : SaddleSystem) (i : Fin S.q) :
    (members S i).length = S.blockDim i := by
  rw [SaddleSystem.blockDim, ← List.toFinset_card_of_nodup (members_nodup S i)]
  congr 1
  ext c
  simp

noncomputable def offset (S : SaddleSystem) (n : ℕ) (c : Fin S.N) : Parts :=
  truncateReal n |S.F 0 c|

noncomputable def layout (t : Trial S D K) (n : ℕ) :=
  layoutFor t n (height (S.p+S.q+S.p)) (paddedCount (S.p+S.q+S.p))
    (height S.q) (Sampler.ColumnMasses.canonicalGrid S n).tables

noncomputable def initial (t : Trial S D K) (n : ℕ) :=
  Seed.image S n (layout t n) (PriceTable.ofGrid t n)
    (Sampler.ColumnMasses.canonicalGrid S n) (members S) (offset S n)

theorem config (hs : 2^t.sampleBits ≤ n) :
    Config (t.grid n hs) n (layout t n) :=
  config_grid t hs _ _ _ _ _ (Sampler.ColumnMasses.canonicalGrid_rep S (Nat.one_le_two_pow.trans hs))

theorem initial_valid (hs : 2^t.sampleBits ≤ n) :
    InitialData (t.grid n hs) n (layout t n) (initial t n) := by
  refine Seed.image_valid (a := layout t n) (cols := Sampler.ColumnMasses.canonicalGrid S n) hs (PriceTable.ofGrid_rep t n)
    (Sampler.ColumnMasses.canonicalGrid_rep S (Nat.one_le_two_pow.trans hs))
    rfl (fits _) (members S) (members_nodup S) (mem_members S) (offset S n) ?_
  intro c
  change value n (truncateReal n |S.F 0 c|) = |value n (truncateReal n (S.F 0 c))|
  rw [truncateReal_abs]
  simp [truncateReal,abs_nonneg,value,raw]

noncomputable def program (t : Trial S D K) (n : ℕ) (rows : PrimalTable)
    (block : BlockHandler) (f : FinalCheck.Provider) :=
  assemble S.p S.q n (layout t n) (initial t n) (Cap.limit K (2/t.k))
    (FinalCheck.threshold t n) (PriceTable.ofGrid t n) block
    (FinalCheck.fromF rows n (truncateReal n S.mu) f)

theorem installed (hn : 2^bits t ≤ n)
    {rows : PrimalTable} (hp : rows.Rep S n)
    {block : BlockHandler} (hb : BlockReady (t.grid n (sample_grid hn)) n (layout t n) block)
    {f : FinalCheck.Provider}
    (hf : FinalCheck.FAccurate (t.grid n (sample_grid hn)) n (layout t n) f) :
    Installed t (program t n rows block f) := by
  have hpow {b : ℕ} (h : b ≤ bits t) : 2^b ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0<2) h).trans hn
  have hs := sample_grid hn
  exact assemble_installed t hs (hpow ((le_max_right _ _).trans (le_max_left _ _)))
    (hpow ((le_max_left _ _).trans (le_max_right _ _))) (config hs) (initial_valid hs)
    (PriceTable.ofGrid_rep t n) hb (FinalCheck.fromF_accurate_grid t hs
      (hpow ((le_max_right _ _).trans (le_max_right _ _))) (config hs) hp rfl hf)

end Setup
end BlockFlow.Ipm.Nonlinear.Words.Runtime

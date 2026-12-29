import BlockFlow.Ipm.Nonlinear.Words.Runtime.Buffers
import BlockFlow.Ipm.Nonlinear.Words.Sampler.Selection
import BlockFlow.Ipm.Nonlinear.Cap.Stored.Grid
import BlockFlow.Ipm.Nonlinear.Cap.Stored.Retry

/-! # Dispatching a finite draw on the stored sampler -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} [NeZero D] {t : Trial S D K}

/-- Only integer data and the retained forest are read at runtime. -/
structure Layout where
  h : ℕ
  N : ℕ
  B : ℕ
  H : ℕ
  stop : ℕ
  tables : SamplerTables

def Layout.shape (a : Layout) (p q : ℕ) : Shape := (p,q,a.h,a.N)

def Layout.pick (a : Layout) (p q : ℕ) (z : Mutable) (x : Draw D) : Option (Fin (p+q)) :=
  let l := sample ((p,q),a.tables,tree (a.shape p q) z,(a.B,D,a.H),(x.1.val,x.2.val))
  if hl : l < p+q then some ⟨l,hl⟩ else none

structure Config (q : Precision t) (n : ℕ) (a : Layout) : Prop where
  positive : 0 < n
  stop : a.stop = ceilReal n (cutoff t.U)
  rate : (a.B : ℝ)/(n:ℝ)^2 = q.B
  tables : ∃ cols, Sampler.SamplerTablesRep q.mag.system n cols a.H a.tables

structure State (q : Precision t) (n : ℕ) (a : Layout) (z : Mutable) : Prop
    extends Buffers S z where
  top : ∃ w, Sampler.TopTreeRep q.mag.system ((n:ℝ)^2) w
    (observe S n z).1 (observe S n z).2 (tree (a.shape S.p S.q) z)

variable {q : Precision t} {a : Layout}

theorem Config.pick (ha : Config q n a) (hz : State q n a z) (x : Draw D) :
    a.pick S.p S.q z x = q.select (observe S n z).1 (observe S n z).2 x := by
  have hb : 0 < a.B := by
    have h := (rate_ge_one t.initial.one_le
      (mul_nonneg (zero_le_one.trans t.hs) (zero_le_one.trans t.hk))).trans q.cap_lower
    rw [← ha.rate] at h
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at h
    linarith
  obtain ⟨_,hf⟩ := ha.tables
  obtain ⟨_,ht⟩ := hz.top
  unfold Layout.pick
  rw [Sampler.sample_eq hf ht hb x,ha.rate]
  unfold Precision.select
  cases q.mag.system.sel2 q.B D (observe S n z).1 (observe S n z).2 x with
  | none => simp
  | some l => simp [l.isLt]

omit [NeZero D] in
theorem Config.stopped (ha : Config q n a) (hz : State q n a z) :
    a.stop ≤ z.1.2.2 ↔ cutoff t.U ≤
      (∑ c, |(observe S n z).1 c|) + ∑ j, |(observe S n z).2 j| := by
  rw [ha.stop]
  exact hz.toBuffers.stopped ha.positive _

noncomputable def layoutFor (t : Trial S D K) (n h N H : ℕ) (tab : SamplerTables) : Layout :=
  ⟨h,N,ceilReal (n*n) (rate t.U (t.s*t.k)),H,ceilReal n (cutoff t.U),tab⟩

omit [NeZero D] in
theorem config_grid (t : Trial S D K) (hn : 2^t.sampleBits ≤ n) (h N H : ℕ)
    (tab : SamplerTables) (cols : Sampler.ColumnMasses S.p S.q)
    (ht : Sampler.SamplerTablesRep (SamplingMagnitudes.ofGrid S n
      (Nat.one_le_two_pow.trans hn)).system n cols H tab) :
    Config (t.grid n hn) n (layoutFor t n h N H tab) :=
  ⟨Nat.one_le_two_pow.trans hn,rfl,samplerParameters_cap n t.U (t.s*t.k) D H,cols,ht⟩

end BlockFlow.Ipm.Nonlinear.Words.Runtime

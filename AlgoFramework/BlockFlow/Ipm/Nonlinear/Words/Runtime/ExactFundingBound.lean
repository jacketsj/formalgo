import BlockFlow.Ipm.Nonlinear.Words.Runtime.Exact

/-! # A mathematical finite magnitude allowance for the exact F oracle
At a fixed positive grid, a live primal vector has a bounded
normalized numerator at every coordinate. Its possible decoded
values therefore belong to a finite word box. The mathematical
supremum is funded here by a finite nonnegative sum. This bound is
used only in proofs and does not assert a polynomial bit width. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.Exact
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

variable {S : SaddleSystem} {D K : ℕ}

/-- Bound the numerator of each canonical primal word by the live
norm cutoff at the fixed grid. -/
noncomputable def liveNumerator (t : Trial S D K) (n : ℕ) : ℕ :=
  ⌈(n:ℝ)*cutoff t.U⌉₊

abbrev FiniteGrid (S : SaddleSystem) (B : ℕ) :=
  Fin S.N → Fin (B+1) × Fin (B+1)

noncomputable def decodeGrid (S : SaddleSystem) (n B : ℕ) (u : FiniteGrid S B) :
    Fin S.N → ℝ :=
  fun c=>value n ((u c).1.val,(u c).2.val)

/-- A proof-only finite bound for the magnitudes of F on this grid.
The sum over the finite box also bounds F at any interior member
of the box; no runtime enumeration is needed. -/
noncomputable def evaluationBound (t : Trial S D K) (n : ℕ) : ℝ :=
  ∑ u : FiniteGrid S (liveNumerator t n), ∑ c : Fin S.N,
    |S.F (decodeGrid S n (liveNumerator t n) u) c|

-- Sketch: normalize the retained primal words. Each part is at
-- most the absolute normalized numerator, which is at most the
-- common grid times the live norm. The canonical bounded parts
-- decode to the same real coordinate even for noncanonical inputs.
theorem observed_grid (t : Trial S D K) {n : ℕ} (hn : 0<n) (z : Mutable)
    (hl : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U) :
    ∃ u : FiniteGrid S (liveNumerator t n),
      decodeGrid S n (liveNumerator t n) u=(observe S n z).1 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let p := fun c : Fin S.N => (readState S z).1 c
  have hnorm (c : Fin S.N) : absNumerator (p c)≤liveNumerator t n := by
    have hr : ∑ c, |(observe S n z).1 c|≤cutoff t.U := by
      linarith [show 0≤∑ j, |(observe S n z).2 j| from sum_nonneg fun _ _=>abs_nonneg _]
    have hc : |value n (p c)|≤cutoff t.U :=
      (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ c)).trans hr
    have h := (div_le_iff₀ hnR).mp (show (absNumerator (p c):ℝ)/(n:ℝ)≤cutoff t.U by
      rw [absNumerator_value]; exact hc)
    have hceil : cutoff t.U*(n:ℝ)≤(liveNumerator t n:ℝ) := by
      simpa [liveNumerator,mul_comm] using Nat.le_ceil ((n:ℝ)*cutoff t.U)
    exact_mod_cast h.trans hceil
  let p' := fun c : Fin S.N => FixedGrid.normalize (p c)
  have h1 (c : Fin S.N) : (p' c).1<liveNumerator t n+1 := by
    have h := hnorm c
    change (p' c).1+(p' c).2≤_ at h
    omega
  have h2 (c : Fin S.N) : (p' c).2<liveNumerator t n+1 := by
    have h := hnorm c
    change (p' c).1+(p' c).2≤_ at h
    omega
  refine ⟨fun c=>(⟨(p' c).1,h1 c⟩,⟨(p' c).2,h2 c⟩),?_⟩
  funext c
  change value n (FixedGrid.normalize (p c))=value n (p c)
  unfold value
  rw [raw_normalize]

-- Sketch: evaluate F on the represented member of the finite box
-- and dominate the chosen absolute value by its nonnegative term
-- in evaluationBound. This does not require any global continuity
-- of F or a margin at the boundary of the domain.
theorem F_bound_live (t : Trial S D K) {n : ℕ} (hn : 0<n) (z : Mutable)
    (hl : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (c : Fin S.N) : |S.F (observe S n z).1 c|≤evaluationBound t n := by
  obtain ⟨u,hu⟩ := observed_grid t hn z hl
  rw [← hu]
  unfold evaluationBound
  exact (single_le_sum (f:=fun c : Fin S.N=>|S.F (decodeGrid S n (liveNumerator t n) u) c|)
    (fun c _=>abs_nonneg _) (mem_univ c)).trans
    (single_le_sum (f:=fun v : FiniteGrid S (liveNumerator t n)=>
       ∑ c : Fin S.N, |S.F (decodeGrid S n (liveNumerator t n) v) c|)
      (fun v _=>sum_nonneg fun c _=>abs_nonneg _) (mem_univ u))

-- Sketch: the actual final estimate is the selected exact F
-- coordinate truncated toward zero. Truncation cannot increase
-- its magnitude, so the same finite bound suffices for funding.
theorem evaluate_bound_live (t : Trial S D K) {n : ℕ} (hn : 0<n) (z : Mutable)
    (hl : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (c : Fin S.N) : |value n (Storage.read (evaluate S n z) c.val)|≤evaluationBound t n := by
  have he : Storage.read (evaluate S n z) c.val=truncateReal n (S.F (observe S n z).1 c) := by
    simp [evaluate,Storage.read,Coordinates.read,c.isLt]
  rw [he]
  exact (truncateReal_bound hn _).1.trans (F_bound_live t hn z hl c)

end BlockFlow.Ipm.Nonlinear.Words.Runtime.Exact

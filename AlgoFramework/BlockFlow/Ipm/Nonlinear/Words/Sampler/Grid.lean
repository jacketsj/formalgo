import BlockFlow.Ipm.Nonlinear.Words.Sampler.Build
import BlockFlow.Rbcd.Scalar.GridSampler.Encoding
import BlockFlow.Ipm.Nonlinear.Cap.Stored.Data

/-! # Integer block-column masses from the signed static grid
The compact support can retain original incidences even if their
rounded masses become zero. The integer mass of an incidence is the
sum of the signed-truncated coefficient magnitudes across its block. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Sampler
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Gen.NaturalSampler Finset

/-- The integer block-column aggregate on the original grid. -/
noncomputable def blockGridMass (S : SaddleSystem) (n : ℕ)
    (i : Fin S.q) (j : Fin S.p) : ℕ :=
  ∑ c with S.blk c=i, magnitude (truncateReal n (S.M c j))

-- Sketch: the signed truncation magnitude decodes to the absolute
-- rounded coefficient, and finite addition commutes with scaling.
theorem blockGridMass_scaled (S : SaddleSystem) {n : ℕ} (hn : 0<n)
    (i : Fin S.q) (j : Fin S.p) :
    (blockGridMass S n i j:ℝ)/(n:ℝ) =
      (SamplingMagnitudes.ofGrid S n hn).system.mBlock i j := by
  unfold blockGridMass mBlock
  change ((∑ c with S.blk c=i, magnitude (truncateReal n (S.M c j)):ℕ):ℝ)/(n:ℝ) =
    ∑ c with S.blk c=i, |(|value n (truncateReal n (S.M c j))|)|
  simp only [abs_abs,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro c _
  rw [truncateReal_abs,truncateReal_magnitude]

/-- Ordered compact original support, with integer masses supplied by
the static grid aggregate. No singleton-block restriction. -/
noncomputable def ColumnMasses.ofGrid (S : SaddleSystem) (n : ℕ)
    (len : Fin S.p → ℕ) (key : ∀ j, Fin (len j) → Fin S.q) :
    ColumnMasses S.p S.q :=
  ⟨len,key,fun j l => blockGridMass S n (key j l) j⟩

-- Sketch: the rounded magnitude system cannot create an incidence.
-- Original support coverage therefore certifies the rounded support,
-- and blockGridMass_scaled supplies the exact tree leaf masses.
theorem ColumnMasses.ofGrid_rep (S : SaddleSystem) {n : ℕ} (hn : 0<n)
    (len : Fin S.p → ℕ) (key : ∀ j, Fin (len j) → Fin S.q)
    (ho : ∀ j, StrictMono (key j))
    (hs : ∀ j i, (∀ l,key j l≠i) → S.mBlock i j=0) :
    let c := ColumnMasses.ofGrid S n len key
    SamplerTablesRep (SamplingMagnitudes.ofGrid S n hn).system n c (height S.q) c.tables := by
  intro c
  apply c.tables_rep (S:=(SamplingMagnitudes.ofGrid S n hn).system) (by exact_mod_cast hn) ho
  · intro j i hi
    apply le_antisymm
    · exact ((SamplingMagnitudes.ofGrid S n hn).mBlock_le i j).trans_eq (hs j i hi)
    · exact mBlock_nonneg_gen _ i j
  · intro j l
    exact blockGridMass_scaled S hn (key j l) j

/-- Mathematical compact support, in strictly increasing block order.
A sparse implementation may supply its own represented enumeration. -/
noncomputable def originalColumnSupport (S : SaddleSystem) (j : Fin S.p) : Finset (Fin S.q) :=
  univ.filter fun i => S.mBlock i j≠0

noncomputable def originalColumnKey (S : SaddleSystem) (j : Fin S.p)
    (l : Fin (originalColumnSupport S j).card) : Fin S.q :=
  (originalColumnSupport S j).orderIsoOfFin rfl l

theorem originalColumnKey_ordered (S : SaddleSystem) (j : Fin S.p) :
    StrictMono (originalColumnKey S j) := by
  intro l k h
  exact ((originalColumnSupport S j).orderIsoOfFin rfl).strictMono h

theorem originalColumnKey_cover (S : SaddleSystem) (j : Fin S.p) (i : Fin S.q)
    (hi : S.mBlock i j≠0) : ∃ l, originalColumnKey S j l=i := by
  let f := originalColumnSupport S j
  have hf : i∈f := by simp [f,originalColumnSupport,hi]
  let e := f.orderIsoOfFin (rfl : f.card=f.card)
  exact ⟨e.symm ⟨i,hf⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hf⟩)⟩

/-- Reference compact support and masses. The table loader uses the
primitive word arrays defined by these fields. -/
noncomputable def ColumnMasses.canonicalGrid (S : SaddleSystem) (n : ℕ) :
    ColumnMasses S.p S.q :=
  ColumnMasses.ofGrid S n (fun j => (originalColumnSupport S j).card) (originalColumnKey S)

theorem ColumnMasses.canonicalGrid_rep (S : SaddleSystem) {n : ℕ} (hn : 0<n) :
    let c := ColumnMasses.canonicalGrid S n
    SamplerTablesRep (SamplingMagnitudes.ofGrid S n hn).system n c (height S.q) c.tables := by
  apply ColumnMasses.ofGrid_rep S hn _ _ (originalColumnKey_ordered S)
  intro j i h
  by_contra hi
  obtain ⟨l,he⟩ := originalColumnKey_cover S j i hi
  exact h l he

-- Sketch: count the same original block-column incidence pairs first
-- by columns, then by blocks. The trial's row-support cap pays every
-- compact entry, independent of any zero masses after rounding.
theorem originalColumnSupport_sum (S : SaddleSystem) :
    (∑ j, (originalColumnSupport S j).card) =
      ∑ i, (univ.filter fun j => S.mBlock i j≠0).card := by
  classical
  unfold originalColumnSupport
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]

theorem ColumnMasses.canonicalGrid_length {S : SaddleSystem} {D K : ℕ}
    (t : Trial S D K) (n : ℕ) :
    (∑ j, (ColumnMasses.canonicalGrid S n).len j) ≤ S.q*t.Lc := by
  change (∑ j, (originalColumnSupport S j).card)≤_
  rw [originalColumnSupport_sum]
  calc
    _ ≤ ∑ _i : Fin S.q, t.Lc := sum_le_sum fun i _ => t.support i
    _ = _ := by simp

end BlockFlow.Ipm.Nonlinear.Words.Sampler

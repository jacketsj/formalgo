import Engine.FixedGridSampler
import BlockFlow.Gen.SparseNaturalSampler
import BlockFlow.Rbcd.TwoLevel

/-!
# Integer representation of an arbitrary saddle-system sampler

The existing word-RAM selector operates on a mutable top heap and
a packed forest of compact static column trees. Their integer
masses use two positive scales. The mathematics sees the scaled
leaf weights of the represented system, without requiring any
block to consist of a single coordinate. In particular a sampling
system with rounded static magnitudes may be represented directly.
-/
namespace BlockFlow.Ipm.Nonlinear.Words.Sampler

open BlockFlow.Rbcd SaddleSystem
open Engine.FixedGrid.Storage Engine.NaturalMassTree
open BlockFlow.Gen.NaturalSampler

/-- Logical compact column entries. These describe the actual key
intervals and tree leaves in the immutable sampler tables. Keys
may be retained when their integer mass has become zero. -/
structure ColumnMasses (p q : Nat) where
  len : Fin p → Nat
  key : (j : Fin p) → Fin (len j) → Fin q
  mass : (j : Fin p) → Fin (len j) → Nat

/-- The existing column descriptor locates a local tree in the
shared immutable heap forest. The logical slice is used only in
the representation invariant. -/
def columnHeap (t : SamplerTables) (j : Nat) : Forest.Segment :=
  let sp := columnSpan t j
  (t.2.2, sp.2.2.1, 2 * sp.2.2.2.2)

/-- Exact representation of the static column tables at positive
mass scale σ, including all descriptor bounds, actual key cells,
ordered support, and actual integer tree validity. The root total
is determined by validity of the padded leaf masses. -/
structure SamplerTablesRep (S : SaddleSystem) (σ : ℝ)
    (cols : ColumnMasses S.p S.q) (H : Nat) (t : SamplerTables) : Prop where
  scale_pos : 0 < σ
  length : t.1.length = S.p
  count : ∀ j : Fin S.p, (columnSpan t j.val).2.1 = cols.len j
  power : ∀ j : Fin S.p, (columnSpan t j.val).2.2.2.2 = 2 ^ (columnSpan t j.val).2.2.2.1
  height : ∀ j : Fin S.p, (columnSpan t j.val).2.2.2.1 ≤ H
  supportFit : ∀ j : Fin S.p, cols.len j ≤ (columnSpan t j.val).2.2.2.2
  keysFit : ∀ j : Fin S.p, (columnSpan t j.val).1 + cols.len j ≤ t.2.1.length
  heapFit : ∀ j : Fin S.p,
    (columnSpan t j.val).2.2.1 + 2 * (columnSpan t j.val).2.2.2.2 ≤ t.2.2.length
  key : ∀ (j : Fin S.p) (l : Fin (cols.len j)),
    Engine.FixedGrid.Storage.read t.2.1 ((columnSpan t j.val).1 + l.val) = (cols.key j l).val
  ordered : ∀ j, StrictMono (cols.key j)
  support : ∀ j i, (∀ l, cols.key j l ≠ i) → S.mBlock i j = 0
  scaled : ∀ j l, (cols.mass j l : ℝ) / σ = S.mBlock (cols.key j l) j
  valid : ∀ j : Fin S.p,
    Valid (Forest.slice (columnHeap t j.val)) (padded (cols.mass j))
      (columnSpan t j.val).2.2.2.1 1 0

/-- Exact representation of the mutable top tree at positive mass
scale σ. Its three leaf families are the system's actual price,
block and column weights at the decoded current state. -/
structure TopTreeRep (S : SaddleSystem) (σ : ℝ)
    (w : Fin (S.p+S.q+S.p) → Nat) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (t : TopTree) : Prop where
  scale_pos : 0 < σ
  power : t.2.1 = 2 ^ t.1
  fit : S.p+S.q+S.p ≤ t.2.1
  size : 2 * t.2.1 ≤ t.2.2.length
  scaled : ∀ l, (w l : ℝ) / σ = S.leafWeight r v l
  valid : Valid t.2.2 (padded w) t.1 1 0

end BlockFlow.Ipm.Nonlinear.Words.Sampler

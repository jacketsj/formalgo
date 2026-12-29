import BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBuild

/-!
# Sparse compact-column array allocation

A cumulative end table locates each column's contiguous key
and weight slices. The output consists of six descriptor words
per column and a concatenation of compact heap reservations.
The following prefix functions describe the actual allocation
cursor and bound its total volume.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch
open Formalgo Engine Engine.NativeReal BlockFlow.Impl
open BlockFlow.Ipm.Nonlinear.Cache Finset

/-- Prefix sum of the first j entries of a finite size vector. -/
def prefixSize {p : Nat} (size : Fin p → Nat) (j : Nat) : Nat := ∑ i with i.val<j, size i

-- Sketch: At each valid index the prefix advances by that
-- single size; all preceding terms coincide.
theorem prefix_succ {p : Nat} (size : Fin p → Nat) (j : Fin p) :
    prefixSize size (j.val+1)=prefixSize size j.val+size j := by
  classical
  have he : (univ.filter fun i : Fin p => i.val<j.val+1)=
      insert j (univ.filter fun i : Fin p => i.val<j.val) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,Nat.lt_succ_iff]
    constructor
    · intro h
      by_cases eq : i.val=j.val
      · exact Or.inl (Fin.ext eq)
      · exact Or.inr (by omega)
    · rintro (rfl | h) <;> omega
  rw [prefixSize,prefixSize,he,sum_insert (by simp),Nat.add_comm]

-- Sketch: Each prefix adds only nonnegative sizes.
theorem prefix_mono {p : Nat} (size : Fin p → Nat) : Monotone (prefixSize size) := by
  intro i j hij
  unfold prefixSize
  exact sum_le_sum_of_subset (by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans_le hij⟩)

@[simp] theorem prefix_zero {p : Nat} (size : Fin p → Nat) : prefixSize size 0=0 := by simp [prefixSize]
@[simp] theorem prefix_full {p : Nat} (size : Fin p → Nat) : prefixSize size p=∑ j, size j := by
  simp [prefixSize,Fin.isLt]

def volume {p q : Nat} (cols : Fin p → ColumnTree ℝ q) := prefixSize (fun j => (cols j).len)
def span {p q : Nat} (cols : Fin p → ColumnTree ℝ q) := prefixSize (fun j => treeSpan (cols j).len)

/-- Source arrays are read-only, with the descriptor table and
heap arena allocated consecutively after them. -/
structure Layout where
  ends : Nat
  keys : Nat
  weights : Nat
  table : Nat
  heaps : Nat

def colLayout {p q : Nat} (a : Layout) (cols : Fin p → ColumnTree ℝ q) : Selection.Columns p :=
  ⟨a.table,fun j => a.heaps+span cols j.val,fun j => a.keys+volume cols j.val⟩

/-- Explicit ordered nonoverlap of the physical regions. -/
structure Fits {p q : Nat} (r : Nat) (a : Layout) (cols : Fin p → ColumnTree ℝ q) : Prop where
  workspace : r+48 ≤ a.ends
  ends : a.ends+p ≤ a.keys
  keys : a.keys+volume cols p ≤ a.weights
  weights : a.weights+volume cols p ≤ a.table
  table : a.table+6*p ≤ a.heaps

/-- The original materialized compact column arrays. End offsets
and key addresses are natural casts; the weights are arbitrary
real scalars. -/
structure SourceRep {p q : Nat} (a : Layout) (cols : Fin p → ColumnTree ℝ q) (t : Memory) : Prop where
  ends : ∀ j : Fin p, t.read (a.ends+j.val)=(volume cols (j.val+1):ℝ)
  keys : ∀ j (k : Fin (cols j).len), t.read (a.keys+volume cols j.val+k.val)=((cols j).keys.get k).val
  weights : ∀ j (k : Fin (cols j).len), t.read (a.weights+volume cols j.val+k.val)=(cols j).tree.weights k

def writes {p q : Nat} (r : Nat) (a : Layout) (cols : Fin p → ColumnTree ℝ q) (i : Nat) : Prop :=
  (r ≤ i ∧ i<r+48) ∨ (a.table ≤ i ∧ i<a.table+6*p) ∨
    (a.heaps ≤ i ∧ i<a.heaps+span cols p)

/-- Both the real source arrays and the output heap area have
total volume bounded by a linear function of the sparse column
entry count plus the number of columns. -/
-- Sketch: Sum the per-column four-per-leaf padded heap bound.
theorem span_le {p q : Nat} (cols : Fin p → ColumnTree ℝ q) :
    span cols p ≤ 4*volume cols p+4*p := by
  unfold span volume
  rw [prefix_full,prefix_full]
  calc
    _ ≤ ∑ j : Fin p, (4*(cols j).len+4) := sum_le_sum fun j _ => treeSpan_le _
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp [Nat.mul_comm]

-- Sketch: Each represented source cell precedes both output
-- ranges and follows the workspace, so all source values are
-- retained by the complete column initialization.
theorem SourceRep.frame {p q r : Nat} {a : Layout} {cols : Fin p → ColumnTree ℝ q}
    {t u : Memory} (hs : SourceRep a cols t) (hf : Fits r a cols)
    (hkeep : PreservesOutside t u (writes r a cols)) : SourceRep a cols u := by
  have hbefore (i : Nat) (hlo : a.ends ≤ i) (hhi : i<a.table) : ¬writes r a cols i := by
    unfold writes
    have := hf.workspace
    have := hf.table
    omega
  have hk (j : Fin p) (k : Fin (cols j).len) :
      volume cols j.val+k.val<volume cols p := by
    have hmono := prefix_mono (fun j => (cols j).len) (show j.val+1 ≤ p from j.isLt)
    have hstep := prefix_succ (fun j => (cols j).len) j
    have := k.isLt
    unfold volume
    omega
  constructor
  · intro j
    have := j.isLt
    exact (hkeep _ (hbefore _ (by omega) (by have := hf.ends; have := hf.keys; have := hf.weights; omega))).trans (hs.ends j)
  · intro j k
    have hlt := hk j k
    exact (hkeep _ (hbefore _ (by have := hf.ends; omega) (by
      have := hf.keys; have := hf.weights; omega))).trans (hs.keys j k)
  · intro j k
    have hlt := hk j k
    exact (hkeep _ (hbefore _ (by have := hf.ends; have := hf.keys; omega) (by
      have := hf.weights; omega))).trans (hs.weights j k)

end BlockFlow.Ipm.Nonlinear.Native.Sampler.ColumnBatch

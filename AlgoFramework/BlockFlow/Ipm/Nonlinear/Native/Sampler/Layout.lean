import BlockFlow.Ipm.Nonlinear.Native.Sampler.Bank
import BlockFlow.Ipm.Nonlinear.Cache.Sampler

/-!
# Heap layout of the maintained sampler tree

Store the original level-position tree at heap indices 2^d+j.
Index zero is unused. The full contiguous reservation is linear
in the number of leaves, and a static column tree uses its own
compact length. The representation observes actual RAM cells.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler
open Formalgo Engine Engine.NativeReal BlockFlow.Impl

/-- Physical address of a valid tree node. -/
def nodeAddr (B d j : Nat) : Nat := B+2^d+j

/-- Number of reserved words including unused index zero. -/
def treeSpan (n : Nat) : Nat := 2*STLeafStart n

/-- Contiguous representation of the original sum-tree cells. -/
def HeapRep (B n : Nat) (tree : Nat → Nat → ℝ) (t : Memory) : Prop :=
  ∀ d≤STLevels n, ∀ j<2^d, t.read (nodeAddr B d j)=tree d j

-- Sketch: The complete heap has fewer than four words per original
-- leaf, up to the constant needed for an empty or padded tree.
theorem treeSpan_le (n : Nat) : treeSpan n≤4*n+4 := by
  unfold treeSpan
  have := STLeafStart_le n
  omega

-- Sketch: Every valid heap node lies in the allocated span.
theorem node_bound (B n d j : Nat) (hd : d≤STLevels n) (hj : j<2^d) :
    B≤nodeAddr B d j ∧ nodeAddr B d j<B+treeSpan n := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  unfold nodeAddr treeSpan STLeafStart
  omega

-- Sketch: Distinct levels occupy disjoint dyadic intervals.
-- Within one level the heap index is an injective translation.
theorem node_inj {B d e j k : Nat} (hj : j<2^d) (hk : k<2^e)
    (h : nodeAddr B d j=nodeAddr B e k) : d=e ∧ j=k := by
  have he : d=e := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1≤e by omega)
      rw [pow_succ] at hp
      unfold nodeAddr at h
      omega
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1≤d by omega)
      rw [pow_succ] at hp
      unfold nodeAddr at h
      omega
  subst e
  unfold nodeAddr at h
  exact ⟨rfl,by omega⟩

-- Sketch: A scratch-only fragment retains every actual heap cell
-- when the allocated bank precedes the tree base.
theorem HeapRep.frame {r B n : Nat} {tree : Nat → Nat → ℝ} {t u : Memory}
    (h : HeapRep B n tree t) (hf : PreservesOutside t u (registers r).contains)
    (hB : r+16≤B) : HeapRep B n tree u := by
  intro d hd j hj
  exact (hf _ (bank_outside r _ (by unfold nodeAddr; omega))).trans (h d hd j hj)

-- Sketch: The mathematical sampler invariant identifies the stored
-- root as the sum of all original leaf weights.
theorem HeapRep.total {B n : Nat} {st : SumTreeState ℝ n} {t : Memory}
    (h : HeapRep B n st.tree t) (hi : STTreeInv n st.weights st.tree) :
    t.read (B+1)=∑ i, st.weights i := by
  have hh := h 0 (Nat.zero_le _) 0 (by decide)
  rw [hi 0 (Nat.zero_le _) 0 (by decide),STNodeSum_root] at hh
  simpa [nodeAddr] using hh

end BlockFlow.Ipm.Nonlinear.Native.Sampler

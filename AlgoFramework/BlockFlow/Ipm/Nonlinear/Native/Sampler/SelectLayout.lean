import BlockFlow.Ipm.Nonlinear.Native.Sampler.Draw
import BlockFlow.Ipm.Nonlinear.Native.Sampler.BitRead

/-!
# Physical compact-column table and two-level sampler workspace

A selection uses a 32-cell register segment. The first sixteen
cells retain the two random words and column table base, while
the next sixteen run the original heap draw. Each column has
one six-word physical descriptor and its own compact heap and
key array; no full-width column is materialized.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl BlockFlow.Ipm.Nonlinear.Cache

abbrev Control := Bank 32
abbrev Lines := Program 32

def workspace (r : Nat) : Segment := LocalCode.segment r 32

def inner (s : Control) : Sampler.State :=
  fun j => s ⟨16+j.val,by omega⟩

-- Sketch: The second half of the physical workspace is precisely
-- the draw routine's sixteen-cell register representation.
theorem inner_rep {r : Nat} {s : Control} {t : Memory}
    (h : (workspace r).Rep s t) : (registers (r+16)).Rep (inner s) t := by
  intro j
  have hj : j.val<16 := j.isLt
  simpa only [workspace,registers,LocalCode.segment,Segment.addr,inner,Nat.add_assoc] using
    h (⟨16+j.val,by omega⟩ : Fin 32)

-- Sketch: Every address beyond the workspace remains outside its
-- write set. The inner bank is contained in the whole workspace.
theorem outside (r a : Nat) (h : r+32≤a) : ¬(workspace r).contains a := by
  change ¬(r≤a ∧ a<r+32)
  omega

theorem inner_subset (r a : Nat) (h : (registers (r+16)).contains a) :
    (workspace r).contains a := by
  change r+16≤a ∧ a<r+16+16 at h
  change r≤a ∧ a<r+32
  omega

/-- Static column array bases are mathematical names for the
values actually read from a physical descriptor. -/
structure Columns (p : Nat) where
  table : Nat
  tree : Fin p → Nat
  keys : Fin p → Nat

def rowAddr {p : Nat} (a : Columns p) (j : Fin p) : Nat := a.table+6*j.val

/-- Each descriptor records the compact tree base, padded width,
level count, actual length, total weight and key-array base. -/
def RowRep {p q : Nat} (a : Columns p) (cols : Fin p → ColumnTree ℝ q)
    (totals : Fin p → ℝ) (j : Fin p) (t : Memory) : Prop :=
  t.read (rowAddr a j)=(a.tree j:ℝ) ∧
  t.read (rowAddr a j+1)=(STLeafStart (cols j).len:ℝ) ∧
  t.read (rowAddr a j+2)=(STLevels (cols j).len:ℝ) ∧
  t.read (rowAddr a j+3)=((cols j).len:ℝ) ∧
  t.read (rowAddr a j+4)=totals j ∧
  t.read (rowAddr a j+5)=(a.keys j:ℝ)

/-- The entire physical sparse column storage. The original keys
and compact leaf weights are immutable under a draw. -/
structure ColumnsRep {p q : Nat} (a : Columns p) (cols : Fin p → ColumnTree ℝ q)
    (totals : Fin p → ℝ) (t : Memory) : Prop where
  row : ∀ j, RowRep a cols totals j t
  heap : ∀ j, HeapRep (a.tree j) (cols j).len (cols j).tree.tree t
  key : ∀ j (k : Fin (cols j).len), t.read (a.keys j+k.val)=((cols j).keys.get k).val

/-- All read-only column arrays lie outside the sampler workspace. -/
structure ColumnsOutside {p : Nat} (r : Nat) (a : Columns p) : Prop where
  table : r+32≤a.table
  tree : ∀ j, r+32≤a.tree j
  keys : ∀ j, r+32≤a.keys j

-- Sketch: A workspace-only fragment preserves every actual
-- descriptor cell, compact tree node and stored key.
theorem ColumnsRep.frame {p q r : Nat} {a : Columns p} {cols : Fin p → ColumnTree ℝ q}
    {totals : Fin p → ℝ} {t u : Memory} (h : ColumnsRep a cols totals t)
    (ho : ColumnsOutside r a) (hf : PreservesOutside t u (workspace r).contains) :
    ColumnsRep a cols totals u := by
  constructor
  · intro j
    have hk (i : Nat) : u.read (rowAddr a j+i)=t.read (rowAddr a j+i) :=
      hf _ (outside r _ (by have := ho.table; unfold rowAddr; omega))
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.row j
    exact ⟨(by simpa using (hk 0).trans h₀),(hk 1).trans h₁,(hk 2).trans h₂,
      (hk 3).trans h₃,(hk 4).trans h₄,(hk 5).trans h₅⟩
  · intro j d hd k hk
    exact (hf _ (outside r _ ((ho.tree j).trans (node_bound _ _ _ _ hd hk).1))).trans
      (h.heap j d hd k hk)
  · intro j k
    exact (hf _ (outside r _ (by have := ho.keys j; omega))).trans (h.key j k)

-- Sketch: The top heap also lies beyond the workspace and thus
-- retains all nodes under a selector's scratch-only computation.
theorem heap_frame {r B n : Nat} {tree : Nat → Nat → ℝ} {t u : Memory}
    (h : HeapRep B n tree t) (hB : r+32≤B)
    (hf : PreservesOutside t u (workspace r).contains) : HeapRep B n tree u := by
  intro d hd j hj
  exact (hf _ (outside r _ (hB.trans (node_bound B n d j hd hj).1))).trans (h d hd j hj)

-- Sketch: As for a sixteen-cell bank, the semantic effect of a
-- local straight-line instruction is a single indexed update.
theorem read_step (i : Step 32) (s : Control) (j : Fin 32) :
    i.run s j=if j=i.target then i.value s else s j := by simp [Step.run,Function.update_apply]

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection

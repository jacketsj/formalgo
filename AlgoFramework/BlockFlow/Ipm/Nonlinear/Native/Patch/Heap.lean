import BlockFlow.Ipm.Nonlinear.Native.Patch.Rates
import BlockFlow.Ipm.Nonlinear.Native.Sampler.Update

/-! # Store sampler controls outside the reusable update window -/

namespace BlockFlow.Ipm.Nonlinear.Native.Patch

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer Cache

open Impl Sampler

variable {r B n : ℕ} {t : Memory} {st : SumTreeState ℝ n} {s : Regs}

def writes (r B n i : ℕ) :=
  (LocalCode.segment r 16).contains i ∨ (B ≤ i ∧ i < B + treeSpan n)

def readBank (r : ℕ) (t : Memory) : Regs := fun i => t.read (r+i.val)

structure Live (r B : ℕ) (st : SumTreeState ℝ n) (t : Memory) : Prop where
  after : r+32 ≤ B
  heap : HeapRep B n st.tree t
  valid : STTreeInv n st.weights st.tree
  base : t.read (r+26) = B
  start : t.read (r+27) = STLeafStart n
  depth : t.read (r+28) = STLevels n

theorem path_in_span (i : Fin n) {a : ℕ} (h : Sampler.Set.pathCell B n i a) :
    B ≤ a ∧ a < B + treeSpan n := by
  obtain ⟨d,hd,rfl⟩ := h
  refine node_bound _ _ _ _ hd ?_
  rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.add_sub_of_le hd]
  exact i.isLt.trans (n_lt_STLeafStart n)

theorem above {u : Memory} (hh : r+32 ≤ B) (hf : PreservesOutside t u (writes r B n)) :
    Keeps (readBank r t) (readBank r u) := by
  intro i hi
  apply hf
  simp only [writes,LocalCode.segment,Segment.contains]
  omega

inductive Slot
  | price
  | col

def setup (slot : Slot) : Lines :=
  [.move 0 26, .move 1 27,
   match slot with | .price => .move 3 24 | .col => .binary 3 .add 25 24,
   .move 4 28, .move 15 (match slot with | .price => 18 | .col => 19)]

def put (slot : Slot) : LocalCode.Block :=
  seq (emit (setup slot)) Sampler.Set.set

def key (slot : Slot) (s : Regs) : ℝ :=
  match slot with | .price => s 24 | .col => s 25 + s 24

def weight (slot : Slot) (s : Regs) : ℝ :=
  match slot with | .price => s 18 | .col => s 19

theorem prepared (slot : Slot) (s : Regs) :
    let w := run (setup slot) s
    w 0 = s 26 ∧ w 1 = s 27 ∧ w 3 = key slot s ∧ w 4 = s 28 ∧
    w 15 = weight slot s ∧ Keeps s w := by
  refine ⟨?_,?_,?_,?_,?_,keeps _ ?_ _⟩ <;>
    cases slot <;> simp +decide [setup,read_step,Step.value,Step.target,NativeReal.evalOp,key,weight]

end BlockFlow.Ipm.Nonlinear.Native.Patch

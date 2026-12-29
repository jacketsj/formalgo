import BlockFlow.Ipm.Nonlinear.Native.Patch.Pair

/-! # Keep the sampler valid across an arithmetic call -/

namespace BlockFlow.Ipm.Nonlinear.Native.Patch

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer Cache

open Impl Sampler

variable {r B n k : ℕ} {t : Memory} {st : SumTreeState ℝ n} {w : Regs}
    {p : LocalCode.Block}

def Header (s u : Regs) : Prop := ∀ i : Fin 32, 21 ≤ i.val → u i = s i

def patchWrites (r B n i : ℕ) :=
  (LocalCode.segment r 32).contains i ∨ (B ≤ i ∧ i < B + treeSpan n)

theorem Live.arithmetic (h : Live r B st t)
    (hr : Runs p (readBank r t) w k) (hk : Header (readBank r t) w) :
    ∃ u, (p r).Runs sem t u k ∧ Live r B st u ∧ readBank r u = w ∧
      PreservesOutside t u (LocalCode.segment r 32).contains := by
  obtain ⟨u,hu,hw,hf⟩ := hr r t (fun _ => rfl)
  have hh := h.after
  have he : readBank r u = w := funext (fun i => hw i)
  have heap : HeapRep B n st.tree u := by
    intro d hd j hj
    refine (hf _ ?_).trans (h.heap d hd j hj)
    change ¬(r ≤ nodeAddr B d j ∧ nodeAddr B d j < r+32)
    unfold nodeAddr
    omega
  have hv : Header (readBank r t) (readBank r u) := by rw [he]; exact hk
  exact ⟨u,hu,⟨hh,heap,h.valid,(hv 26 (by decide)).trans h.base,
    (hv 27 (by decide)).trans h.start,(hv 28 (by decide)).trans h.depth⟩,he,hf⟩

theorem frame_pair {u v : Memory} (h : PreservesOutside t u (LocalCode.segment r 32).contains)
    (k : PreservesOutside u v (writes r B n)) :
    PreservesOutside t v (patchWrites r B n) := by
  apply (h.trans k).mono
  intro i hi
  simp only [writes,patchWrites,LocalCode.segment,Segment.contains] at *
  omega

end BlockFlow.Ipm.Nonlinear.Native.Patch

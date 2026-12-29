import Engine.NativeRealWindow
import BlockFlow.Ipm.Nonlinear.Native.Kernel.Evaluate
import BlockFlow.Ipm.Nonlinear.Cache.PricePatch

/-! # Scratch window for a cached price computation -/

namespace BlockFlow.Ipm.Nonlinear.Native.Patch

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer Cache

abbrev Regs := Bank 32
abbrev Lines := Program 32

/-- Inputs kept outside the regularizer window. -/
def Keeps (s t : Regs) := ∀ i : Fin 32, 16 ≤ i.val → t i = s i

theorem Keeps.trans {s t u : Regs} (h : Keeps s t) (g : Keeps t u) :
    Keeps s u := fun i hi => (g i hi).trans (h i hi)

theorem invoke (m : Kernel.Mode) (s : Regs) (f : ℕ) (hf : s 1 = f)
    (hc : Kernel.Supported m (s 0) f) :
    ∃ t, Runs (Kernel.code m) s t (Kernel.steps f) ∧
      t 1 = f ∧ t 14 = Kernel.answer m (s 0) ∧ Keeps s t := by
  let h : 16 ≤ 32 := by decide
  obtain ⟨t,ht,_,ht1,ht14⟩ := Kernel.code_runs (s := prefixBank h s) m rfl hf hc
  refine ⟨_,ht.widen h,ht1,ht14,?_⟩
  intro i hi
  simp [replacePrefix,not_lt.mpr hi]

theorem read_step (i : Step 32) (s : Regs) (j : Fin 32) :
    i.run s j = if j = i.target then i.value s else s j := by
  simp [Step.run,Function.update_apply]

theorem keeps (is : Lines) (h : ∀ i ∈ is, i.target.val < 16) (s : Regs) :
    Keeps s (run is s) := by
  induction is generalizing s with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    have he : Keeps s (i.run s) := by
      intro j hj
      have hi := h i (by simp)
      have hn : j ≠ i.target := fun e => by rw [e] at hj; omega
      rw [read_step,if_neg hn]
    exact he.trans (ih (fun a ha => h a (by simp [ha])) _)

end BlockFlow.Ipm.Nonlinear.Native.Patch

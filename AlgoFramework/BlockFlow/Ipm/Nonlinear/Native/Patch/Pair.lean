import BlockFlow.Ipm.Nonlinear.Native.Patch.Put

/-! # Write both weights without reloading the cached row -/

namespace BlockFlow.Ipm.Nonlinear.Native.Patch

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer Cache

open Impl Sampler

variable {r B N p q : ℕ} {t : Memory} {d : Data ℝ N p q}
    {st : Cache.State ℝ N p q} {j : Fin p} {v b : ℝ} {s u : Regs}

structure Index (s : Regs) (j : Fin p) (q : ℕ) : Prop where
  index : s 24 = j.val
  offset : s 25 = ↑(p+q : ℕ)

theorem Index.frame (h : Index s j q) (hk : Keeps s u) : Index u j q :=
  ⟨(hk 24 (by decide)).trans h.index,(hk 25 (by decide)).trans h.offset⟩

theorem Rates.frame (h : Rates s d st j v b) (hk : Keeps s u) : Rates u d st j v b :=
  ⟨(hk 16 (by decide)).trans h.price,(hk 17 (by decide)).trans h.a,
   (hk 18 (by decide)).trans h.weight,(hk 19 (by decide)).trans h.column,
   (hk 20 (by decide)).trans h.norm⟩

def pair : LocalCode.Block := seq (put .price) (put .col)

-- Sketch: the column leaf is offset by the number of prices plus
-- the number of blocks. Use the updated tree for the second write.
theorem pair_runs (h : Live r B st.tree t) (hi : Index (readBank r t) j q)
    (hr : Rates (readBank r t) d st j v b) (m : ℝ) :
    ∃ u, (pair r).Runs sem t u (putCost (p+q+p) + putCost (p+q+p)) ∧
      Live r B (writePriceModel d st j v m b).tree u ∧
      PreservesOutside t u (writes r B (p+q+p)) := by
  obtain ⟨w,hw,hw',hf⟩ := h.put_runs .price (priceLeaf j) _ hi.index hr.weight
  have hk := above h.after hf
  have hj := hi.frame hk
  have he : key .col (readBank r w) = ((colLeaf (q := q) j).val : ℝ) := by
    simp [key,hj.offset,hj.index,colLeaf]
  obtain ⟨u,hu,hu',hf'⟩ := hw'.put_runs .col (colLeaf j) _ he (hr.frame hk).column
  exact ⟨u,hw.thenDo hu,hu',fun i hn => (hf' i hn).trans (hf i hn)⟩

end BlockFlow.Ipm.Nonlinear.Native.Patch

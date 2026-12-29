import BlockFlow.Ipm.Nonlinear.Native.Patch.Live

/-! # Refresh the rates, norm and both sampler weights -/

namespace BlockFlow.Ipm.Nonlinear.Native.Patch

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer Cache

open Impl Sampler

variable {r B N p q : ℕ} {t : Memory} {d : Data ℝ N p q}
    {st : Cache.State ℝ N p q} {j : Fin p} {v b : ℝ}

/-- Updated cached entries held in registers while the two tree
weights have already been committed to the sampler array. -/
structure Result (r B : ℕ) (j : Fin p) (st : Cache.State ℝ N p q) (t : Memory) : Prop where
  live : Live r B st.tree t
  price : t.read (r+16) = st.v j
  a : t.read (r+17) = st.a j
  weight : t.read (r+18) = st.P j
  norm : t.read (r+20) = st.norm
  index : Index (readBank r t) j q

def refresh := seq (emit rates) pair
def refreshCost (n : ℕ) := 21 + (putCost n + putCost n)

theorem refresh_runs (h : Live r B st.tree t) (hi : Index (readBank r t) j q)
    (hr : Fields (readBank r t) d st j b) (hv : t.read (r+14) = v) (m : ℝ) :
    ∃ u, (refresh r).Runs sem t u (refreshCost (p+q+p)) ∧
      Result r B j (evalExact (writePriceM d st j v m b)) u ∧
      PreservesOutside t u (patchWrites r B (p+q+p)) := by
  let s := readBank r t
  obtain ⟨w,hw,hh,he,hf⟩ := h.arithmetic (emit_runs rates s) (rates_preserve s)
  have hr' : Rates (readBank r w) d st j v b := by rw [he]; exact rates_eval hr hv
  have hi' : Index (readBank r w) j q := by
    rw [he]
    exact ⟨(rates_preserve s 24 (by decide)).trans hi.index,
      (rates_preserve s 25 (by decide)).trans hi.offset⟩
  obtain ⟨u,hu,hu',hf'⟩ := pair_runs hh hi' hr' m
  have hk := above hh.after hf'
  have hv' := hr'.frame hk
  rw [writePriceM_eval]
  refine ⟨u,hw.thenDo hu,⟨hu',?_,?_,?_,hv'.norm,hi'.frame hk⟩,frame_pair hf hf'⟩
  · simp only [writePriceModel,Function.update_self]
    exact hv'.price
  · simp only [writePriceModel,Function.update_self]
    exact hv'.a
  · simp only [writePriceModel,Function.update_self]
    exact hv'.weight

end BlockFlow.Ipm.Nonlinear.Native.Patch

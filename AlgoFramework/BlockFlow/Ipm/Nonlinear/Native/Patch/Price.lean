import BlockFlow.Ipm.Nonlinear.Native.Patch.Refresh
import BlockFlow.Ipm.Nonlinear.Cache.Price

/-! # Cached price step through both physical sampler writes -/

namespace BlockFlow.Ipm.Nonlinear.Native.Patch

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer Cache

variable {r B N p q f : ℕ} {t : Memory} {d : Data ℝ N p q}
    {st : Cache.State ℝ N p q} {j : Fin p}

def price := seq predict refresh

def priceCost (n f : ℕ) :=
  Kernel.steps f + 5 + Kernel.steps f + refreshCost n

-- Sketch: use the exact prediction trace to pay for both kernel
-- calls. The refreshed leaves share the same sampler heap.
theorem price_runs (h : Live r B st.tree t) (hi : Index (readBank r t) j q)
    (hr : Fields (readBank r t) d st j (st.colB j))
    (hp : Prediction (readBank r t) d st j f)
    (hc : Trace (Supported f) (predictM d st j)) :
    ∃ u, (price r).Runs sem t u (priceCost (p+q+p) f) ∧
      Result r B j (evalExact (priceStepM d st j)) u ∧
      PreservesOutside t u (patchWrites r B (p+q+p)) := by
  obtain ⟨s,hs,hv,hk⟩ := hp.runs hc
  obtain ⟨w,hw,hh,he,hf⟩ := h.arithmetic hs (fun i h => hk i (by omega))
  have hkeep : Keeps (readBank r t) (readBank r w) := by rw [he]; exact hk
  have hv' : readBank r w 14 = evalExact (predictM d st j) := by rw [he,hv]
  have hr' : Fields (readBank r w) d st j (st.colB j) :=
    ⟨(hkeep 16 (by decide)).trans hr.demand,(hkeep 20 (by decide)).trans hr.col,
      (hkeep 21 (by decide)).trans hr.total,(hkeep 22 (by decide)).trans hr.old,
      (hkeep 23 (by decide)).trans hr.norm⟩
  obtain ⟨u,hu,hu',hf'⟩ := refresh_runs hh (hi.frame hkeep) hr' hv' (st.MTr j)
  rw [priceStepM,evalExact_bind]
  exact ⟨u,hw.thenDo hu,hu',fun i hn =>
    (hf' i hn).trans (hf i (fun hi => hn (.inl hi)))⟩

end BlockFlow.Ipm.Nonlinear.Native.Patch

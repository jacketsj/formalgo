import BlockFlow.Ipm.Nonlinear.Native.Patch.Window
import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Context

/-! # Native price prediction from the cached row -/

namespace BlockFlow.Ipm.Nonlinear.Native.Patch

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer Cache

/-- The first kernel leaves H(v) at slot 14. Form the argument
of the inverse kernel in slot zero using the cached residual. -/
def advance : Lines :=
  [.binary 2 .add 16 17, .binary 3 .mul 18 14, .binary 2 .add 2 3,
   .binary 2 .div 2 19, .binary 0 .sub 14 2]

def predict : LocalCode.Block :=
  seq (seq (Kernel.code .forward) (emit advance)) (Kernel.code .inverse)

variable {N p q f : ℕ} {d : Data ℝ N p q} {st : Cache.State ℝ N p q}
    {j : Fin p} {s : Regs}

structure Prediction (s : Regs) (d : Data ℝ N p q) (st : Cache.State ℝ N p q)
    (j : Fin p) (f : ℕ) : Prop where
  current : s 0 = st.v j
  fuel : s 1 = f
  demand : s 16 = d.g j
  matrix : s 17 = st.MTr j
  mu : s 18 = d.mu
  rate : s 19 = st.P j

-- Sketch: recover both argument bounds from the trace of the
-- existing price predictor. The two kernels share a single bank.
theorem Prediction.runs (h : Prediction s d st j f)
    (hc : Trace (Supported f) (predictM d st j)) :
    ∃ t, Runs predict s t (Kernel.steps f + 5 + Kernel.steps f) ∧
      t 14 = evalExact (predictM d st j) ∧ Keeps s t := by
  unfold predictM at hc
  simp only [Trace.bind_iff,Trace.ask_iff,evalExact_ask,Spec.evalOp,Supported,true_and] at hc
  obtain ⟨t,ht,ht1,ht14,hk⟩ := invoke .forward s f h.fuel (by rw [h.current]; exact hc.1)
  change t 14 = H (s 0) at ht14
  rw [h.current] at ht14
  have h1 : run advance t 1 = f := by
    simp +decide [advance,read_step,ht1]
  have h0 : run advance t 0 = H (st.v j) -
      (d.g j + st.MTr j + d.mu * H (st.v j)) / st.P j := by
    simp +decide [advance,read_step,Step.value,NativeReal.evalOp,ht14,
      hk 16 (by decide),hk 17 (by decide),hk 18 (by decide),hk 19 (by decide),
      h.demand,h.matrix,h.mu,h.rate]
  obtain ⟨u,hu,_,hu14,hu'⟩ := invoke .inverse _ f h1 (by rw [h0]; exact hc.2.1)
  have ha := keeps advance (by simp +decide [advance,Step.target]) t
  refine ⟨u,(ht.seq (emit_runs advance t)).seq hu,?_,(hk.trans ha).trans hu'⟩
  rw [hu14,h0]
  rfl

end BlockFlow.Ipm.Nonlinear.Native.Patch

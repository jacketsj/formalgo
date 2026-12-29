import BlockFlow.Ipm.Nonlinear.Native.Patch.Predict

/-! # Compute a common price patch for both kinds of coordinate steps -/

namespace BlockFlow.Ipm.Nonlinear.Native.Patch

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer Cache

/-- Compute the two new leaf weights, the price and the norm.
The five outputs are above the sampler's 16-cell scratch window. -/
def rates : Lines :=
  [.literal 2 0, .literal 3 1, .literal 4 2, .literal 5 200,
   .binary 6 .less 14 2, .binary 6 .mul 4 6, .binary 6 .sub 3 6, .binary 6 .mul 6 14,
   .binary 7 .less 16 2, .binary 7 .mul 4 7, .binary 7 .sub 3 7, .binary 7 .mul 7 16,
   .move 16 14, .binary 17 .add 3 6,
   .binary 18 .add 17 7, .binary 18 .add 18 20, .binary 18 .mul 5 18,
   .binary 19 .mul 5 17, .binary 19 .mul 19 21,
   .binary 20 .sub 17 22, .binary 20 .add 23 20]

variable {N p q : ℕ} {d : Data ℝ N p q} {st : Cache.State ℝ N p q}
    {j : Fin p} {s : Regs} {v b : ℝ}

structure Fields (s : Regs) (d : Data ℝ N p q) (st : Cache.State ℝ N p q)
    (j : Fin p) (b : ℝ) : Prop where
  demand : s 16 = d.g j
  col : s 20 = b
  total : s 21 = d.colTotal j
  old : s 22 = st.a j
  norm : s 23 = st.norm

structure Rates (s : Regs) (d : Data ℝ N p q) (st : Cache.State ℝ N p q)
    (j : Fin p) (v b : ℝ) : Prop where
  price : s 16 = v
  a : s 17 = 1 + |v|
  weight : s 18 = 200 * (1 + |v| + |d.g j| + b)
  column : s 19 = 200 * (1 + |v|) * d.colTotal j
  norm : s 20 = st.norm + (1 + |v| - st.a j)

private theorem abs_formula (x : ℝ) :
    (1 - (if x < 0 then 2 else 0)) * x = |x| := by
  by_cases h : x < 0
  · rw [if_pos h,abs_of_neg h]; ring
  · simp [h,abs_of_nonneg (le_of_not_gt h)]

theorem rates_eval (h : Fields s d st j b) (hv : s 14 = v) :
    Rates (run rates s) d st j v b := by
  constructor <;>
    simp +decide [rates,read_step,Step.value,NativeReal.evalOp,abs_formula,
      h.demand,h.col,h.total,h.old,h.norm,hv]

theorem rates_preserve (s : Regs) (i : Fin 32) (hi : 21 ≤ i.val) :
    run rates s i = s i := by
  have aux (is : Lines) (hi' : ∀ e ∈ is, e.target.val < 21) (u : Regs) :
      run is u i = u i := by
    induction is generalizing u with
    | nil => rfl
    | cons e es ih =>
      have hl := hi' e (by simp)
      have hn : i ≠ e.target := fun he => by rw [he] at hi; omega
      rw [run_cons,ih (fun a ha => hi' a (by simp [ha])),read_step,if_neg hn]
  apply aux
  simp +decide [rates,Step.target]

end BlockFlow.Ipm.Nonlinear.Native.Patch

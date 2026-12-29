import BlockFlow.Ipm.Nonlinear.Native.ScaleDyadicStep

/-! # Terminating native dyadic scale search

The loop tests its actual comparison flag against zero. It stops
at the first power of two at least the original scalar, rather than
computing an integer logarithm or using a fixed unpriced iteration
count. The proof counts both the body and the terminal test.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Scale.Doubling

open Engine NativeReal Formalgo BlockFlow.Gen
open BlockFlow.Ipm.Nonlinear.Parameters

def loop (r input : ℕ) : Code := CodeFragment.repeatUntil (equal (r+4) (r+2)) (body r input)
def code (r input : ℕ) : Code := (init r input).thenDo (loop r input)

variable {r input : ℕ} {x : ℝ} {t : Memory}

-- Sketch: At j = scaleBits x, the stored strict comparison is
-- false, so the equality test exits. At each earlier exponent,
-- the input exceeds the current power and the native flag is one;
-- execute one doubling body and recurse on the remaining exponent.
theorem State.loop_runs {j k : ℕ} (h : State r input x j t) (hsep : ¬region r input)
    (hk : j+k = scaleBits x) :
    ∃ u, (loop r input).Runs sem t u (4*k+1) ∧
      State r input x (scaleBits x) u ∧ PreservesOutside t u (region r) := by
  induction k generalizing j t with
  | zero =>
    have hj : j = scaleBits x := by omega
    have hx : x ≤ (2:ℝ)^j := (scaleBits_le_iff x j).mp hj.ge
    have hflag : t.read (r+4) = t.read (r+2) := by
      rw [h.flag,h.zero,evalOp,if_neg (not_lt_of_ge hx)]
    refine ⟨t,CodeFragment.until_stop (equal_true t _ _ hflag),?_,fun _ _ => rfl⟩
    exact hj ▸ h
  | succ k ih =>
    have hj : j < scaleBits x := by omega
    have hx : (2:ℝ)^j < x := lt_of_not_ge (fun h' => (not_le_of_gt hj) ((scaleBits_le_iff x j).mpr h'))
    have hflag : t.read (r+4) ≠ t.read (r+2) := by
      rw [h.flag,h.zero,evalOp,if_pos hx]
      norm_num
    obtain ⟨v,hv,hs,hf⟩ := h.advance hsep
    obtain ⟨u,hu,he,hkeep⟩ := ih hs (by omega)
    refine ⟨u,?_,he,(hf.trans hkeep).mono (fun _ h' => h'.elim id id)⟩
    rw [show 4*(k+1)+1 = 3+(4*k+1)+1 by omega]
    exact CodeFragment.until_step (equal_false t _ _ hflag) hv hu

/-- Exact charged search, including initialization and final successful
exit test. The two output cells contain the exponent as a natural real
and its dyadic power. The source scalar remains intact. -/
theorem runs (hsep : ¬region r input) (hx : t.read input = x) :
    ∃ u, (code r input).Runs sem t u (4*scaleBits x+6) ∧
      u.read r = (scaleBits x : ℝ) ∧ u.read (r+1) = dyadicScale x ∧
      x ≤ u.read (r+1) ∧ PreservesOutside t u (region r) := by
  obtain ⟨v,hv,hs,hf⟩ := init_runs hsep hx
  obtain ⟨u,hu,he,hkeep⟩ := hs.loop_runs hsep (show 0+scaleBits x = scaleBits x by omega)
  refine ⟨u,?_,he.exponent,he.power,?_,(hf.trans hkeep).mono (fun _ h => h.elim id id)⟩
  · rw [show 4*scaleBits x+6 = 5+(4*scaleBits x+1) by omega]
    exact hv.thenDo hu
  · rw [he.power]
    exact (scaleBits_le_iff x _).mp le_rfl

end BlockFlow.Ipm.Nonlinear.Native.Scale.Doubling

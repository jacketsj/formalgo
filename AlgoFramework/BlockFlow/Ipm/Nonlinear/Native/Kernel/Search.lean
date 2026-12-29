import BlockFlow.Ipm.Nonlinear.Native.Kernel.Update

/-! # Native bisection with an exact data-independent instruction count -/

namespace BlockFlow.Ipm.Nonlinear.Native.Kernel

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode
open Execution.Regularizer Gen Parameters

def iteration (m : Mode) : LocalCode.Block :=
  seq (seq (seq (emit halve) squares) (emit (trial m))) (emit select)

def search (m : Mode) : LocalCode.Block := loop (6 : Fin 16) 2 (iteration m)

def cost : ℕ → ℕ
  | 0 => 1
  | j+1 => (3*j+13) + cost j + 1

variable {s : State} {x : ℝ} {f j k : ℕ}

theorem iteration_runs (m : Mode) (h : Ready s x f k (2^(j+1))) :
    ∃ t, Runs (iteration m) s t (3*j+13) ∧ Ready t x f (next k j (target m x)) (2^j) := by
  obtain ⟨hh,hp⟩ := halve_step h
  obtain ⟨u,hu,hr,hq⟩ := squares_runs j (by omega) hh hp
  obtain ⟨hv,hp',hb⟩ := trial_step m hr hq
  have hrun := (((emit_runs halve s).seq hu).seq (emit_runs (trial m) u)).seq
    (emit_runs select (run (trial m) u))
  rw [show 3*j+13 = 3+(3*j+1)+4+5 by omega]
  exact ⟨_,hrun,select_step hv hp' hb⟩

-- Sketch: each step halves the interval still containing the desired
-- piece index. Width one forces the lower endpoint to equal that index.
theorem search_runs (m : Mode) (h : Ready s x f k (2^j))
    (hb : Brackets k j (target m x)) :
    ∃ t, Runs (search m) s t (cost j) ∧ Ready t x f (target m x - 1) 1 := by
  induction j generalizing k s with
  | zero =>
    simp [Brackets] at hb
    have hk : k = target m x - 1 := by omega
    rw [pow_zero,hk] at h
    exact ⟨s,stop _ _ _ (h.width.trans h.one.symm),h⟩
  | succ j ih =>
    obtain ⟨u,hu,hr⟩ := iteration_runs m h
    obtain ⟨t,ht,hout⟩ := ih hr (brackets_next hb)
    have hn : s 6 ≠ s 2 := by
      rw [h.width,h.one]
      exact ne_of_gt (one_lt_pow₀ (by norm_num) (by omega))
    exact ⟨t,more hn hu ht,hout⟩

theorem cost_bound (j : ℕ) : cost j ≤ 2*j^2+14*j+1 := by
  induction j with
  | zero => simp [cost]
  | succ j ih => rw [cost]; nlinarith

end BlockFlow.Ipm.Nonlinear.Native.Kernel

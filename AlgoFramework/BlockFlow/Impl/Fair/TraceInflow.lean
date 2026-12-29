import BlockFlow.Impl.CMGPrep.RationalIncidenceBound
import BlockFlow.Impl.Fair.TraceSums
import BlockFlow.Impl.Fair.Remainder

/-!
# Pointwise bounds for incidence and residual demands

A general incidence traversal accounts for both endpoint writes
of every edge, including loops. One additional subtraction per
vertex computes the demand error.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

variable (G : Digraph n m) {f : Fin m → ℚ}

theorem zero_width (h : 1 ≤ W) : RatWidth W 0 :=
  RatWidth.mono (w := 1) (by unfold RatWidth; decide) h

theorem cell_zero : GridValue D w default := by
  rw [show (default : ℚ) = 0 by decide]
  exact GridValue.zero

theorem inflow (hf : Cells D w f) (hd : GridSize d D)
    (hm : m ≤ 2 ^ l) (hw : d + (l + (w+1)) + 1 ≤ W) :
    RatRun W (CMGPrep.inflowM G f) (Cells D (l + (w+1))) := by
  have h := CMGPrep.inflowM_bound G f (M := 2 ^ w)
    (fun i => ⟨(hf i).grid, by exact_mod_cast (hf i).mag⟩) hd.1
  have hm' : m * (2 * 2^w) ≤ 2 ^ (l + (w+1)) := by
    rw [pow_add, pow_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ hm
  refine ⟨ratWidthTrace_mono h.1 (le_trans ?_ hw), ?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hd.2)
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hm')) 1
  · exact h.2.mono fun y hy i =>
      ⟨(hy i).1, (hy i).2.trans (by exact_mod_cast hm')⟩

def errBits (l w : ℕ) := l + (w+1) + 1

theorem remainder {b : Fin n → ℚ} (hb : Cells D w b) (hf : Cells D w f)
    (hd : GridSize d D) (hm : m ≤ 2 ^ l) (hw : d + errBits l w ≤ W) :
    RatRun W (remainderM G b f) (Cells D (errBits l w)) := by
  unfold remainderM
  unfold errBits at *
  refine (inflow G hf hd hm (W := W) (by omega)).bind fun y hy => ?_
  refine RatRun.gather cell_zero fun i => ?_
  have hi := (hb i).mono (show w ≤ l+(w+1) by omega)
  exact RatRun.ask (q := .sub (b i) (y i))
    ⟨(hi.width hd).mono (by omega), ((hy i).width hd).mono (by omega)⟩ rfl (hi.sub (hy i))

end BlockFlow.Impl.Fair.Trace

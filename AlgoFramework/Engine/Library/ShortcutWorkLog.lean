import Engine.Library.ShortcutReversePipeline

/-! The physical queue and pairing allowances are genuinely
sparse: the reverse pipeline costs linear input size times
at most a square of the public binary logarithm. All work
terms here are from the compiled pipeline's explicit fee. -/

namespace Engine.Library.ShortcutPipeline

open Engine

def span (x : Input) := n x+m x+1
def logSpan (x : Input) := Nat.clog 2 (span x+1)+1

-- Sketch: The number of candidates is at most twice the
-- input span. The pairing budget multiplies it by two
-- and the public ceiling logarithm of the vertex count.
theorem P_le (x : Input) : P x ≤ 4*span x*logSpan x := by
  have h : R x ≤ 2*span x := by unfold R span; omega
  have hl : Nat.clog 2 (n x) + 1 ≤ logSpan x := by
    unfold logSpan span
    exact Nat.add_le_add_right (Nat.clog_monotone 2 (by omega)) 1
  unfold P
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) hl).trans_eq (by ring)

-- Sketch: All potential queue pushes fit a linear-times-
-- logarithmic envelope. Since the span and its logarithm
-- both fit powers of two, the heap allowance is at most a
-- constant multiple of the same public logarithm.
theorem H_le (x : Input) : H x ≤ 18*logSpan x := by
  let S := span x
  let L := logSpan x
  have hS : 1 ≤ S := by unfold S span; omega
  have hL : 1 ≤ L := by unfold L logSpan; omega
  have hpow : S ≤ 2^L := by
    have h := Nat.le_pow_clog (b := 2) (by decide) (S+1)
    exact (show S≤S+1 by omega).trans (h.trans (Nat.pow_le_pow_right (by decide) (by unfold L logSpan S; omega)))
  have hpowL : L ≤ 2^L := Nat.lt_two_pow_self.le
  have hP : P x ≤ 4*S*L := P_le x
  have hn : n x+1≤S := by unfold S span; omega
  have hC : n x+2*P x+1 ≤ 9*S*L := by
    have hSL : S≤S*L := Nat.le_mul_of_pos_right S (by omega)
    nlinarith
  have hCL : 9*S*L ≤ 2^(2*L+4) := by
    rw [show 2*L+4=L+L+4 by omega,pow_add,pow_add]
    have h := Nat.mul_le_mul hpow hpowL
    nlinarith
  have hl := Nat.clog_le_of_le_pow (hC.trans hCL)
  unfold H
  change 2*Nat.clog 2 (n x+2*P x+1)+2≤18*L
  omega

-- Sketch: Substitute the individual queue/count bounds
-- into the actual compiled fee. Each initialization or
-- extraction pays O(span*log), and the countdown and
-- heap storage pay O(span*log²).
theorem publicWork_log (x : Input) : publicWork x ≤ 10000*span x*(logSpan x)^2 := by
  let S := span x
  let L := logSpan x
  have hS : 1 ≤ S := by unfold S span; omega
  have hL : 1 ≤ L := by unfold L logSpan; omega
  have hn : n x ≤ S := by unfold S span; omega
  have hR : R x≤2*S := by unfold R S span; omega
  have hP : P x≤4*S*L := P_le x
  have hH : H x≤18*L := H_le x
  have hSL : S≤S*L := Nat.le_mul_of_pos_right S (by omega)
  have hL' : L≤S*L := Nat.le_mul_of_pos_left L (by omega)
  have hSL₂ : S*L≤S*L*L := Nat.le_mul_of_pos_right _ (by omega)
  have hC : n x+2*P x+1≤10*S*L := by nlinarith
  have hlog₁ := Nat.log2_le_self (n x)
  have hlog₂ := Nat.log2_le_self (n x+2*P x+1)
  have hheap : (2*H x+1)*(n x+2*P x)≤(37*L)*(10*S*L) := Nat.mul_le_mul (by omega) (by omega)
  have hloop : (4*n x+2*R x+9*P x+1)*(4*H x+96+2)≤(46*S*L)*(170*L) := by
    apply Nat.mul_le_mul <;> nlinarith
  unfold publicWork
  change _ ≤ 10000*S*L^2
  nlinarith

end Engine.Library.ShortcutPipeline

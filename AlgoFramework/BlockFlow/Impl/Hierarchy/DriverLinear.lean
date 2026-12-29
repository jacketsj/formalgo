import BlockFlow.Impl.Hierarchy.DriverCost

/-! # Linear dependence on the hierarchy size

A single physical width bounds all label, row and transpose
radices. Charge the level implementation separately, so that
the graph-dependent part of its price is paid once per call.
-/
namespace BlockFlow.Impl.Hierarchy.DriverWords

variable {N J W : Nat}

private theorem key_log {k t : Nat} (h : k ≤ 2^t) : k.log2 ≤ t := by
  have h' := Nat.log_mono_right (b := 2) h
  rwa [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at h'

theorem radix_log (hn : N ≤ 2^W) :
    (SuffixWords.radix N (2^W)).log2 ≤ 2*W+4 := by
  apply key_log
  have h : N+2^W+1 ≤ 2^(W+2) := by
    rw [pow_add]
    have : 1 ≤ (2:Nat)^W := Nat.one_le_two_pow
    omega
  rw [show 2*W+4 = (W+2)+(W+2) by omega,pow_add]
  exact Nat.mul_le_mul h h

theorem row_log (hn : N ≤ 2^W) : (N*(N+1)).log2 ≤ 2*W+1 := by
  apply key_log
  have h : N+1 ≤ 2^(W+1) := by
    rw [pow_succ]
    have : 1 ≤ (2:Nat)^W := Nat.one_le_two_pow
    omega
  rw [show 2*W+1 = W+(W+1) by omega,pow_add]
  exact Nat.mul_le_mul hn h

theorem inverse_log (hn : N ≤ 2^W) (hj : J ≤ 2^W) :
    (N*(J*N+1)+J*N).log2 ≤ 3*W+2 := by
  apply key_log
  have h : J*N ≤ 2^(W+W) := by rw [pow_add]; exact Nat.mul_le_mul hj hn
  have h' : J*N+1 ≤ 2^(W+W+1) := by
    rw [pow_succ]
    have : 1 ≤ (2:Nat)^(W+W) := Nat.one_le_two_pow
    omega
  have h1 := Nat.mul_le_mul hn h'
  rw [← pow_add] at h1
  have h2 := h.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : W+W ≤ W+(W+W+1)))
  rw [show 3*W+2 = W+(W+W+1)+1 by omega,pow_succ]
  omega

def assembly (W J : Nat) := 10000*(W+1)*(J+1)^3

set_option maxHeartbeats 1600000 in
-- Only the three logarithms depend on graph size nonlinearly.
theorem budget_linear (hn : N ≤ 2^W) (hj : J ≤ 2^W) (price : Nat) :
    budget N (2^W) J price ≤ (N+1)*assembly W J + J*price := by
  unfold budget stepBudget SuffixWords.budget LayerWords.budget MemberWords.budget
  dsimp only
  grw [radix_log hn,row_log hn,inverse_log hn hj]
  unfold assembly
  ring_nf
  omega

end BlockFlow.Impl.Hierarchy.DriverWords

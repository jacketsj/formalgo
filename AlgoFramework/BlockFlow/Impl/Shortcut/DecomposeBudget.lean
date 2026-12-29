import BlockFlow.Impl.Shortcut.DecomposeMeasure
import BlockFlow.Approx.Level.BoundsCounts

/-!
# Polynomial-logarithmic all-reply structural decomposition fee

The harmonic pairing budget is at most a linear record count times
the public logarithm. The heap population consists of the original
vertices plus two possible insertions for each pair. Its logarithm
therefore fits a fixed multiple of the public size logarithm.
Combining these bounds gives a near-linear structural allowance.
-/

namespace BlockFlow.Impl.Shortcut

open Engine.Priority BlockFlow.Gen.Shortcut BlockFlow.Approx.Level

-- Sketch: The pairing count uses the logarithm of the vertex count,
-- which is bounded by the public size logarithm.
theorem pairingBudget_le (B n m : ℕ) (hn : n ≤ B) :
    GlobalStore.pairingBudget n (m + 2 * n) ≤ 4 * logCount B * (n + m + 1) := by
  have hlog : Nat.clog 2 n + 1 ≤ logCount B :=
    Nat.succ_le_succ (Nat.clog_mono_right _ (by omega))
  unfold GlobalStore.pairingBudget
  calc
    _ ≤ (4 * (n + m + 1)) * logCount B :=
      Nat.mul_le_mul (by omega) hlog
    _ = _ := by ring

-- Sketch: The public heap cap is at most thirteen copies of
-- (B+1) times the public logarithm. Bound both factors by powers
-- of two before taking the logarithm of the positive cap plus one.
theorem heapUnit_le (B n m : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    heapUnit (n + 2 * GlobalStore.pairingBudget n (m + 2 * n)) ≤ 128 * logCount B := by
  let J := logCount B
  let X := B + 1
  let P := GlobalStore.pairingBudget n (m + 2 * n)
  let cap := n + 2 * P
  have hJ : 1 ≤ J := logCount_pos B
  have hlog : Nat.clog 2 n + 1 ≤ J := Nat.succ_le_succ (Nat.clog_mono_right _ (by omega))
  have hP : P ≤ 6 * X * J := by
    unfold P GlobalStore.pairingBudget
    exact Nat.mul_le_mul (by dsimp [X]; omega) hlog
  have hxJ : X ≤ X * J := by simpa using Nat.mul_le_mul_left X hJ
  have hcap : cap + 1 ≤ 16 * X * J := by
    dsimp [cap]
    have hnX : n + 1 ≤ X := by dsimp [X]; omega
    rw [show 16 * X * J = 16 * (X * J) by ring] at *
    have hp : 6 * X * J = 6 * (X * J) := by ring
    rw [hp] at hP
    omega
  have hX : X ≤ 2 ^ Nat.clog 2 X := Nat.le_pow_clog (by decide) _
  have hpow : cap + 1 ≤ 2 ^ (4 + Nat.clog 2 X + J) := calc
    _ ≤ 16 * X * J := hcap
    _ ≤ 2 ^ 4 * 2 ^ Nat.clog 2 X * 2 ^ J :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hX) Nat.lt_two_pow_self.le
    _ = _ := by simp [pow_add]
  have hc := Nat.clog_le_of_le_pow hpow
  have hl := Nat.log_le_clog 2 (cap + 1)
  rw [← Nat.log2_eq_log_two] at hl
  change heapUnit cap ≤ 128 * J
  unfold heapUnit
  unfold J logCount X at *
  omega

-- Sketch: The constant scans and initial slot/heap setup are
-- linear. Substitute the harmonic pairing count and logarithmic
-- heap-operation allowance into the accumulated work.
theorem decomposeBudget_le (B n m : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    decomposeBudget n m ≤ 3000 * logCount B ^ 2 * (n + m + 1) := by
  let w := n + m + 1
  let J := logCount B
  let R := m + 2 * n
  let P := GlobalStore.pairingBudget n R
  let U := heapUnit (n + 2 * P)
  have hJ : 1 ≤ J := logCount_pos B
  have hP : P ≤ 4 * J * w := pairingBudget_le B n m hn
  have hU : U ≤ 128 * J := heapUnit_le B n m hn hm
  have hw : w ≤ J ^ 2 * w := by
    simpa using Nat.mul_le_mul_right w (Nat.one_le_pow _ _ hJ)
  have hJw : J * w ≤ J ^ 2 * w := by
    have h : J ≤ J ^ 2 := by rw [pow_two]; simpa using Nat.mul_le_mul_left J hJ
    exact Nat.mul_le_mul_right _ h
  have hbase : 16 * (m + 3 * n + 1) + 16 * (3 * n + R + n + 1) +
      2 * R + 24 * (n + 1) + 4 * R + 4 ≤ 200 * w := by
    unfold R w
    omega
  have hUn : U * n ≤ 128 * (J * w) := calc
    _ ≤ (128 * J) * w := Nat.mul_le_mul hU (by unfold w; omega)
    _ = _ := by ring
  have hUp : 80 + 4 * U ≤ 592 * J := by omega
  have hpair : (80 + 4 * U) * P ≤ 2368 * (J ^ 2 * w) := calc
    _ ≤ (592 * J) * (4 * J * w) := Nat.mul_le_mul hUp hP
    _ = _ := by ring
  unfold decomposeBudget GlobalState.eliminationBudget GlobalState.surgeryUnit
  change 16 * (m + 3 * n + 1) + (16 * (3 * n + R + n + 1) + U * n +
    (2 * R + U * n + (80 + 4 * U) * P + 24 * (n + 1))) +
      (4 * (R + 2 * P) + 4) ≤ 3000 * J ^ 2 * w
  rw [show 3000 * J ^ 2 * w = 3000 * (J ^ 2 * w) by ring]
  rw [show 4 * J * w = 4 * (J * w) by ring] at hP
  omega

end BlockFlow.Impl.Shortcut

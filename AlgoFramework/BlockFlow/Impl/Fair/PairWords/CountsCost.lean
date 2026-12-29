import BlockFlow.Impl.Fair.PairWords.Counts
import Engine.WordMetric

/-! The two-word public schedule is included in the complete
constant and logarithmic computation estimate. -/
namespace BlockFlow.Impl.Fair.PairWords.Counts

open Engine MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Approx.Level

theorem source_total_le (B r : Nat) :
    total work (B,r) ≤ 443+40*logCount B+40*Nat.clog 2 (r+8) := by
  have h1 := Nat.log_le_clog 2 (B+1)
  have h2 := Nat.log_le_clog 2 (r+8)
  rw [← Nat.log2_eq_log_two] at h1 h2
  change 440+40*(B+1).log2+40*(r+8).log2+2+1 ≤ _
  unfold logCount
  omega

theorem source_metric_le {B r w : Nat} (hB : B ≤ 2^w) (hr : r ≤ 2^w) :
    inputMetric ((B,r) : Input) ≤ 2^(w+1) := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show w ≤ w+1 by omega)
  apply WordMetric.metric_le
  · exact WordMetric.prod (WordMetric.nat (hB.trans h)) (WordMetric.nat (hr.trans h))
  · change 2 ≤ _
    rw [pow_add]
    have : 1 ≤ 2^w := Nat.pow_pos (by decide)
    omega

end BlockFlow.Impl.Fair.PairWords.Counts

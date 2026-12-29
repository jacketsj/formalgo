import BlockFlow.Impl.Settings.Words.Execution.RecordWork
import BlockFlow.Impl.Settings.Words.Law
import BlockFlow.Impl.Settings.HierarchyWidth

/-! Exact public operation bound of the compiled shape settings.
All variable loops are powers and binary logarithms; their
actual loop counts appear in the returned trial record. -/
namespace BlockFlow.Impl.Settings.Words.Execution
open Engine Engine.Library BlockFlow.Impl.Sampling

attribute [local irreducible] settings settingsPlan

set_option maxHeartbeats 4000000 in
/-- The actual compiled shape settings cost is bounded by the
same public word width as the idealized counted preparation. -/
-- Sketch: On the checked cap the exact emitted settings agree
-- with the source. Each of their recorded search counts is
-- linearly bounded by the public shape width.
theorem fee_source (x : Input) (hx : Adequate x) : fee x≤1000000000000*inputWidth (a x) (sourceShape x) := by
  let s := sourceShape x
  let W := inputWidth (a x) s
  obtain ⟨hW,he,_,hm,hc⟩ := inputWidth_bounds (a x) s
  have hlog := (refineLog_arg_width hW hm hc).clog_le
  change Nat.clog 2 (1+1300*m x+dim (m x) (count x))≤4*W at hlog
  have hEll : ell x≤ W := he
  have hpow : 2*exponent x≤169*W := by unfold exponent; omega
  exact fee_of_record x (settingsPlan (a x) s).value W (settings_source x hx) hW hpow hlog
    (settingsPlan_width (a x) s).trial

/-- All reached hierarchy shapes have the common public linear
operation bound even on an arbitrary observed family. -/
theorem fee_hierarchy (x : Input) (hx : Adequate x)
    (he : 1≤ ell x) (hm : m x≤ Online.bound (ell x)) (hl : left x≤169*ell x)
    (hc : count x≤ BlockFlow.Approx.Level.levelCountBound (Online.bound (ell x))*Online.bound (ell x)) :
    fee x≤1000000000000*(112*ell x+Nat.clog 2 (a x+1)) :=
  (fee_source x hx).trans (Nat.mul_le_mul_left _ (hierarchy_inputWidth_le (a x) (sourceShape x) he hm hl hc))

end BlockFlow.Impl.Settings.Words.Execution

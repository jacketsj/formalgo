import BlockFlow.Impl.Settings.Words.Execution.CountsWork
import BlockFlow.Impl.Settings.Words.Law
import BlockFlow.Impl.Settings.HierarchyWidth

/-! Exact public operation bound of the compiled shape settings.
All variable loops are powers and binary logarithms; their
actual loop counts appear in the returned trial record. -/
namespace BlockFlow.Impl.Settings.Words.Execution
open Engine Engine.Library BlockFlow.Impl.Sampling

attribute [local irreducible] settings settingsPlan

-- Sketch: On a supplied encoded settings record, the five
-- counted logarithms have the bounds recorded by its trial
-- fields. No source algorithm is expanded in this inequality.
theorem fee_of_record (x : Input) (u : SettingsData) (W : ℕ)
    (h : settings x=encode u) (hW : 20 ≤ W) (hk : 2*exponent x≤169*W)
    (hl : Nat.clog 2 (1+1300*m x+dim (m x) (count x))≤4*W)
    (ht : u.trial.Fits (settingsWidthCoeff*W)) : fee x≤1000000000000*W := by
  rw [fee_counts,h,clog_eq]
  have hu := ht.up
  have hd := ht.down
  have hh := ht.halves
  have hb := ht.bits
  have hbis := ht.bis
  unfold settingsWidthCoeff at hu hd hh hb hbis
  change 2*exponent x+2*Nat.clog 2 (1+1300*m x+dim (m x) (count x))+
    4*u.trial.up+6*u.trial.down+2*u.trial.halves+2*u.trial.bits+2*u.trial.bis+106≤1000000000000*W
  omega

end BlockFlow.Impl.Settings.Words.Execution

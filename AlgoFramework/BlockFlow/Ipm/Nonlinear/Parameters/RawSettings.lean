import BlockFlow.Ipm.Nonlinear.Parameters.Settings
import BlockFlow.Ipm.Nonlinear.Raw.Trial

/-! # Exact agreement with the raw refinement settings

The general numerical methods use an explicit scalar input record
and counts. On the actual raw saddle system these inputs are the
trimmed error budget, curvature, accuracy, quality, and lifted
dimension. Its natural price and block counts contain no scalar
conversion of problem data.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Ipm.Nonlinear.Raw

variable {I : BlockInstance} (d : Problem I) {s : IpmState I} {q : ℝ}

/-- Source scalar record supplied to the actual parameter method. -/
noncomputable def rawInput (s : IpmState I) (q : ℝ) (cs : Cuts I) : RefineInput ℝ :=
  ⟨I.m,(point d s).Γ,d.L,d.ε,q,refineDimension I cs.length⟩

def priceCount (I : BlockInstance) (count : Nat) : Nat := count+I.J
def blockCount (I : BlockInstance) : Nat := I.m+(I.m+I.K)

theorem priceCount_eq (h : Ready d s) (hq : 0 ≤ q) (cs : Cuts I) :
    priceCount I cs.length=(systemOf d h hq cs).p := by
  simp [priceCount,systemOf,system,systemWith]

theorem blockCount_eq (h : Ready d s) (hq : 0 ≤ q) (cs : Cuts I) :
    blockCount I=(systemOf d h hq cs).q := by
  simp [blockCount,systemOf,system,systemWith]

/-- Convert an exactly evaluated numerical record to the existing
raw trial interface. -/
def SettingsOutput.raw (u : SettingsOutput ℝ) : Raw.Settings :=
  ⟨u.initial,u.b.model,u.radius,u.lip⟩

theorem sourceRefine_params (s : IpmState I) (q : ℝ) (cs : Cuts I) :
    (sourceRefine (rawInput d s q cs)).parameters=Raw.params d s q cs := rfl

theorem sourceRefine_mu (s : IpmState I) (q : ℝ) (cs : Cuts I) :
    (sourceRefine (rawInput d s q cs)).mu=(Raw.params d s q cs).mu := rfl

-- Sketch: The actual system's price and block counts have the
-- displayed finite-sum sizes. Geometry and trial formulas then
-- agree definitionally with the raw settings record.
theorem settingsSource_raw (h : Ready d s) (hq : 0 ≤ q) (cs : Cuts I) (overlap k : Nat) :
    (settingsSource (rawInput d s q cs) (sourceRefine (rawInput d s q cs))
      (priceCount I cs.length) (blockCount I) overlap k).raw=Raw.settings d h hq cs overlap k := by
  rw [priceCount_eq d h hq cs,blockCount_eq d h hq cs]
  rfl

-- Sketch: Apply the two generic exact method evaluations with the
-- actual scalar record, and project them to the raw interface.
theorem parametersM_raw (h : Ready d s) (hq : 0 ≤ q) (cs : Cuts I)
    (overlap k rootFuel countFuel : Nat)
    (hr : RefineFunded (rawInput d s q cs) rootFuel)
    (hc : SettingsFunded (rawInput d s q cs) (sourceRefine (rawInput d s q cs))
      (priceCount I cs.length) (blockCount I) overlap k countFuel) :
    ∃ p u, evalExact (parametersM (rawInput d s q cs)
      (priceCount I cs.length) (blockCount I) overlap k rootFuel countFuel)=some (p,u) ∧
      p.parameters=Raw.params d s q cs ∧ p.mu=(systemOf d h hq cs).mu ∧
      u.raw=Raw.settings d h hq cs overlap k := by
  refine ⟨_,_,parametersM_eval _ _ _ _ _ _ _ hr hc,sourceRefine_params d s q cs,?_,settingsSource_raw d h hq cs overlap k⟩
  exact sourceRefine_mu d s q cs

end BlockFlow.Ipm.Nonlinear.Parameters

import BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup.Exact
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed.Public

/-! # Concrete exact-derivative packed replay

The raw builder instantiates the packed family without any
remaining program agreement assumption. The original public
hierarchy and tape bounds are retained. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup
open Engine Engine.Independent BlockFlow.Gen BinaryReplay
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Tape.Installed

variable {I : BlockInstance} (d : Problem I) {L : ℝ} (hc : I.SmoothCosts L) (a : Nat)

noncomputable def exactTape : List Nat → Nat → Option (ExitResult I) × Nat :=
  Packed.installedTape (exactPrograms d a hc)

-- Sketch: specialize the installed packed tape theorem to the
-- constructed raw builder and its checked program equality.
theorem exactTransfer :
    let run := fun bits : List Bool=>exactTape d hc a (bits.map Bool.toNat) 0
    (tapePMF (Law.uniform Bool) (installedBudget a d)).toOuterMeasure
      {bits | (run bits).1=none}≤ENNReal.ofReal (1/d.R^a) ∧
    ∀ bits,(run bits).2 ≤ installedBudget a d ∧
      ∀ o,(run bits).1=some o→I.Certified d.ε d.δ o.flow o.price :=
  Packed.installedTransfer (exactPrograms d a hc)

end BlockFlow.Ipm.Nonlinear.Words.Runtime.RawSetup

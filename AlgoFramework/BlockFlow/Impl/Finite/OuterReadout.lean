import BlockFlow.Impl.Finite.OuterUpdate
import BlockFlow.Impl.Finite.ReducedOwned
import BlockFlow.Impl.Settings.Plan

/-!
# A numerical readout on finite arrays

The public parameter record supplies the exact rational step and
conditioning factor. The accepted word buffer supplies the two
coordinate vectors. The readout is executable independently of
the mathematical state and sparse-family witnesses.
-/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Ipm.PriceRep BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Spec

variable {n m J L K : ℕ} {V : Type}

def unpack (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (u : ParameterData) (z : Storage.Dynamic) :=
  updatePlan p x S N u.alpha u.h (fun i => Storage.read z.1 i.val)
    (fun j => (Storage.read z.2.1 j.val).1)

def readout (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (u : ParameterData) (y : Storage.Dynamic × ℕ) :
    Charged (Option (PointData n m J)) :=
  match AttemptSpec.readFlag y with
  | none => Charged.pay 1 none
  | some z => Charged.pay 1 z |>.thenDo fun b => (unpack p x S N u b).map some

theorem readout_value (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (u : ParameterData) (y : Storage.Dynamic × ℕ) :
    (readout p x S N u y).value =
      (AttemptSpec.readFlag y).map (fun z => (unpack p x S N u z).value) := by
  unfold readout
  cases AttemptSpec.readFlag y <;> rfl

theorem readout_cost (p : PointData n m J) (x : IpmIn V n m J L K)
    (S N : ℕ) (u : ParameterData) (y : Storage.Dynamic × ℕ) :
    (readout p x S N u y).cost ≤ 1 + 150 * (n + m + J + L + Point.volume x + 1) := by
  unfold readout
  cases AttemptSpec.readFlag y with
  | none => exact Nat.le_add_right _ _
  | some z => exact Nat.add_le_add le_rfl (updatePlan_cost p x S N _ _ _ _)

-- Sketch: Recover the two exact fields from the integer settings
-- computation without querying the scalar interpretation.
theorem settings_update_parameters (a : ℕ) (s : Sampling.Shape) :
    let u := (settingsPlan a s).value.param
    (u.alpha : Fraction).model = (shapeParams a s).alpha ∧
      u.h.model = (shapeParams a s).h := by
  intro u
  have he := settingsPlan_model a s
  have hα : (u.alpha : ℝ) = (shapeParams a s).alpha := congrArg (fun t => t.alpha) he
  exact ⟨(Fraction.model_natCast _).trans hα, congrArg (fun t => t.h) he⟩

end BlockFlow.Impl.Finite.Outer

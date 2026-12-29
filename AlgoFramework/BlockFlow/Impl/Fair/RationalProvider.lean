import BlockFlow.Impl.Fair.RationalPair
import BlockFlow.Impl.Fair.CMGProvider
import BlockFlow.Impl.CMGGame.RationalFairData

/-!
# Transferring the public fair callback

The concrete auxiliary graph uses two routing schedules and an
explicit maximum forest. Transfer their final corrected flow to
the materialized callback vector, preserving the selected cut.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Impl.CMGGame
open BlockFlow.Gen.BinaryRounding

variable {k l u : ℕ}

-- Sketch: Translate the capacity vector by function extensionality.
-- The pair agrees on the successful mask and pointwise flow.
-- Read the materialized vector using the same finite indices.
theorem hierarchyFairCall_rat
    (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (rows : RowData (k + 3) (l + (k + (k + k))) u) (B r : ℕ)
    {a b : ℚ} {a' b' : ℝ} (ha : ScalarRep a a') (hb : ScalarRep b b') :
    FairCall.RatRep (hierarchyFairCall x rows B r a b) (hierarchyFairCall x rows B r a' b') := by
  intro c d hd
  have he : tableMap Rational.real c = d := funext hd
  change Rational.real a = a' at ha
  change Rational.real b = b' at hb
  subst d a' b'
  unfold hierarchyFairCall fairReplyM
  refine RatLink.bind (Rational.hierarchyPair x rows B r c (Fin.natAdd k 1)
    (Fin.natAdd k 2) a b) ?_
  intro y w hw
  subst w
  cases y with
  | none => exact RatLink.pure trivial
  | some p =>
    rcases p with ⟨S, f⟩
    refine RatLink.pure ?_
    change FairData.RatRep (fairDataPlan S f).value
      (fairDataPlan S (tableMap Rational.real f)).value
    refine ⟨rfl, ?_⟩
    change IndexedRep ScalarRep (fairDataPlan S f).value.f
      (fairDataPlan S (tableMap Rational.real f)).value.f
    rw [(fairDataPlan_value S f).2, (fairDataPlan_value S _).2]
    exact fun _ => rfl

end BlockFlow.Impl.Fair

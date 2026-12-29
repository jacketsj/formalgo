import BlockFlow.Impl.CMGSelector.Scan

/-!
# Scalar prices of the individual selector transitions

D12. Bounds hold for every opaque input and all sequences of service
replies. Branching can only remove calls from the worst-case transition.
List cons operations are structural and carry no scalar fee.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec

variable {V : Type} {n : ℕ} (d p : Fin n → V)

-- Sketch: Two additions and a multiplication accumulate mass and moment.
theorem momentStep_within (acc : V × V) (v : Fin n) (hCost : ℕ) :
    (momentStep d p acc v).Within (opFee hCost) 3 :=
  fun _ _ _ => Nat.le_refl _

-- Sketch: Five requests precede the branch. At most one additional
-- addition updates the negative energy.
theorem energyStep_within (μ zero : V) (acc : V × V) (v : Fin n) (hCost : ℕ) :
    (energyStep d p μ zero acc v).Within (opFee hCost) 6 := by
  intro q sq w Q sign
  cases sign
  · exact fun _ => Nat.le_refl _
  · exact Nat.le_succ _

-- Sketch: One centering subtraction, with at most one reflection.
theorem centered_within (μ zero : V) (reflect : Bool) (v : Fin n) (hCost : ℕ) :
    (centered p μ zero reflect v).Within (opFee hCost) 2 := by
  cases reflect
  · exact fun _ => Nat.le_succ _
  · exact fun _ _ => Nat.le_refl _

-- Sketch: Centering costs two requests. A square and two comparisons
-- are followed by at most one addition of the selected vertex's weight.
theorem nearStep_within (μ zero radius : V) (reflect : Bool)
    (acc : V × List (Fin n)) (v : Fin n) (hCost : ℕ) :
    (nearStep d p μ zero radius reflect acc v).Within (opFee hCost) 6 := by
  unfold nearStep
  refine (centered_within p μ zero reflect v hCost).bind (m := 4) ?_
  intro q sq sign small
  cases sign <;> cases small
  · exact Nat.le_succ _
  all_goals exact fun _ => Nat.le_refl _

-- Sketch: Two centering operations, one square and two comparisons.
theorem farStep_within (μ zero threshold : V) (reflect : Bool) (acc : List (Fin n))
    (v : Fin n) (hCost : ℕ) :
    (farStep p μ zero threshold reflect acc v).Within (opFee hCost) 5 := by
  unfold farStep
  exact (centered_within p μ zero reflect v hCost).bind (m := 3)
    (fun _ _ _ _ => Nat.le_refl _)

-- Sketch: Center and compare to zero.
theorem signStep_within (μ zero : V) (reflect : Bool) (acc : CutLists n)
    (v : Fin n) (hCost : ℕ) :
    (signStep p μ zero reflect acc v).Within (opFee hCost) 3 := by
  unfold signStep
  exact (centered_within p μ zero reflect v hCost).bind (m := 1)
    (fun _ _ => Nat.le_refl _)

end BlockFlow.Impl.CMGSelector

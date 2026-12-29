import BlockFlow.Impl.CMGSelector.Method
import BlockFlow.Impl.CMGSelector.ScanWork

/-!
# Scalar price of the whole RST selector

D12. Each input occurrence incurs three moment operations, at most
six energy operations, at most six near-threshold operations, and
at most five operations in the chosen final branch. The thirteen
remaining scalar questions include constants and branch comparisons.
The bound holds on arbitrary lists and arbitrary shape-level replies.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec

variable {V : Type} {n : ℕ} (d p : Fin n → V)

-- Sketch: Four scalar questions prepare the radius. Traverse the actual
-- active list for the near set, test its mass, and price either final branch.
theorem thresholdPhase_within (xs : List (Fin n)) (S Q neg μ zero two nine nineQuarter : V)
    (hCost : ℕ) :
    (thresholdPhase d p xs S Q neg μ zero two nine nineQuarter).Within (opFee hCost)
      (11 * xs.length + 7) := by
  have hnear (radius : V) (reflect : Bool) :
      (xs.foldlM (nearStep d p μ zero radius reflect) (zero, [])).Within (opFee hCost)
        (xs.length * 6) := by
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul] using
      Method.Within.foldlM (fun _ => 6) (fun a v => nearStep_within d p μ zero radius reflect a v hCost)
        (zero, []) xs
  have hfar (threshold : V) (reflect : Bool) :
      (xs.foldlM (farStep p μ zero threshold reflect) []).Within (opFee hCost)
        (xs.length * 5) := by
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul] using
      Method.Within.foldlM (fun _ => 5) (fun a v => farStep_within p μ zero threshold reflect a v hCost)
        [] xs
  have hsign (reflect : Bool) :
      (xs.foldlM (signStep p μ zero reflect) ⟨[], []⟩).Within (opFee hCost)
        (xs.length * 3) := by
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul] using
      Method.Within.foldlM (fun _ => 3) (fun a v => signStep_within p μ zero reflect a v hCost)
        ⟨[], []⟩ xs
  refine Method.Within.mono (n := 1 + (1 + (1 + (1 + (xs.length * 6 +
    (1 + (1 + (1 + xs.length * 5)))))))) ?_ (by omega)
  unfold thresholdPhase
  refine (Method.within_ask _ _).bind ?_
  intro halfQ
  refine (Method.within_ask _ _).bind ?_
  intro negEnough
  refine (Method.within_ask _ _).bind ?_
  intro den
  refine (Method.within_ask _ _).bind ?_
  intro radius
  refine (hnear radius (!negEnough)).bind ?_
  rintro ⟨nearMass, near⟩
  refine (Method.within_ask _ _).bind ?_
  intro halfS
  refine (Method.within_ask _ _).bind ?_
  intro hasHalf
  cases hasHalf
  · exact (hsign (!negEnough)).mono (by omega)
  · refine (Method.within_ask _ _).bind ?_
    intro threshold
    exact (hfar threshold (!negEnough)).bind (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: Four constants, three per-vertex moment operations, the mean
-- division, at most six per-vertex energy operations, and the zero check.
-- On the positive-energy branch apply the threshold-phase price.
theorem select_within (xs : List (Fin n)) (hCost : ℕ) :
    (select d p xs).Within (opFee hCost) (20 * xs.length + 13) := by
  have hm (zero : V) : (xs.foldlM (momentStep d p) (zero, zero)).Within (opFee hCost)
      (xs.length * 3) := by
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul] using
      Method.Within.foldlM (fun _ => 3) (fun a v => momentStep_within d p a v hCost) (zero, zero) xs
  have he (μ zero : V) : (xs.foldlM (energyStep d p μ zero) (zero, zero)).Within (opFee hCost)
      (xs.length * 6) := by
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul] using
      Method.Within.foldlM (fun _ => 6) (fun a v => energyStep_within d p μ zero a v hCost)
        (zero, zero) xs
  refine Method.Within.mono (n := 1 + (1 + (1 + (1 + (xs.length * 3 +
    (1 + (xs.length * 6 + (1 + (11 * xs.length + 7))))))))) ?_ (by omega)
  unfold select
  refine (Method.within_ask _ _).bind ?_
  intro zero
  refine (Method.within_ask _ _).bind ?_
  intro two
  refine (Method.within_ask _ _).bind ?_
  intro nine
  refine (Method.within_ask _ _).bind ?_
  intro nineQuarter
  refine (hm zero).bind ?_
  rintro ⟨S, moment⟩
  refine (Method.within_ask _ _).bind ?_
  intro μ
  refine (he μ zero).bind ?_
  rintro ⟨Q, neg⟩
  refine (Method.within_ask _ _).bind ?_
  intro zeroQ
  cases zeroQ
  · exact thresholdPhase_within d p xs S Q neg μ zero two nine nineQuarter hCost
  · exact Method.within_pure _ _

end BlockFlow.Impl.CMGSelector

import BlockFlow.Impl.CMGGame.RoundedWork

/-!
# Rounded game with charged comparison rounding

The original scalar meter extends by the exact public count of
rounded historical coordinates times the allowance of the supplied
round operation. Every reply path obeys the same bound.
-/
namespace BlockFlow.Impl.CMGGame
open Engine BlockFlow.Spec BlockFlow.Approx
variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

-- Sketch: The normalized replay bound includes two vertex passes
-- and six requests per record at each historical matching. Its
-- public per-list bound fits eight times m+2n. The scalar selector
-- and the other round components have their original fees.
theorem roundedRoundM_within_fee (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (round : V → Method (OpRet V) V) (p : Prepared V n) (call : FairCall V n m)
    (s : State V n m) (σ : Fin n → Bool) (hCost fairFee roundCost : ℕ)
    (hr : ∀ x, (round x).Within (opFee hCost) roundCost)
    (hcall : ∀ caps, (call caps).Within (opFee hCost) fairFee) :
    (roundedRoundM G c parent φ ε round p call s σ).Within (opFee hCost) (roundFee n m s.count fairFee + s.count*(n*roundCost)) := by
  unfold roundedRoundM roundedSelectM roundFee
  have hrep := Projection.normalizedReplayM_within round p.weights.padded s.replayHistory σ hCost roundCost hr
  have hsum : (s.replayHistory.map fun es => n * (roundCost+2) + es.length * 6).sum ≤
      s.count * ((m+2*n)*8) + s.count*(n*roundCost) := by
    rw [← s.replayHistory_length]
    calc
      _ ≤ (s.replayHistory.map fun _ => (m+2*n)*8+n*roundCost).sum := by
        apply List.sum_le_sum; intro es he
        have h := s.replayHistory_bounded es he
        rw [Nat.mul_add]
        omega
      _ = _ := by simp [List.sum_replicate,Nat.mul_add]
  have hselect : ∀ z, (CMGSelector.select p.weights.padded z
      (activeList p parent s.removedBit)).Within (opFee hCost) (20*n+13) := by
    intro z
    exact (CMGSelector.select_within p.weights.padded z _ hCost).mono (by
      have h := activeList_length p parent s.removedBit; omega)
  have hfirst := (hrep.mono (Nat.add_le_add_left hsum n)).bind hselect
  refine (hfirst.bind (m := (6+5*n) + (fairFee + CMGPrep.matchingFee n m)) ?_).mono (by omega)
  intro cut
  refine (roundCaps_within G c parent _ _ φ ε p.weights.actual hCost).bind ?_
  intro caps
  refine (hcall caps).bind ?_
  intro fair
  cases fair with
  | none => exact Method.within_pure _ _
  | some f =>
    exact ((CMGPrep.greedyMatchingM_within G φ f.f _ _ p.weights.actual hCost).mono
      (greedyMatchingFee_le n m)).bind (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: Keep the same fuel and count growth, adding the floor
-- requests for each historical coordinate.
-- Apply the rounded round's scalar bound for every unbalanced path.
theorem roundedRunM_within_fee (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
    (round : V → Method (OpRet V) V) (p : Prepared V n) (call : FairCall V n m)
    (T fuel : ℕ) (xs : List (Fin n → Bool)) (s : State V n m) (hcount : s.count + fuel ≤ T)
    (hCost fairFee roundCost : ℕ) (hr : ∀ x, (round x).Within (opFee hCost) roundCost)
    (hcall : ∀ caps, (call caps).Within (opFee hCost) fairFee) :
    (roundedRunM G c parent φ ε round p call fuel xs s).Within (opFee hCost)
      (fuel * (stepFee n m T fairFee + T*(n*roundCost))) := by
  induction fuel generalizing xs s with
  | zero => exact Method.within_pure _ _
  | succ fuel ih =>
    cases xs with
    | nil => exact Method.within_pure _ _
    | cons σ xs =>
      have hcount' : s.count ≤ T := by omega
      have hround := (roundedRoundM_within_fee G c parent φ ε round p call s σ hCost fairFee roundCost hr hcall).mono
        (Nat.add_le_add (roundFee_mono n m fairFee hcount') (Nat.mul_le_mul_right _ hcount'))
      have hnext := roundedRoundM_count G c parent φ ε round p call s σ
      unfold roundedRunM
      refine ((balancedM_within p s.removedBit hCost).bind
        (m := roundFee n m T fairFee + T*(n*roundCost) + fuel * (stepFee n m T fairFee + T*(n*roundCost))) ?_).mono ?_
      · intro bal
        cases bal with
        | true => exact Method.within_pure _ _
        | false =>
          refine hround.bind_ensures hnext ?_
          intro next hn
          cases next with
          | none => exact Method.within_pure _ _
          | some t =>
            apply ih xs t
            have ht := hn t (by simp)
            omega
      · unfold stepFee
        rw [Nat.succ_mul]
        omega

end BlockFlow.Impl.CMGGame

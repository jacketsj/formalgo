import BlockFlow.Impl.Repair.RoundedSplit
import BlockFlow.Impl.CMGGame.RoundedWork

/-!
# Rounded split scalar budget

The revised rounded replay and greedy matching fit the original
scalar game budget. The final balance and optional repair passes
retain their original price.
-/

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Impl.CMGGame

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

-- Sketch: Run the game with its unconditional fee, then pay for
-- one final comparison scan and, only if needed, the repair capacities
-- and repair provider.
theorem roundedSplitM_within (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V) (game repair : FairCall V n m) (tape : List (Fin n → Bool))
    (hCost gameFee repairFee : ℕ)
    (hround : ∀ x, (round x).Within (opFee hCost) 0)
    (hg : ∀ caps, (game caps).Within (opFee hCost) gameFee)
    (hr : ∀ caps, (repair caps).Within (opFee hCost) repairFee) :
    (roundedSplitM G c P parent φ ε T round game repair tape).Within (opFee hCost)
      (splitFee n m T gameFee repairFee) := by
  unfold roundedSplitM splitFee CMGGame.gameFee
  refine ((prepareWeights_within G c P parent T hCost).bind
    (m := T * stepFee n m T gameFee + ((n + 1) + ((2 * m + 4 * n + 8) + repairFee))) ?_).mono (by omega)
  intro p
  refine (roundedRunM_within G c parent φ ε round p game T T tape (State.initial V n m)
    (by simp [State.count, State.initial]) hCost gameFee hround hg).bind ?_
  intro out
  cases out with
  | none => exact Method.within_pure _ _
  | some s =>
    refine (balancedM_within p s.removedBit hCost).bind ?_
    intro bal
    cases bal with
    | true => exact Method.within_pure _ _
    | false =>
      exact (repairCaps_within G c parent s.removedBit φ ε p.weights.actual hCost).bind
        (fun caps => (hr caps).bind (m := 0) (fun _ => Method.within_pure _ _))


end BlockFlow.Impl.Repair

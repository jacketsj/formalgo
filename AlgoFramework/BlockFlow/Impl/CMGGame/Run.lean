import BlockFlow.Impl.CMGGame.RoundEval
import Engine.AllowancePost

/-!
# Bounded opaque game replay

Consume at most T signs, testing the prepared balance threshold
before each round. A failed provider reports none. On every other
path the history grows by one matching at each step, so the
remaining scalar budget is bounded by the remaining round allowance.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Approx

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)
variable (c : Fin m → V) (parent : Fin n → Bool) (φ ε : V)
variable (p : Prepared V n) (call : FairCall V n m)

/-- Replay a bounded sign tape. Both the tape length and the explicit
fuel bound total work, even for arbitrary scalar and fair replies. -/
def runM : ℕ → List (Fin n → Bool) → State V n m → Method (OpRet V) (Option (State V n m))
  | 0, _, s => pure (some s)
  | _ + 1, [], s => pure (some s)
  | fuel + 1, σ :: xs, s => do
    let bal ← balancedM p s.removedBit
    if bal then pure (some s)
    else
      let next ← roundM G c parent φ ε p call s σ
      match next with
      | none => pure none
      | some t => runM fuel xs t

-- Sketch: More previous matching lists only enlarge the replay charge.
theorem roundFee_mono (n m fairFee : ℕ) {j T : ℕ} (h : j ≤ T) :
    roundFee n m j fairFee ≤ roundFee n m T fairFee := by
  unfold roundFee
  gcongr

/-- One balance check followed by the uniform per-round scalar allowance. -/
def stepFee (n m T fairFee : ℕ) : ℕ := (n + 1) + roundFee n m T fairFee

-- Sketch: Each consumed sign costs no more than one balance test plus
-- the common round allowance. The all-reply count postcondition ensures
-- that the successful adaptive continuation has the decremented budget.
theorem runM_within (T fuel : ℕ) (xs : List (Fin n → Bool)) (s : State V n m)
    (hcount : s.count + fuel ≤ T) (hCost fairFee : ℕ)
    (hcall : ∀ caps, (call caps).Within (opFee hCost) fairFee) :
    (runM G c parent φ ε p call fuel xs s).Within (opFee hCost)
      (fuel * stepFee n m T fairFee) := by
  induction fuel generalizing xs s with
  | zero => exact Method.within_pure _ _
  | succ fuel ih =>
    cases xs with
    | nil => exact Method.within_pure _ _
    | cons σ xs =>
      have hcount' : s.count ≤ T := by omega
      have hround := (roundM_within G c parent φ ε p call s σ hCost fairFee hcall).mono
        (roundFee_mono n m fairFee hcount')
      have hnext := roundM_count G c parent φ ε p call s σ
      unfold runM
      refine ((balancedM_within p s.removedBit hCost).bind
        (m := roundFee n m T fairFee + fuel * stepFee n m T fairFee) ?_).mono ?_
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

import BlockFlow.Impl.Repair.RoundedSplit
import BlockFlow.Impl.Repair.RationalCaps
import BlockFlow.Impl.CMGGame.RationalRound

/-!
# Rational rounded split

The rounded game maintains related sparse histories and identical
removal masks. On returning, the exact balance test agrees and the
optional repair receives related capacities. Its cut mask is the
same, so the returned compact split data are equal.
-/

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Impl.CMGGame

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: Exact prepared tables, rounded game and balance give
-- equal control decisions. A repair receives related capacities
-- and returns the same clipped cut bits.
theorem roundedSplitM_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (P : Fin n → ℕ) (parent : Fin n → Bool) {φ φ' ε ε' : _}
    (hφ : ScalarRep φ φ') (hε : ScalarRep ε ε') (T : ℕ)
    (r : ℚ → Method (OpRet ℚ) ℚ) (s : ℝ → Method (OpRet ℝ) ℝ)
    (hr : ∀ a b, ScalarRep a b → RatLink ScalarRep (r a) (s b))
    {game repair : FairCall ℚ n m} {game' repair' : FairCall ℝ n m}
    (hg : FairCall.RatRep game game') (hrepair : FairCall.RatRep repair repair')
    (tape : List (Fin n → Bool)) : RatLink Eq
      (roundedSplitM G c P parent φ ε T r game repair tape)
      (roundedSplitM G d P parent φ' ε' T s game' repair' tape) := by
  unfold roundedSplitM
  refine (prepareWeights_rat G hc P parent T).bind fun p q hp => ?_
  refine (roundedRunM_rat G hc parent hφ hε hp r s hr hg T tape State.initial_rat).bind fun a b hab => ?_
  cases a with
  | none =>
    cases b
    · exact RatLink.pure rfl
    · exact False.elim hab
  | some a =>
    cases b with
    | none => exact False.elim hab
    | some b =>
      have hstate : State.RatRep a b := hab
      simp only [← hstate.bits]
      refine (balancedM_rat hp _).bind_eq fun (bal : Bool) => ?_
      cases bal with
      | true => exact RatLink.pure (by rw [hstate.removed])
      | false =>
        refine (repairCaps_rat G hc parent a.removedBit hφ hε hp.weights.actual).bind fun u v huv => ?_
        refine (hrepair u v huv).bind fun f g hfg => ?_
        apply RatLink.pure
        cases f <;> cases g
        · rfl
        · exact False.elim hfg
        · exact False.elim hfg
        · have hf : FairData.RatRep _ _ := hfg
          simp only [Option.map_some, Option.some.injEq, repaired, hstate.bits, hf.blocked]

end BlockFlow.Impl.Repair

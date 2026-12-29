import BlockFlow.Impl.CMGGame.RationalState
import BlockFlow.Impl.CMGGame.RationalCaps
import BlockFlow.Impl.CMGPrep.RationalGreedy
import BlockFlow.Impl.CMGSelector.RationalSelect
import BlockFlow.Impl.CMGGame.RoundedRun

/-!
# Rational rounded game transition

Both represented rounds read the same active and removal bits.
The normalized projection and exact scalar selector give identical
cut lists. The fair providers receive corresponding capacity vectors,
and their related replies yield related greedy matching records.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Impl.Shortcut

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: The represented replay histories and degree weights
-- satisfy the rational normalized-replay theorem. The scalar selector
-- receives related coordinates on the same active list.
theorem roundedSelectM_rat {p : Prepared ℚ n} {q : Prepared ℝ n} (hp : Prepared.RatRep p q)
    {a : State ℚ n m} {b : State ℝ n m} (hs : State.RatRep a b)
    (r : ℚ → Method (OpRet ℚ) ℚ) (s : ℝ → Method (OpRet ℝ) ℝ)
    (hr : ∀ a b, ScalarRep a b → RatLink ScalarRep (r a) (s b))
    (σ : Fin n → Bool) (active : List (Fin n)) : RatLink Eq
      (roundedSelectM r p a σ active) (roundedSelectM s q b σ active) := by
  unfold roundedSelectM
  exact (Projection.normalizedReplayM_rat r s hr hp.weights.padded hs.replay σ).bind
    fun x y h => CMGSelector.select_rat hp.weights.padded h active

-- Sketch: Equal active-list and cut masks give related auxiliary
-- capacities. The related fair replies share the block mask and
-- feed the greedy matching. Append these related bounded records.
theorem roundedRoundM_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (parent : Fin n → Bool) {φ φ' ε ε' : _} (hφ : ScalarRep φ φ') (hε : ScalarRep ε ε')
    {p : Prepared ℚ n} {q : Prepared ℝ n} (hp : Prepared.RatRep p q)
    (r : ℚ → Method (OpRet ℚ) ℚ) (s : ℝ → Method (OpRet ℝ) ℝ)
    (hr : ∀ a b, ScalarRep a b → RatLink ScalarRep (r a) (s b))
    {call : FairCall ℚ n m} {call' : FairCall ℝ n m} (hcall : FairCall.RatRep call call')
    {a : State ℚ n m} {b : State ℝ n m} (hs : State.RatRep a b) (σ : Fin n → Bool) :
    RatLink (OptionRep State.RatRep) (roundedRoundM G c parent φ ε r p call a σ)
      (roundedRoundM G d parent φ' ε' s q call' b σ) := by
  unfold roundedRoundM
  have hbit : activeBit p parent a.removedBit = activeBit q parent b.removedBit := by rw [hs.bits, hp.active]
  have hlist : activeList p parent a.removedBit = activeList q parent b.removedBit := by simp [activeList, hbit]
  rw [← hlist]
  refine (roundedSelectM_rat hp hs r s hr σ _).bind_eq fun cut => ?_
  simp only [← hbit]
  refine (roundCaps_rat G hc parent _ _ hφ hε hp.weights.actual).bind fun x y hxy => ?_
  refine (hcall x y hxy).bind fun f g hfg => ?_
  cases f with
  | none =>
    cases g
    · exact RatLink.pure trivial
    · exact False.elim hfg
  | some f =>
    cases g with
    | none => exact False.elim hfg
    | some g =>
      have hf : FairData.RatRep f g := hfg
      simp only [← hf.blocked parent]
      refine (CMGPrep.greedyMatchingM_rat G hφ hf.flow _ _ hp.weights.actual).bind fun m m' hm => ?_
      change m.map DecompositionReply.toReal = m' at hm
      subst m'
      apply RatLink.pure
      cases m with
      | none => exact trivial
      | some m => exact hs.advance (f.blocked parent) m

-- Sketch: The count fuel and sign tape are shared. The related
-- balance test makes the same stop decision, otherwise one linked
-- round supplies the next related state for the remaining fuel.
theorem roundedRunM_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (parent : Fin n → Bool) {φ φ' ε ε' : _} (hφ : ScalarRep φ φ') (hε : ScalarRep ε ε')
    {p : Prepared ℚ n} {q : Prepared ℝ n} (hp : Prepared.RatRep p q)
    (r : ℚ → Method (OpRet ℚ) ℚ) (s : ℝ → Method (OpRet ℝ) ℝ)
    (hr : ∀ a b, ScalarRep a b → RatLink ScalarRep (r a) (s b))
    {call : FairCall ℚ n m} {call' : FairCall ℝ n m} (hcall : FairCall.RatRep call call')
    (fuel : ℕ) (xs : List (Fin n → Bool)) {a : State ℚ n m} {b : State ℝ n m} (hs : State.RatRep a b) :
    RatLink (OptionRep State.RatRep)
      (roundedRunM G c parent φ ε r p call fuel xs a)
      (roundedRunM G d parent φ' ε' s q call' fuel xs b) := by
  induction fuel generalizing xs a b with
  | zero => exact RatLink.pure hs
  | succ fuel ih =>
    cases xs with
    | nil => exact RatLink.pure hs
    | cons σ xs =>
      simp only [roundedRunM, ← hs.bits]
      refine (balancedM_rat hp _).bind_eq fun (bal : Bool) => ?_
      cases bal with
      | true => exact RatLink.pure hs
      | false =>
        refine (roundedRoundM_rat G hc parent hφ hε hp r s hr hcall hs σ).bind fun a b hab => ?_
        cases a <;> cases b
        · exact RatLink.pure trivial
        · exact False.elim hab
        · exact False.elim hab
        · exact ih xs hab

end BlockFlow.Impl.CMGGame

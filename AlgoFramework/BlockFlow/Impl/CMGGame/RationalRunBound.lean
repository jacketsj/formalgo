import BlockFlow.Impl.CMGGame.RationalRoundBound
import BlockFlow.Impl.CMGGame.RoundedRun

/-!
# Width invariant of the bounded game loop

All rounds on the same node share their capacity grid, fair
output grid, matching grid and public projection grid. The
retained history's count and record-width bound are preserved
on every successful intermediate round, independently of its
randomized quality.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Impl.CMGPrep

variable {n m : ℕ}

-- Sketch: An exact rational evaluation follows one path of the
-- original opaque method, so every all-reply postcondition holds.
theorem ratPost_of_ensures {A : Type} {p : Method (OpRet ℚ) A} {P : A → Prop}
    (h : p.Ensures P) : RatPost p P := by
  induction p with
  | done a => exact RatPost.pure h
  | call q k ih =>
    intro a ha
    change (replyRat q >>= fun x => evalRat (k x)) = some a at ha
    obtain ⟨x,hx,hk⟩ := Option.bind_eq_some_iff.mp ha
    exact ih x (h x) a hk

/-- Uniform arithmetic width of balance tests and rounded rounds. -/
def GameWidth.runBits (w : GameWidth) (n m : ℕ) (φ ε : ℚ) : ℕ :=
  preparedBits w.capGrid n m w.capMass w.rounds + w.roundBits n m φ ε

-- Sketch: On every unbalanced round use the checked local
-- trace and advance the record invariant and count. When the
-- loop stops, it returns its existing checked history.
theorem roundedRun_bound (G : Digraph n m) (c : Fin m → ℚ) (parent : Fin n → Bool)
    (φ ε : ℚ) (p : Prepared ℚ n) (call : FairCall ℚ n m) (w : GameWidth)
    (hc : ∀ e, GridBound w.capGrid w.capMass (c e))
    (hφ : RatWidth w.parameterBits φ) (hε : RatWidth w.parameterBits ε)
    (hp : p.Bound w.capGrid w.capMass m w.rounds)
    (hcall : call.Bound (auxGrid w.capGrid φ ε)
      (auxMass w.parameterBits w.capMass (w.weights m)) w.fair)
    (hD : 0 < w.capGrid) (hF : 0 < w.projectionGrid) (hfair : 0 < w.fair.grid)
    (fuel : ℕ) (xs : List (Fin n → Bool)) (s : State ℚ n m)
    (hs : s.Bound (w.recordGrid φ) (w.recordMass m)) (hcount : s.count + fuel ≤ w.rounds) :
    WidthBounded (w.runBits n m φ ε)
      (roundedRunM G c parent φ ε (fun a => pure (gridFloorRat w.projectionGrid a)) p call fuel xs s)
      (fun out => ∀ t, out = some t → t.Bound (w.recordGrid φ) (w.recordMass m)) := by
  induction fuel generalizing xs s with
  | zero =>
    exact RatBounded.pure (by intro t ht; cases Option.some.inj ht; exact hs)
  | succ fuel ih =>
    cases xs with
    | nil => exact RatBounded.pure (by intro t ht; cases Option.some.inj ht; exact hs)
    | cons σ xs =>
      unfold roundedRunM
      have hb : WidthBounded (preparedBits w.capGrid n m w.capMass w.rounds)
          (balancedM p s.removedBit) (fun _ => True) :=
        ⟨balancedM_trace p s.removedBit hp hD,fun _ _ => trivial⟩
      refine (hb.widen (by unfold GameWidth.runBits; omega)).bind fun bal _ => ?_
      cases bal
      · have h := roundedRound_bound G c parent φ ε p call s σ w hc hφ hε hp hcall hs
          (by omega) hD hF hfair
        have hcnt := ratPost_of_ensures (roundedRoundM_count G c parent φ ε
          (fun a => pure (gridFloorRat w.projectionGrid a)) p call s σ)
        have hround : WidthBounded (w.roundBits n m φ ε)
            (roundedRoundM G c parent φ ε
              (fun a => pure (gridFloorRat w.projectionGrid a)) p call s σ)
            (fun out => (∀ t, out = some t → t.Bound (w.recordGrid φ) (w.recordMass m)) ∧
              (∀ t ∈ out, t.count = s.count+1)) :=
          ⟨h.1,fun out he => ⟨h.2 out he,hcnt out he⟩⟩
        refine (hround.widen (by unfold GameWidth.runBits; omega)).bind fun out hout => ?_
        cases out with
        | none => exact RatBounded.pure (by simp)
        | some t =>
          have ht := hout.2 t (by simp)
          exact ih xs t (hout.1 t rfl) (by omega)
      · exact RatBounded.pure (by intro t ht; cases Option.some.inj ht; exact hs)

end BlockFlow.Impl.CMGGame

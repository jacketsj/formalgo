import BlockFlow.Approx.Level.Result

/-!
# L10: split law from a cut-matching game and a repair cut

LRW §5.4 with D22. The services are total functions. Their
guarantees are needed only for parents satisfying Diamond and, in
the repair case, unbalanced outputs of a successful game. An error
in either service is charged to the split.
-/

namespace BlockFlow.Approx.Level

open Engine BlockFlow.Approx.Repair Finset
open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- The two adaptive calls at a node. The repair only returns a cut.
The witnessing fair flow need not be stored by the caller. -/
structure Service (n : ℕ) where
  play : Finset (Fin n) → PMF (Finset (Fin n))
  repair : Finset (Fin n) → Finset (Fin n) → PMF (Finset (Fin (n + 3)))

variable (p : Params G c) (s : Service n)

/-- Sufficient conditions on a game and repair service. -/
structure Reliable (gameRisk repairRisk : ℝ≥0∞) : Prop where
  game : ∀ A, Diamond G c p.top A (2 * p.depth * p.K) →
    Almost (s.play A) (CMGResult (p.game A)) gameRisk
  repair : ∀ A, Diamond G c p.top A (2 * p.depth * p.K) →
    ∀ R, CMGDeterministic (p.game A) R → ¬ (p.game A).balanced R →
      Almost (s.repair A R)
        (fun S => ∃ f, Setting G c p.top A R (p.game A).ε p.φ S f) repairRisk

/-- A balanced result already supplies the split. Otherwise use
a repair cut and keep its complement as a finished cluster. -/
noncomputable def splitLaw (A : Finset (Fin n)) : PMF (Split n) := by
  classical
  exact s.play A >>= fun R =>
    if (p.game A).balanced R then PMF.pure ⟨R, true⟩
    else (s.repair A R).map (fun S => ⟨R ∪ trimB A S, false⟩)

-- Sketch: Condition on a good game. The balanced case is immediate.
-- The unbalanced case has all preconditions for the repair service.
theorem splitLaw_guarantee {δ ε : ℝ≥0∞} (h : Reliable p s δ ε) :
    SplitGuarantee p (splitLaw p s) (δ + ε) := by
  intro A ha
  apply (h.game A ha).bind
  intro R _ hr
  split
  next hb => exact Almost.pure_of (balanced_valid hr.1 hb) _
  next hb =>
    apply Almost.map
    refine (h.repair A ha R hr.1 hb).monoOn ?_
    rintro S _ ⟨f, hf⟩
    exact repaired_valid hr hb hf

/-- A mathematical choice of valid fair pairs. Repair is total on
cuts and is constrained only on reachable unbalanced results. -/
structure FairChoices where
  rounds : ∀ A, Diamond G c p.top A (2 * p.depth * p.K) → CMGFairOracle (p.game A)
  cut : Finset (Fin n) → Finset (Fin n) → Finset (Fin (n + 3))
  valid : ∀ A, Diamond G c p.top A (2 * p.depth * p.K) →
    ∀ R, CMGDeterministic (p.game A) R → ¬ (p.game A).balanced R →
      ∃ f, Setting G c p.top A R (p.game A).ε p.φ (cut A R) f

/-- Total extension of the game law off the precondition. This is
a mathematical model of admissible choices, with no Diamond test
required in an implementation that supplies total calls. -/
noncomputable def fairService (o : FairChoices p) : Service n := by
  classical
  exact {
    play := fun A => if h : Diamond G c p.top A (2 * p.depth * p.K) then
      cmgResultLaw (p.game A) (.ofFairOracle _ (o.rounds A h))
      else PMF.pure ∅
    repair := fun A R => PMF.pure (o.cut A R)
  }

-- Sketch: The common game budget dominates the budget on every
-- parent. Valid deterministic repair incurs no additional error.
theorem fairService_reliable (o : FairChoices p) :
    Reliable p (fairService p o) (ENNReal.ofReal p.δ) 0 where
  game A ha := by
    simp only [fairService, dif_pos ha]
    exact cmgResultLaw_almost _ _ p.δ_pos (p.game_budget A)
  repair A ha R hr hb := by
    apply Almost.pure_of
    exact o.valid A ha R hr hb

-- Sketch: Compose the game and repair service with disjoint clustering.
theorem fairLevel_almost (o : FairChoices p) :
    Almost (levelLaw p (splitLaw p (fairService p o)))
      (fun Q => Success G c p.top Q (max 1 (p.depth * p.mixCost))
        (max 1 (2 * p.depth * p.K))) (↑(p.depth * n) * ENNReal.ofReal p.δ) := by
  have h := splitLaw_guarantee _ _ (fairService_reliable p o)
  rw [add_zero] at h
  exact levelLaw_almost p _ h

end BlockFlow.Approx.Level

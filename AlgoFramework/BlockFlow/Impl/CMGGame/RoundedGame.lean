import BlockFlow.Impl.CMGGame.RoundedRun

/-!
# Represented rounded cut-matching result

The actual method follows the same public sign tape and stops at
balance or its existing fuel bound. The exact evaluation maps
into the rounded sparse process, whose grid choice preserves the
original failure allowance and deterministic D19 certificate.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Approx Finset
open scoped ENNReal

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Execute the represented game on a supplied sign tape, rounding
normalized replay coordinates with the supplied operation. -/
def roundedGameM (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool) (φ ε : V) (T : ℕ)
    (round : V → Method (OpRet V) V) (call : FairCall V n m) (tape : List (Fin n → Bool)) :
    Method (OpRet V) (Option (State V n m)) := do
  let p ← prepareWeights G c P parent T
  roundedRunM G c parent φ ε round p call T tape (State.initial V n m)

variable {G} {c : Fin m → ℝ} {C : CMGContext G c}

-- Sketch: Exact degree preparation gives the represented weights
-- and the rounded run simulation starts at the empty state.
theorem roundedGameM_eval (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A)) (round : ℝ → Method (OpRet ℝ) ℝ)
    (call : FairCall ℝ n m) (oracle : CMGFairOracle C) (hc : call.Refines C oracle)
    (tape : List (Fin n → Bool)) :
    ∃ u, evalExact (roundedGameM G c C.Ptop parent C.φ C.ε C.T round call tape) = some u ∧
      u.Rep ((cmgRoundedProcess (fun x => evalExact (round x)) C (CMGPrepared.make C)
        (cmgGreedyScalarReply C (CMGPrepared.make C) oracle)).run tape (CMGSparseState.initial C)) := by
  unfold roundedGameM
  rw [evalExact_bind]
  exact roundedRunM_eval round (prepareWeights_correct C parent hp) (CMGPrepared.make C)
    parent hp call oracle hc C.T tape (State.initial ℝ n m) (CMGSparseState.initial C)
    (State.initial_rep C) (by simp [State.count, State.initial])

-- Sketch: The public grid gives the original rounded-process
-- Almost theorem. Each exact represented output carries the same
-- removed set, and the provider's fair answers always succeed.
theorem roundedGame_almost (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A)) (round : ℝ → Method (OpRet ℝ) ℝ)
    (call : FairCall ℝ n m) (hc : call.Correct C) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hcap : ∀ e, c e ≤ (B : ℝ) + 1)
    (hT : cmgRoundBudget n (C.volume C.A) (1 / ((B : ℝ) + 1) ^ r) ≤ C.T)
    (hround : ∀ x, evalExact (round x) = gridFloorReal (cmgGrid B r C.T) x) :
    Almost ((cmgTape C).map (fun tape => evalExact
      (roundedGameM G c C.Ptop parent C.φ C.ε C.T round call tape)))
      (fun out => ∃ u, out = some u ∧ CMGResult C u.removedSet)
      (ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ r)) := by
  obtain ⟨oracle, horacle⟩ := FairCall.refines_of_correct hc
  have h := cmgRoundedGrid_almost C (CMGPrepared.make C) (cmgGreedyScalarReply C _ oracle) B r hn hm hcap hT
  have hfun : (fun x => evalExact (round x)) = gridFloorReal (cmgGrid B r C.T) := funext hround
  apply Almost.map
  refine h.monoOn ?_
  intro tape _ htape
  obtain ⟨u, he, hrep⟩ := roundedGameM_eval C parent hp round call oracle horacle tape
  refine ⟨u, he, ?_⟩
  rw [hrep.removedSet, hfun]
  exact htape

end BlockFlow.Impl.CMGGame

import BlockFlow.Impl.Repair.Split
import BlockFlow.Impl.CMGGame.RoundedGame

/-!
# Complete local split with rounded game

The final balance and repair computation use the same represented
weights and actual fair provider. Only the cut-matching run is
changed to its rounded replay; its established certificate has the
same shape, so the repair contract continues to apply.
-/

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Approx CMGGame Finset

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Execute a complete local split. Both fair providers close over
the same packed graph/family, with their own quality parameters. -/
def roundedSplitM (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V) (game repair : FairCall V n m) (tape : List (Fin n → Bool)) :
    Method (OpRet V) (Option (SplitData n)) := do
  let p ← prepareWeights G c P parent T
  let out ← roundedRunM G c parent φ ε round p game T tape (State.initial V n m)
  match out with
  | none => pure none
  | some s =>
    let bal ← balancedM p s.removedBit
    if bal then pure (some ⟨s.removed, true⟩)
    else
      let caps ← repairCaps G c parent s.removedBit φ ε p.weights.actual
      let reply ← repair caps
      pure (reply.map (fun f => repaired s f parent))


variable {G} {c : Fin m → ℝ} {C : CMGContext G c}

-- Sketch: Exact game execution represents the same sparse state.
-- The final balance test chooses the same branch. On an unbalanced
-- good state, the actual repair capacity method calls the guaranteed
-- provider and its materialized cut union matches the reference.
theorem roundedSplitM_eval (round : ℝ → Method (OpRet ℝ) ℝ) (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A))
    (game repair : FairCall ℝ n m) (oracle : CMGFairOracle C)
    (hg : game.Refines C oracle) (hr : Correct C repair) (tape : List (Fin n → Bool)) :
    let R := ((cmgRoundedProcess (fun x => evalExact (round x)) C (CMGPrepared.make C) (cmgGreedyScalarReply C _ oracle)).run tape (CMGSparseState.initial C)).removed
    CMGResult C R →
    ∃ d, evalExact (roundedSplitM G c C.Ptop parent C.φ C.ε C.T round game repair tape) = some d ∧ Certified C R d := by
  intro R hR
  let p := evalExact (prepareWeights G c C.Ptop parent C.T)
  have hprep : p.Rep C := prepareWeights_correct C parent hp
  let t := (cmgRoundedProcess (fun x => evalExact (round x)) C (CMGPrepared.make C) (cmgGreedyScalarReply C _ oracle)).run tape (CMGSparseState.initial C)
  obtain ⟨s, he, hs⟩ := roundedRunM_eval round hprep (CMGPrepared.make C) parent hp game oracle hg
    C.T tape (State.initial ℝ n m) (CMGSparseState.initial C) (State.initial_rep C)
    (by simp [State.count, State.initial])
  have hsv : s.Rep t := hs
  have hbal := balancedM_eval hprep R s.removedBit hsv.removed
  by_cases hb : C.balanced R
  · refine ⟨⟨s.removed, true⟩, ?_, Or.inl ⟨hb, rfl, hsv.removedSet⟩⟩
    unfold roundedSplitM
    rw [evalExact_bind]
    change evalExact (do let out ← roundedRunM G c parent C.φ C.ε round p game C.T tape (State.initial ℝ n m); _) = _
    simp only [evalExact_bind, he]
    erw [hbal]
    simp [hb, evalExact_pure]
  · obtain ⟨d, hd, hf⟩ := hr R hR.1 hb
    have hcap : evalExact (repairCaps G c parent s.removedBit C.φ C.ε p.weights.actual) = referenceCaps C R := by
      rw [hprep.actual]
      exact repairCaps_eval C R parent s.removedBit hp hsv.removed
    refine ⟨repaired s d parent, ?_, Or.inr ⟨hb, rfl, d.cutSet, d.f, hf,
      repaired_set hsv d parent hp⟩⟩
    unfold roundedSplitM
    rw [evalExact_bind]
    change evalExact (do let out ← roundedRunM G c parent C.φ C.ε round p game C.T tape (State.initial ℝ n m); _) = _
    simp only [evalExact_bind, he]
    erw [hbal]
    simp only [hb, decide_false, Bool.false_eq_true, if_false, evalExact_bind]
    erw [hcap, hd]
    rfl


end BlockFlow.Impl.Repair

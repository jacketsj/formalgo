import BlockFlow.Impl.Repair.Capacities

/-!
# Opaque game and repair split

A single prepared weight table drives the game, its final balance
test, and the optional repair. Balanced outputs keep both children
recursive. Otherwise the actual repair cut is added to the removed
mask and the right child is complete. The returned bit array uses
only compact vertex indices.
-/

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Approx CMGGame Finset

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Local split mask and recursion flag. -/
structure SplitData (n : ℕ) where
  mask : Vector Bool n
  recurRight : Bool

/-- Mathematical cut of a returned mask. -/
def SplitData.set (s : SplitData n) : Finset (Fin n) :=
  univ.filter fun v => s.mask[v.val] = true

/-- Merge the removed and trimmed repair masks in one local traversal. -/
def repaired (s : State V n m) (f : FairData V n m) (parent : Fin n → Bool) : SplitData n :=
  ⟨Vector.ofFn (fun v => s.removedBit v || f.blocked parent v), false⟩

/-- Execute a complete local split. Both fair providers close over
the same packed graph/family, with their own quality parameters. -/
def splitM (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (game repair : FairCall V n m) (tape : List (Fin n → Bool)) :
    Method (OpRet V) (Option (SplitData n)) := do
  let p ← prepareWeights G c P parent T
  let out ← runM G c parent φ ε p game T tape (State.initial V n m)
  match out with
  | none => pure none
  | some s =>
    let bal ← balancedM p s.removedBit
    if bal then pure (some ⟨s.removed, true⟩)
    else
      let caps ← repairCaps G c parent s.removedBit φ ε p.weights.actual
      let reply ← repair caps
      pure (reply.map (fun f => repaired s f parent))

/-- Scalar split allowance includes one game and at most one repair. -/
def splitFee (n m T gameFee repairFee : ℕ) : ℕ :=
  CMGGame.gameFee n m T gameFee + ((n + 1) + ((2 * m + 4 * n + 8) + repairFee))

-- Sketch: Run the game with its unconditional fee, then pay for
-- one final comparison scan and, only if needed, the repair capacities
-- and repair provider.
theorem splitM_within (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (game repair : FairCall V n m) (tape : List (Fin n → Bool))
    (hCost gameFee repairFee : ℕ)
    (hg : ∀ caps, (game caps).Within (opFee hCost) gameFee)
    (hr : ∀ caps, (repair caps).Within (opFee hCost) repairFee) :
    (splitM G c P parent φ ε T game repair tape).Within (opFee hCost)
      (splitFee n m T gameFee repairFee) := by
  unfold splitM splitFee CMGGame.gameFee
  refine ((prepareWeights_within G c P parent T hCost).bind
    (m := T * stepFee n m T gameFee + ((n + 1) + ((2 * m + 4 * n + 8) + repairFee))) ?_).mono (by omega)
  intro p
  refine (runM_within G c parent φ ε p game T T tape (State.initial V n m)
    (by simp [State.count, State.initial]) hCost gameFee hg).bind ?_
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

variable {G} {c : Fin m → ℝ} {C : CMGContext G c}

/-- Exact repair provider obligation on successful unbalanced game
outputs, at the actual auxiliary repair capacity input. -/
def Correct (C : CMGContext G c) (call : FairCall ℝ n m) : Prop :=
  ∀ R, CMGDeterministic C R → ¬ C.balanced R →
    ∃ d, evalExact (call (referenceCaps C R)) = some d ∧
      Approx.Repair.Setting G c C.Ptop C.A R C.ε C.φ d.cutSet d.f

/-- Mathematical alternative corresponding to the local split result. -/
def Certified (C : CMGContext G c) (R : Finset (Fin n)) (d : SplitData n) : Prop :=
  (C.balanced R ∧ d.recurRight = true ∧ d.set = R) ∨
    (¬ C.balanced R ∧ d.recurRight = false ∧
      ∃ S f, Approx.Repair.Setting G c C.Ptop C.A R C.ε C.φ S f ∧
        d.set = R ∪ trimB C.A S)

-- Sketch: Union of the old removal bits and the clipped returned
-- auxiliary bits is exactly the repaired mathematical set.
theorem repaired_set {s : State ℝ n m} {t : CMGSparseState C} (hs : s.Rep t)
    (d : FairData ℝ n m) (parent : Fin n → Bool) (hp : ∀ v, parent v = decide (v ∈ C.A)) :
    (repaired s d parent).set = t.removed ∪ trimB C.A d.cutSet := by
  ext v
  simp only [repaired, SplitData.set, mem_filter, mem_univ, true_and, Vector.getElem_ofFn,
    Fin.eta, hs.removed, Bool.or_eq_true, decide_eq_true_eq, mem_union]
  simp [FairData.blocked, hp, FairData.cutSet, trimB]

-- Sketch: Exact game execution represents the same sparse state.
-- The final balance test chooses the same branch. On an unbalanced
-- good state, the actual repair capacity method calls the guaranteed
-- provider and its materialized cut union matches the reference.
theorem splitM_eval (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A))
    (game repair : FairCall ℝ n m) (oracle : CMGFairOracle C)
    (hg : game.Refines C oracle) (hr : Correct C repair) (tape : List (Fin n → Bool)) :
    let R := ((cmgSparseProcess C (CMGPrepared.make C) oracle).run tape (CMGSparseState.initial C)).removed
    CMGResult C R →
    ∃ d, evalExact (splitM G c C.Ptop parent C.φ C.ε C.T game repair tape) = some d ∧ Certified C R d := by
  intro R hR
  let p := evalExact (prepareWeights G c C.Ptop parent C.T)
  have hprep : p.Rep C := prepareWeights_correct C parent hp
  let t := (cmgSparseProcess C (CMGPrepared.make C) oracle).run tape (CMGSparseState.initial C)
  obtain ⟨s, he, hs⟩ := runM_eval hprep (CMGPrepared.make C) parent hp game oracle hg
    C.T tape (State.initial ℝ n m) (CMGSparseState.initial C) (State.initial_rep C)
    (by simp [State.count, State.initial])
  have hsv : s.Rep t := hs
  have hbal := balancedM_eval hprep R s.removedBit hsv.removed
  by_cases hb : C.balanced R
  · refine ⟨⟨s.removed, true⟩, ?_, Or.inl ⟨hb, rfl, hsv.removedSet⟩⟩
    unfold splitM
    rw [evalExact_bind]
    change evalExact (do let out ← runM G c parent C.φ C.ε p game C.T tape (State.initial ℝ n m); _) = _
    simp only [evalExact_bind, he]
    erw [hbal]
    simp [hb, evalExact_pure]
  · obtain ⟨d, hd, hf⟩ := hr R hR.1 hb
    have hcap : evalExact (repairCaps G c parent s.removedBit C.φ C.ε p.weights.actual) = referenceCaps C R := by
      rw [hprep.actual]
      exact repairCaps_eval C R parent s.removedBit hp hsv.removed
    refine ⟨repaired s d parent, ?_, Or.inr ⟨hb, rfl, d.cutSet, d.f, hf,
      repaired_set hsv d parent hp⟩⟩
    unfold splitM
    rw [evalExact_bind]
    change evalExact (do let out ← runM G c parent C.φ C.ε p game C.T tape (State.initial ℝ n m); _) = _
    simp only [evalExact_bind, he]
    erw [hbal]
    simp only [hb, decide_false, Bool.false_eq_true, if_false, evalExact_bind]
    erw [hcap, hd]
    rfl

end BlockFlow.Impl.Repair

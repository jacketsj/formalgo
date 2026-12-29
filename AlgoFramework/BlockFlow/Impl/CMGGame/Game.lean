import BlockFlow.Impl.CMGGame.RunEval

/-!
# Complete opaque scalar cut-matching game

Prepare the weights and threshold, then execute the bounded sparse
round process. A correct exact-linked fair provider determines the
reference oracle. The returned cut distribution satisfies the
existing L9 deterministic/certificate and probabilistic mixing
theorem. The scalar fee is unconditional on the sign tape and
service replies, given the supplied provider allowance.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Approx Finset
open scoped ENNReal

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Execute the game on a supplied sign tape. -/
def gameM (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool) (φ ε : V) (T : ℕ)
    (call : FairCall V n m) (tape : List (Fin n → Bool)) :
    Method (OpRet V) (Option (State V n m)) := do
  let p ← prepareWeights G c P parent T
  runM G c parent φ ε p call T tape (State.initial V n m)

/-- Scalar allowance of the game, with separately supplied per-call fee. -/
def gameFee (n m T fairFee : ℕ) : ℕ :=
  (2 * m + 3 * n + 6) + T * stepFee n m T fairFee

-- Sketch: One weight/threshold preparation and at most T rounds with
-- the common per-round budget cover every reply and sign tape.
theorem gameM_within (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool) (φ ε : V) (T : ℕ)
    (call : FairCall V n m) (tape : List (Fin n → Bool)) (hCost fairFee : ℕ)
    (hcall : ∀ caps, (call caps).Within (opFee hCost) fairFee) :
    (gameM G c P parent φ ε T call tape).Within (opFee hCost) (gameFee n m T fairFee) := by
  unfold gameM gameFee
  refine (prepareWeights_within G c P parent T hCost).bind ?_
  intro p
  exact runM_within G c parent φ ε p call T T tape (State.initial V n m)
    (by simp [State.count, State.initial]) hCost fairFee hcall

/-- The final removal bit array as a mathematical set. -/
def State.removedSet (s : State V n m) : Finset (Fin n) :=
  univ.filter fun v => s.removedBit v = true

variable {G} {c : Fin m → ℝ} {C : CMGContext G c}

-- Sketch: The set represented by the final indexed bits is the
-- removed set carried by the sparse mathematical state.
theorem State.Rep.removedSet {s : State ℝ n m} {t : CMGSparseState C} (h : s.Rep t) :
    s.removedSet = t.removed := by
  ext v
  simp [State.removedSet, h.removed]

-- Sketch: Exact preparation provides the represented reference
-- weights. Apply the tape-wide simulation starting from empty state.
theorem gameM_eval (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A))
    (call : FairCall ℝ n m) (oracle : CMGFairOracle C) (hc : call.Refines C oracle)
    (tape : List (Fin n → Bool)) :
    ∃ u, evalExact (gameM G c C.Ptop parent C.φ C.ε C.T call tape) = some u ∧
      u.Rep ((cmgSparseProcess C (CMGPrepared.make C) oracle).run tape (CMGSparseState.initial C)) := by
  unfold gameM
  rw [evalExact_bind]
  exact runM_eval (prepareWeights_correct C parent hp) (CMGPrepared.make C)
    parent hp call oracle hc C.T tape (State.initial ℝ n m) (CMGSparseState.initial C)
    (State.initial_rep C) (by simp [State.count, State.initial])

/-- Exact-linked law of the actual opaque game. An optional output
records possible subroutine failure; under its contract no such
outcome occurs. -/
noncomputable def gameLaw (C : CMGContext G c) (parent : Fin n → Bool) (call : FairCall ℝ n m) :
    PMF (Option (Finset (Fin n))) :=
  (cmgTape C).map (fun tape => (evalExact
    (gameM G c C.Ptop parent C.φ C.ε C.T call tape)).map State.removedSet)

-- Sketch: The two output functions agree on every sign tape. The
-- reference law is simply wrapped in a successful option.
theorem gameLaw_eq (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A))
    (call : FairCall ℝ n m) (oracle : CMGFairOracle C) (hc : call.Refines C oracle) :
    gameLaw C parent call = (cmgSparseResultLaw C (CMGPrepared.make C) oracle).map some := by
  unfold gameLaw cmgSparseResultLaw
  rw [PMF.map_comp]
  congr 1
  funext tape
  obtain ⟨u, he, hr⟩ := gameM_eval C parent hp call oracle hc tape
  rw [he]
  exact congrArg some hr.removedSet

-- Sketch: Obtain the reference oracle from the actual exact fair
-- provider and transfer the existing sparse game failure theorem
-- through the successful-option embedding.
theorem gameLaw_almost (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A))
    (call : FairCall ℝ n m) (hc : call.Correct C)
    {δ : ℝ} (hδ : 0 < δ) (hT : cmgRoundBudget n (C.volume C.A) δ ≤ C.T) :
    Almost (gameLaw C parent call) (fun out => ∃ R, out = some R ∧ CMGResult C R)
      (ENNReal.ofReal δ) := by
  obtain ⟨oracle, horacle⟩ := FairCall.refines_of_correct hc
  rw [gameLaw_eq C parent hp call oracle horacle]
  apply Almost.map
  refine (cmgSparseResultLaw_almost C (CMGPrepared.make C) oracle hδ hT).monoOn ?_
  intro R _ hR
  exact ⟨R, rfl, hR⟩

end BlockFlow.Impl.CMGGame

import BlockFlow.Impl.CMGGame.FairContract

/-!
# Exact linkage of one sparse game round

The projection selector, materialized capacities and matching
decomposition have separate exact-evaluation theorems. Compose them
with the actual fair provider. The computed successor observes the
same sparse mathematical state as the reference round, including
the executed matching records and removal bits.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Approx Finset
open BlockFlow.Impl.Shortcut

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}

-- Sketch: Evaluate replay and the selector using the represented
-- active list and record history. Its right set is the reference
-- scalar cut player's right set on the same projected sign vector.
theorem selectedCut_eq {p : Prepared ℝ n} (hp : p.Rep C)
    {s : State ℝ n m} {t : CMGSparseState C} (hs : s.Rep t)
    (q : CMGPrepared C) (parent : Fin n → Bool) (hparent : ∀ v, parent v = decide (v ∈ C.A))
    (σ : Fin n → Bool) :
    (evalExact (CMGSelector.replaySelect p.weights.padded s.replayHistory σ
      (activeList p parent s.removedBit))).toCut =
      q.cut t.removed (projectionReplay q.padded t.records σ) := by
  have hnonneg : ∀ v ∈ activeList p parent s.removedBit, 0 ≤ p.weights.padded v := by
    intro v _
    rw [hp.padded]
    exact zero_le_one.trans (C.padded_ge_one v)
  have hc := (link_exact_iff _ _).mp (CMGSelector.replaySelect_correct
    p.weights.padded s.replayHistory σ (activeList p parent s.removedBit)
    (activeList_nodup p parent s.removedBit) hnonneg)
  rw [activeList_eq hp t.removed parent s.removedBit hparent hs.removed, hs.records, hp.padded] at hc
  rw [hp.padded, hc, q.cut_eq, q.padded_eq, projectionReplay_correct]

-- Sketch: The active/right/blocked masks denote exactly the three
-- set operations defining the surviving left part of the matching.
theorem survivingLeft_eq (Ap Ar B : Finset (Fin n))
    (active right blocked : Fin n → Bool) (ha : ∀ v, active v = decide (v ∈ Ap))
    (hr : ∀ v, right v = decide (v ∈ Ar)) (hb : ∀ v, blocked v = decide (v ∈ B)) :
    ∀ v, survivingLeft active right blocked v = decide (v ∈ (Ap \ Ar) \ B) := by
  intro v
  simp [survivingLeft, ha, hr, hb, mem_sdiff]

-- Sketch: The reference scalar reply extracts the successful value of
-- the actual option-valued indexed computation.
theorem scalarReply_data (q : CMGPrepared C) (oracle : CMGFairOracle C)
    (R : Finset (Fin n)) (z : Fin n → ℝ) (hsub : R ⊆ C.A) (hb : ¬ C.balanced R) :
    let r := cmgScalarReply C q oracle R z hsub hb
    some r.data = cmgIndexedRecords G C.A (C.active R) (q.cut R z).right
      C.φ r.fair.S r.fair.f C.weight := by
  let r := cmgScalarReply C q oracle R z hsub hb
  rw [← q.active_eq R, ← q.weight_eq]
  exact Option.some_get _

-- Sketch: The exact selected cut agrees with the reference scalar
-- choice, so the actual terminal capacities query the same fair oracle.
-- The matching routine realizes the reference indexed option. Its
-- certified successful value advances both representations identically.
theorem roundM_eval {p : Prepared ℝ n} (hp : p.Rep C)
    {s : State ℝ n m} {t : CMGSparseState C} (hs : s.Rep t)
    (q : CMGPrepared C) (parent : Fin n → Bool) (hparent : ∀ v, parent v = decide (v ∈ C.A))
    (call : FairCall ℝ n m) (oracle : CMGFairOracle C) (hcall : call.Refines C oracle)
    (σ : Fin n → Bool) (hbal : ¬ C.balanced t.removed) :
    let z := projectionReplay q.padded t.records σ
    let reply := cmgScalarReply C q oracle t.removed z t.removed_sub hbal
    ∃ u, evalExact (roundM G c parent C.φ C.ε p call s σ) = some u ∧ u.Rep (t.advance reply) := by
  let R := t.removed
  let z := projectionReplay q.padded t.records σ
  let cut := q.cut R z
  let reply := cmgScalarReply C q oracle R z t.removed_sub hbal
  let selected := evalExact (CMGSelector.replaySelect p.weights.padded s.replayHistory σ
    (activeList p parent s.removedBit))
  have hsel : selected.toCut = cut := selectedCut_eq hp hs q parent hparent σ
  have hright : selected.right.toFinset = cut.right := congrArg RSTCut.right hsel
  let active := activeBit p parent s.removedBit
  let right := listBits selected.right
  have ha : ∀ v, active v = decide (v ∈ C.active R) :=
    activeBit_eq hp R parent s.removedBit hparent hs.removed
  have hr : ∀ v, right v = decide (v ∈ cut.right) := by
    intro v
    change listBits selected.right v = _
    rw [listBits_eq, hright]
  have hc : evalExact (roundCaps G c parent active right C.φ C.ε p.weights.actual) =
      referenceCaps C R cut.right := by
    rw [hp.actual]
    exact roundCaps_eval C R cut.right parent active right hparent ha hr
  have hfair := hcall R cut.right (q.cut_right_sub R z t.removed_sub hbal)
  change evalExact (call (referenceCaps C R cut.right)) = some (FairData.ofReply reply.fair) at hfair
  let f := FairData.ofReply reply.fair
  let blocked := f.blocked parent
  have hblock : ∀ v, blocked v = decide (v ∈ trimB C.A reply.fair.S) :=
    FairData.ofReply_blocked reply.fair parent hparent
  have hleft := survivingLeft_eq (C.active R) cut.right (trimB C.A reply.fair.S)
    active right blocked ha hr hblock
  let action := CMGPrep.roundMatchingM G C.φ f.f blocked
    (survivingLeft active right blocked) p.weights.actual
  have hmatching : (evalExact action).map CMGPrep.matchingInterpret = some reply.data := by
    have hf : f.f = reply.fair.f := FairData.ofReply_f reply.fair
    dsimp only [action]
    rw [hf, hp.actual, CMGPrep.roundMatchingM_eval C R cut.right reply.fair _ _ _ hblock hleft]
    exact (scalarReply_data q oracle R z t.removed_sub hbal).symm
  cases he : evalExact action with
  | none => simp [he] at hmatching
  | some out =>
    have hdata : CMGPrep.matchingInterpret out = reply.data := by simpa [he] using hmatching
    refine ⟨s.advance blocked out, ?_, hs.advance reply blocked out hblock hdata⟩
    unfold roundM
    rw [evalExact_bind]
    simp only [evalExact_bind]
    erw [hc, hfair]
    change evalExact (do let rec ← action; pure (rec.map (s.advance blocked))) = _
    rw [evalExact_bind, he]
    rfl

end BlockFlow.Impl.CMGGame

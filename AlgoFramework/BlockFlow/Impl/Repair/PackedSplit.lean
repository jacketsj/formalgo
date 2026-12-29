import BlockFlow.Impl.Repair.Split
import BlockFlow.Approx.PackedGraph.Queries

/-!
# Packed split law in the original clustering recursion

The local game's D19 certificate and mixing/balance conclusion lift
through incident packing. For a repaired split, the local fair reply
lifts to the original repair setting, preserving the trimmed cut.
Thus the exact-linked packed game/repair method furnishes the original
level split contract with its usual failure probability.
-/

namespace BlockFlow.Impl.Repair

open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Gen
open Engine BlockFlow.Spec Finset
open scoped ENNReal

variable {n m k l : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable {A : Finset (Fin n)} (p : Params G c) (pack : IncidentPack G A k l)

/-- The original recursion observes the lifted split mask. -/
def SplitData.lift (pack : IncidentPack G A k l) (d : SplitData k) : Split n :=
  ⟨pack.liftSet d.set, d.recurRight⟩

-- Sketch: The lift restricts to original parent membership, which
-- distributes over local union membership.
theorem lift_union (U W : Finset (Fin k)) :
    pack.liftSet (U ∪ W) = pack.liftSet U ∪ pack.liftSet W := by
  ext v
  simp [IncidentPack.liftSet, and_or_left]

-- Sketch: The original repair weights restrict to exactly the local
-- source, sink and hub weights. Its fair flow lifts and its trimB is
-- precisely the lifted local trimB.
theorem lift_repairSetting {R : Finset (Fin k)} {S : Finset (Fin (k + 3))}
    {f : Fin (l + (k + (k + k))) → ℝ}
    (h : Approx.Repair.Setting pack.graph (pack.cap c) (pack.context (C := p.game A)).Ptop
      pack.localA R (p.game A).ε p.φ S f) :
    ∃ S' f', Approx.Repair.Setting G c p.top A (pack.liftSet R) (p.game A).ε p.φ S' f' ∧
      trimB A S' = pack.liftSet (trimB pack.localA S) := by
  let C := p.game A
  let sw := Approx.Repair.source G c p.top A (pack.liftSet R) C.ε p.φ
  let tw := Approx.Repair.sink G c p.top A (pack.liftSet R) p.φ
  let γ := C.ε * p.φ / 2
  have hc : pack.packedAuxCap c p.top γ sw tw =
      auxCap pack.graph (pack.cap c) (pack.context (C := C)).Ptop pack.localA γ
        (Approx.Repair.source pack.graph (pack.cap c) (pack.context (C := C)).Ptop pack.localA R C.ε p.φ)
        (Approx.Repair.sink pack.graph (pack.cap c) (pack.context (C := C)).Ptop pack.localA R p.φ) := by
    unfold IncidentPack.packedAuxCap
    erw [pack.restrict_repairSource (C := C) R, pack.restrict_repairSink (C := C) R]
    rfl
  have hf : FairPair (auxGraph pack.graph) (pack.packedAuxCap c p.top γ sw tw)
      (Fin.natAdd k 1) (Fin.natAdd k 2) (1 + C.ε) S f := by
    rw [hc]
    exact h.fair
  exact ⟨_, _, ⟨p.pos, pack.liftSet_subset R, h.hε0, h.hε1, h.hφ,
    pack.lift_auxFair c p.top γ sw tw hf⟩, pack.lift_auxTrim c p.top γ sw tw S⟩

-- Sketch: In either branch lift the game certificate. In the
-- balanced branch invoke balanced_valid; in the repaired branch
-- lift the actual fair pair and invoke repaired_valid.
theorem packedSplit_valid {R : Finset (Fin k)} {d : SplitData k}
    (hg : CMGResult (pack.context (C := p.game A)) R)
    (hs : Certified (pack.context (C := p.game A)) R d) :
    Split.Valid p A (d.lift pack) := by
  let C := p.game A
  have hR : CMGResult C (pack.liftSet R) := pack.lift_result (C := C) hg
  rcases hs with ⟨hb, hflag, hset⟩ | ⟨hb, hflag, S, f, hf, hset⟩
  · unfold SplitData.lift
    rw [hflag, hset]
    exact balanced_valid hR.1 ((pack.context_balanced (C := C) R hg.1.subset).mp hb)
  · have hno : ¬ C.balanced (pack.liftSet R) :=
      fun h => hb ((pack.context_balanced (C := C) R hg.1.subset).mpr h)
    obtain ⟨S', f', hf', htrim⟩ := lift_repairSetting p pack hf
    unfold SplitData.lift
    rw [hflag, hset, lift_union]
    erw [← htrim]
    exact repaired_valid hR hno hf'

/-- Exact-linked packed split law on its own local sign tape. -/
noncomputable def packedSplitLaw (p : Params G c) (pack : IncidentPack G A k l)
    (parent : Fin k → Bool) (game repair : CMGGame.FairCall ℝ k l) :
    PMF (Option (SplitData k)) :=
  let C := pack.context (C := p.game A)
  (cmgTape C).map (fun tape => evalExact
    (splitM pack.graph (pack.cap c) C.Ptop parent C.φ C.ε C.T game repair tape))

-- Sketch: Use the reference oracle associated with the actual game
-- provider. Pull its sparse-result guarantee back to the sign tape.
-- On each good tape, the computed split satisfies the local repair
-- alternative and hence the lifted original split contract.
theorem packedSplitLaw_almost (parent : Fin k → Bool)
    (hp : ∀ v, parent v = decide (v ∈ pack.localA))
    (game repair : CMGGame.FairCall ℝ k l)
    (hg : game.Correct (pack.context (C := p.game A)))
    (hr : Correct (pack.context (C := p.game A)) repair) :
    Almost (packedSplitLaw p pack parent game repair)
      (fun out => ∃ d, out = some d ∧ Split.Valid p A (d.lift pack))
      (ENNReal.ofReal p.δ) := by
  let C := pack.context (C := p.game A)
  obtain ⟨oracle, ho⟩ := CMGGame.FairCall.refines_of_correct hg
  have hbudget := pack.context_budget (C := p.game A) p.δ_pos (p.game_budget A)
  have h := cmgSparseResultLaw_almost C (CMGPrepared.make C) oracle p.δ_pos hbudget
  unfold cmgSparseResultLaw Almost at h
  rw [PMF.toOuterMeasure_map_apply] at h
  change Almost (cmgTape C) (fun tape =>
    CMGResult C ((cmgSparseProcess C (CMGPrepared.make C) oracle).run tape (CMGSparseState.initial C)).removed)
    (ENNReal.ofReal p.δ) at h
  unfold packedSplitLaw
  apply Almost.map
  refine h.monoOn ?_
  intro tape _ hgood
  obtain ⟨d, he, hs⟩ := splitM_eval C parent hp game repair oracle ho hr tape hgood
  exact ⟨d, he, packedSplit_valid p pack hgood hs⟩

end BlockFlow.Impl.Repair

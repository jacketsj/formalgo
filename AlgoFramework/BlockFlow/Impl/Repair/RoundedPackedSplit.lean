import BlockFlow.Impl.Repair.RoundedSplit
import BlockFlow.Impl.Repair.PackedSplit

/-!
# Rounded packed split on the original local tape

Incident packing preserves mass, cap bounds and the public round
budget. Its actual local rounded game satisfies the same failure
allowance. The existing lift of the game and fair repair certificates
then gives the unchanged split contract in the original graph.
-/

namespace BlockFlow.Impl.Repair

open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Gen
open Engine BlockFlow.Spec Finset
open scoped ENNReal

variable {n m k l : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable {A : Finset (Fin n)} (p : Params G c) (pack : IncidentPack G A k l)

-- Sketch: Use the same local sign tape and fair oracle. The grid
-- bound applies with local dimensions no larger than the public
-- envelope. The exact repair linkage and packed lift finish each
-- good tape's original split contract.
theorem roundedPackedSplit_almost (parent : Fin k → Bool)
    (hp : ∀ v, parent v = decide (v ∈ pack.localA))
    (round : ℝ → Method (OpRet ℝ) ℝ) (game repair : CMGGame.FairCall ℝ k l)
    (hg : game.Correct (pack.context (C := p.game A)))
    (hr : Correct (pack.context (C := p.game A)) repair) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W ≤ (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (hround : ∀ x, evalExact (round x) = gridFloorReal (cmgGrid B r p.T) x) :
    let C := pack.context (C := p.game A)
    Almost ((cmgTape C).map (fun tape => evalExact
      (roundedSplitM pack.graph (pack.cap c) C.Ptop parent C.φ C.ε C.T round game repair tape)))
      (fun out => ∃ d, out = some d ∧ Split.Valid p A (d.lift pack)) (ENNReal.ofReal p.δ) := by
  dsimp only
  let C := pack.context (C := p.game A)
  obtain ⟨oracle, ho⟩ := CMGGame.FairCall.refines_of_correct hg
  have hbudget := pack.context_budget (C := p.game A) p.δ_pos (p.game_budget A)
  rw [hδ] at hbudget
  have hk : k ≤ B := pack.vertex_le.trans hn
  have hl : l ≤ B := pack.edge_le.trans hm
  have hc : ∀ e, pack.cap c e ≤ (B : ℝ) + 1 := fun e => (p.upper (pack.edge e)).trans hW
  have h := cmgRoundedGrid_almost C (CMGPrepared.make C) (cmgGreedyScalarReply C _ oracle) B r hk hl hc hbudget
  rw [← hδ] at h
  have hfun : (fun x => evalExact (round x)) = gridFloorReal (cmgGrid B r C.T) := funext hround
  apply Almost.map
  refine h.monoOn ?_
  intro tape _ hgood
  rw [← hfun] at hgood
  obtain ⟨d, he, hs⟩ := roundedSplitM_eval round C parent hp game repair oracle ho hr tape hgood
  exact ⟨d, he, packedSplit_valid p pack hgood hs⟩

end BlockFlow.Impl.Repair

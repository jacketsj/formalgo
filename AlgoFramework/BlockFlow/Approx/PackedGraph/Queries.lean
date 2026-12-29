import BlockFlow.Approx.PackedGraph.Request
import BlockFlow.Approx.PackedGraph.QueryWeights
import BlockFlow.Approx.PackedGraph.Result
import BlockFlow.Approx.Level.Queries

/-!
# Compact game and repair providers

Each compact game round uses its own active-set indices to compute the
original request's supported lift. The original star theorem justifies
the quality, while the exact packed-capacity equality gives the fair
contract on the actual graph used by that round. Repair uses the same
family and packed graph after the game.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen Finset

variable {n m k l : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable (p : Params G c) (s : Prefix n) {A : Finset (Fin n)}
variable (pack : IncidentPack G A k l)

/-- The compact game retains the original round and sparsity parameters. -/
noncomputable def compactGame : CMGContext pack.graph (pack.cap c) :=
  pack.context (C := (p.atPrefix s).game A)

/-- The original round request corresponding to the compact sets. -/
noncomputable def compactRoundQuery (R Ar : Finset (Fin k)) : Request n :=
  roundQuery p s A ((p.atPrefix s).game A |>.active (pack.liftSet R)) (pack.liftSet Ar)

-- Sketch: The active set of the lifted state is the lifted compact
-- active set; the terminal-weight identities then yield exactly the
-- compact RoundSetting capacities.
theorem compactRoundCapacity (R Ar : Finset (Fin k)) :
    Request.packedCapacity (c := c) (s := s) (x := compactRoundQuery p s pack R Ar) pack =
      auxCap pack.graph (pack.cap c) (compactGame p s pack).Ptop pack.localA
        ((compactGame p s pack).ε * (compactGame p s pack).φ / 2)
        (fun w => (if w ∈ (compactGame p s pack).active R \ Ar then
          (compactGame p s pack).φ * (compactGame p s pack).weight w else 0) +
          (compactGame p s pack).ε * (compactGame p s pack).φ * (compactGame p s pack).weight w)
        (fun w => if w ∈ Ar then 12 * (compactGame p s pack).φ *
          (compactGame p s pack).weight w else 0) := by
  let C := (p.atPrefix s).game A
  change pack.packedAuxCap c C.Ptop (C.ε * C.φ / 2)
    (fun v => (if v ∈ C.active (pack.liftSet R) \ pack.liftSet Ar then C.φ * C.weight v else 0) +
      C.ε * C.φ * C.weight v)
    (fun v => if v ∈ pack.liftSet Ar then 12 * C.φ * C.weight v else 0) = _
  unfold IncidentPack.packedAuxCap
  erw [← pack.active_lift (C := C) R, pack.restrict_roundSource (C := C), pack.restrict_roundSink (C := C)]
  rfl

variable {layers : CutLayers s.labels s.length} {out : List (Finset (Fin (k + 3)))}

-- Sketch: The original invariant validates each lifted round request.
-- Transfer the fixed guarantee, run the packed fair algorithm and use
-- the capacity identity for the actual compact round.
noncomputable def compactOracle (hs : Prefix.Valid G c p.α p.β s)
    (hd : Diamond G c s.top A (2 * p.depth * p.K))
    (rows : PackedCuts.Valid layers.cuts A pack.pack pack.localA s.length out) :
    CMGFairOracle (compactGame p s pack) := by
  intro R Ar hr
  let r := p.atPrefix s
  let x := compactRoundQuery p s pack R Ar
  let o := Request.packedAnswer (c := c) (s := s) (x := x) pack p.α p.β r.ε out
  have hx : x.Valid G c s := roundQuery_valid p s hs.pos_L A _ _ hd
  have hf := hx.packedFair pack p.pos hs rows r.ε_pos (r.ε_le.trans (by norm_num))
  change FairPair _ (Request.packedCapacity (c := c) (s := s) (x := compactRoundQuery p s pack R Ar) pack) _ _
    (1 + r.ε) o.1 o.2 at hf
  rw [compactRoundCapacity] at hf
  refine ⟨o.1, o.2, ?_⟩
  exact ⟨fun e => p.pos (pack.edge e),
    ((compactGame p s pack).active_subset (R := R)).trans sdiff_subset,
    hr, r.ε_pos, r.ε_le, r.φ_pos, hf⟩

-- Sketch: Both packed repair terminal weights agree with the original
-- repair weights under the lift of R.
theorem compactRepairCapacity (R : Finset (Fin k)) :
    Request.packedCapacity (c := c) (s := s) (x := repairQuery p s A (pack.liftSet R)) pack =
      auxCap pack.graph (pack.cap c) (compactGame p s pack).Ptop pack.localA
        ((compactGame p s pack).ε * (compactGame p s pack).φ / 2)
        (Repair.source pack.graph (pack.cap c) (compactGame p s pack).Ptop
          pack.localA R (compactGame p s pack).ε (compactGame p s pack).φ)
        (Repair.sink pack.graph (pack.cap c) (compactGame p s pack).Ptop
          pack.localA R (compactGame p s pack).φ) := by
  let C := (p.atPrefix s).game A
  change pack.packedAuxCap c C.Ptop (C.ε * C.φ / 2)
    (Repair.source G c C.Ptop A (pack.liftSet R) C.ε C.φ)
    (Repair.sink G c C.Ptop A (pack.liftSet R) C.φ) = _
  unfold IncidentPack.packedAuxCap
  erw [pack.restrict_repairSource (C := C), pack.restrict_repairSink (C := C)]
  rfl

end BlockFlow.Approx.Level

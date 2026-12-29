import BlockFlow.Approx.PackedGraph.Queries
import BlockFlow.Approx.Level.Service

/-!
# Compact hierarchy service

Each parent owns a packed graph and its local approximation rows. The
game uses precisely that compact context and sign tape. A repair call
returns the lifted cut with the packed fair flow as its ghost witness.
The original split law can therefore consume this service unchanged.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen Engine Finset
open scoped ENNReal

variable {n m k l : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable (p : Params G c) (s : Prefix n) {A : Finset (Fin n)}
variable (pack : IncidentPack G A k l)
variable {layers : CutLayers s.labels s.length} {out : List (Finset (Fin (k + 3)))}

/-- Original repair cut and ghost flow obtained from the local solver. -/
noncomputable def compactRepair (R : Finset (Fin n)) (out : List (Finset (Fin (k + 3)))) :
    Finset (Fin (n + 3)) × (Fin (m + (n + (n + n))) → ℝ) :=
  let x := repairQuery p s A R
  let o := Request.packedAnswer (c := c) (s := s) (x := x) pack p.α p.β (p.atPrefix s).ε out
  let a := pack.auxPack c s.top x.γ x.source x.sink
  (a.preimage o.1, a.liftFlow o.2)

-- Sketch: A deterministic original game result provides the repair
-- star bound. Its compact fair reply transfers to the original graph
-- with the same tolerance and original terminal weights.
theorem compactRepair_valid (hs : Prefix.Valid G c p.α p.β s)
    (hd : Diamond G c s.top A (2 * p.depth * p.K))
    (rows : PackedCuts.Valid layers.cuts A pack.pack pack.localA s.length out)
    (R : Finset (Fin n)) (hr : CMGDeterministic ((p.atPrefix s).game A) R) :
    Repair.Setting G c s.top A R (p.atPrefix s).ε (p.atPrefix s).φ
      (compactRepair p s pack R out).1 (compactRepair p s pack R out).2 := by
  let r := p.atPrefix s
  let x := repairQuery p s A R
  have hx : x.Valid G c s := repairQuery_valid p s hs.pos_L A R hd hr
  have he : r.ε ≤ 1 := r.ε_le.trans (by norm_num)
  have hf := hx.packedFair pack p.pos hs rows r.ε_pos he
  have hl := pack.lift_auxFair c s.top x.γ x.source x.sink hf
  exact ⟨p.pos, hr.subset, r.ε_pos, he, r.φ_pos, hl⟩

/-- Prepared parent data; dimensions vary with the actual incidence list. -/
structure PackedParent (layers : CutLayers s.labels s.length) (A : Finset (Fin n)) where
  k : ℕ
  l : ℕ
  pack : IncidentPack G A k l
  rows : List (Finset (Fin (k + 3)))
  valid : PackedCuts.Valid layers.cuts A pack.pack pack.localA s.length rows

variable (layers : CutLayers s.labels s.length)
variable (parents : ∀ A, PackedParent (G := G) s layers A)

/-- The compact service is a law on the original output indices. The
precondition branch is mathematical; a total implementation simply
runs its prepared calls on every reached parent. -/
noncomputable def compactService (hs : Prefix.Valid G c p.α p.β s) : Service n := by
  classical
  exact {
    play := fun A =>
      if hd : Diamond G c s.top A (2 * p.depth * p.K) then
        let d := parents A
        d.pack.packedResultLaw (C := (p.atPrefix s).game A) (compactOracle p s d.pack hs hd d.valid)
      else PMF.pure ∅
    repair := fun A R =>
      let d := parents A
      PMF.pure (compactRepair p s d.pack R d.rows).1
  }

-- Sketch: The pure packed game uses the same volume, a smaller vertex
-- count and the original budget.
theorem compactGame_almost (hs : Prefix.Valid G c p.α p.β s)
    (hd : Diamond G c s.top A (2 * p.depth * p.K))
    (rows : PackedCuts.Valid layers.cuts A pack.pack pack.localA s.length out) :
    Almost (pack.packedResultLaw (C := (p.atPrefix s).game A)
      (compactOracle p s pack hs hd rows))
      (CMGResult ((p.atPrefix s).game A)) (ENNReal.ofReal p.δ) := by
  let C := (p.atPrefix s).game A
  let o : CMGFairOracle (pack.context (C := C)) := compactOracle p s pack hs hd rows
  have hb : cmgRoundBudget n (C.volume C.A) p.δ ≤ C.T := (p.atPrefix s).game_budget A
  exact pack.packedResultLaw_almost (C := C) o (δ := p.δ) p.δ_pos hb

-- Sketch: Unfold the service at any parent satisfying Diamond. The
-- preceding game bound applies directly.
theorem compactService_game (hs : Prefix.Valid G c p.α p.β s)
    (A : Finset (Fin n)) (hd : Diamond G c s.top A (2 * p.depth * p.K)) :
    Almost ((compactService p s layers parents hs).play A)
      (CMGResult ((p.atPrefix s).game A)) (ENNReal.ofReal p.δ) := by
  classical
  change Almost (if h : Diamond G c s.top A (2 * p.depth * p.K) then
    (parents A).pack.packedResultLaw (C := (p.atPrefix s).game A)
      (compactOracle p s (parents A).pack hs h (parents A).valid) else PMF.pure ∅) _ _
  rw [dif_pos hd]
  exact compactGame_almost p s (parents A).pack layers hs hd (parents A).valid

-- Sketch: Repair is a pure reply and carries the original fair certificate.
theorem compactService_repair (hs : Prefix.Valid G c p.α p.β s)
    (A : Finset (Fin n)) (hd : Diamond G c s.top A (2 * p.depth * p.K))
    (R : Finset (Fin n)) (hr : CMGDeterministic ((p.atPrefix s).game A) R) :
    Almost ((compactService p s layers parents hs).repair A R)
      (fun S => ∃ f, Repair.Setting G c s.top A R ((p.atPrefix s).game A).ε p.φ S f) 0 := by
  change Almost (PMF.pure (compactRepair p s (parents A).pack R (parents A).rows).1) _ _
  apply Almost.pure_of
  exact ⟨_, compactRepair_valid p s (parents A).pack hs hd (parents A).valid R hr⟩

-- Sketch: Both components provide the exact conditional guarantees,
-- with no repair failure budget.
theorem compactService_reliable (hs : Prefix.Valid G c p.α p.β s) :
    Reliable (p.atPrefix s) (compactService p s layers parents hs)
      (ENNReal.ofReal p.δ) 0 :=
  ⟨fun A hd => compactService_game p s layers parents hs A hd,
    fun A hd R hr _ => compactService_repair p s layers parents hs A hd R hr⟩

end BlockFlow.Approx.Level

import BlockFlow.Impl.Level.PackedNode
import BlockFlow.Impl.Repair.RoundedPackedSplit

/-!
# Rounded packed hierarchy node

The local sign request and zero-volume leaf test remain unchanged.
Use the rounded local split proved for the public grid; the original
packed node contract and level analysis apply to its returned mask.
-/

namespace BlockFlow.Impl.Level

open Engine Engine.Independent BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.CutCoords
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.CMGGame BlockFlow.Approx BlockFlow.Approx.Level Finset
open BlockFlow.Gen.IncidentPack
open scoped ENNReal

variable {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)

/-- Actual node on a compact graph, sharing its two fair providers. -/
def roundedNodeCore (c : Fin m → V) (P : Fin n → ℕ) (parent : Fin n → Bool)
    (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V) (game repair : FairCall V n m) :
    Method (Ret V) (Option (BlockFlow.Impl.Repair.SplitData n)) := do
  let done ← liftScalar (zeroWeightM G c P parent)
  if done then pure none
  else
    let tape ← Method.ask (R := Ret V) (.signs n T)
    liftScalar (BlockFlow.Impl.Repair.roundedSplitM G c P parent φ ε T round game repair tape)


variable {G} {c : Fin m → ℝ}

-- Sketch: Interpret the zero-volume test with exact arithmetic.
-- Otherwise the single fresh tape draw produces the pure split
-- evaluation on each tape.
theorem roundedNodeCore_law (C : CMGContext G c) (parent : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ C.A)) (round : ℝ → Method (OpRet ℝ) ℝ) (game repair : FairCall ℝ n m) :
    (roundedNodeCore G c C.Ptop parent C.φ C.ε C.T round game repair).interpret provide =
      if C.volume C.A ≤ 0 then PMF.pure none
      else (cmgTape C).map (fun tape => evalExact
        (BlockFlow.Impl.Repair.roundedSplitM G c C.Ptop parent C.φ C.ε C.T round game repair tape)) := by
  rw [roundedNodeCore, Method.interpret_bind, liftScalar_interpret, zeroWeightM_eval C parent hp]
  change (PMF.pure (decide (C.volume C.A ≤ 0))).bind _ = _
  rw [PMF.pure_bind]
  by_cases hz : C.volume C.A ≤ 0
  · simp [hz]; rfl
  · simp only [hz, decide_false, Bool.false_eq_true, if_false, Method.interpret_bind,
      Method.interpret_ask, provide, liftScalar_interpret]
    rw [cmgTape, PMF.map]
    rfl


/-- The node reads local endpoints, capacities, top labels, and the
parent bit given by its active-slot range. -/
def roundedConcreteNode (φ ε : V) (T : ℕ) (round : V → Method (OpRet V) V) (calls : Providers V n m) :
    NodeCall (Ret V) V n m :=
  fun {a _ _} d => roundedNodeCore d.geometry.graph d.geometry.cap d.geometry.labels
    (fun w => decide (w.val < a)) φ ε T round (calls d).1 (calls d).2

variable {L : ℕ} {cuts : List (Finset (Fin n))}
variable (p : Params G c) (x : Input ℝ G cuts L)

-- Sketch: The prepared arrays describe the packed context exactly.
-- The local zero-volume test is equivalent to the original volume
-- being zero. Otherwise the exact split method's packed law gives
-- the conditional original split validity with the usual failure bound.
theorem roundedConcreteNode_contract (htop : x.top = p.top) (hc : x.capacity = c)
    (round : ℝ → Method (OpRet ℝ) ℝ) (calls : Providers ℝ n m) (ha : Providers.Available p x calls)
    (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B) (hW : p.W ≤ (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) (hround : ∀ z, evalExact (round z) = gridFloorReal (cmgGrid B r p.T) z) :
    NodeContract p x (roundedConcreteNode p.φ p.ε p.T round calls) provide (ENNReal.ofReal p.δ) := by
  intro vs hnodup scratch fuel pack hrep hready
  let d := (x.prepare vs hnodup scratch).1.2
  let C := pack.context (C := p.game vs.toFinset)
  let parent := fun w : Fin (packedSize vs) => decide (w.val < vs.length)
  have hp : ∀ v, parent v = decide (v ∈ pack.localA) := by
    intro v
    simp [parent, hrep.local_slots]
  obtain ⟨hgame, hrepair⟩ := ha vs hnodup scratch fuel pack hrep hready
  unfold roundedConcreteNode
  change Almost ((roundedNodeCore d.geometry.graph d.geometry.cap d.geometry.labels parent
    p.φ p.ε p.T round (calls d).1 (calls d).2).interpret provide) _ _
  rw [hrep.graph, hrep.cap, hrep.top, htop, hc]
  change Almost ((roundedNodeCore pack.graph (pack.cap c) C.Ptop parent
    C.φ C.ε C.T round (calls d).1 (calls d).2).interpret provide) _ _
  have hp' : ∀ v, parent v = decide (v ∈ C.A) := hp
  erw [roundedNodeCore_law C parent hp' round (calls d).1 (calls d).2]
  by_cases hz : C.volume C.A ≤ 0
  · rw [if_pos hz]
    have hvol : (p.game vs.toFinset).volume vs.toFinset = 0 := by
      change (p.game vs.toFinset).volume (p.game vs.toFinset).A = 0
      rw [← pack.context_total (C := p.game vs.toFinset)]
      exact le_antisymm hz (C.volume_nonneg _)
    have hnone : NodeGood p pack none := hvol
    exact Almost.pure_of hnone _
  · rw [if_neg hz]
    have h := BlockFlow.Impl.Repair.roundedPackedSplit_almost p pack parent hp round
      (calls d).1 (calls d).2 hgame hrepair B r hn hm hW hδ hround
    refine h.monoOn ?_
    intro out _ hgood
    obtain ⟨s, rfl, hs⟩ := hgood
    exact hs

-- Sketch: Combine the concrete packed node's conditional guarantee
-- with the represented binary driver, then scatter its root labels.
theorem roundedConcreteLevel_almost (htop : x.top = p.top) (hc : x.capacity = c)
    (round : ℝ → Method (OpRet ℝ) ℝ) (calls : Providers ℝ n m) (ha : Providers.Available p x calls)
    (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B) (hW : p.W ≤ (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) (hround : ∀ z, evalExact (round z) = gridFloorReal (cmgGrid B r p.T) z) :
    Almost ((levelM x (roundedConcreteNode p.φ p.ε p.T round calls) p.depth).interpret provide)
      (fun labels => Success G c p.top labels p.α p.β)
      (↑(p.depth * n) * ENNReal.ofReal p.δ) :=
  levelM_almost p x _ provide (roundedConcreteNode_contract p x htop hc round calls ha B r hn hm hW hδ hround)


end BlockFlow.Impl.Level

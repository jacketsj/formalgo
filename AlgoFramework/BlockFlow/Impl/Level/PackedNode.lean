import BlockFlow.Impl.Level.Node

/-!
# Concrete packed nodes in the represented level

A pair of fair providers is formed from each prepared compact node.
The node runs the actual game/repair method with fresh local tape
requests and a zero-volume leaf check. The compact representation
transports its conditional guarantee to the original clustering
invariant. Composing this node with the represented driver yields
one exact-linked randomized clustering level.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords BlockFlow.Gen.IncidentPack BlockFlow.Gen
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.CMGGame BlockFlow.Approx BlockFlow.Approx.Level Finset
open scoped ENNReal

variable {V : Type} [Inhabited V] {n m : ℕ}

/-- Supply the two fixed-family fair methods for each actual local node. -/
abbrev Providers (V : Type) (n m : ℕ) :=
  ∀ {a k l : ℕ}, Data V n m a k l → FairCall V k l × FairCall V k l

/-- The node reads local endpoints, capacities, top labels, and the
parent bit given by its active-slot range. -/
def concreteNode (φ ε : V) (T : ℕ) (calls : Providers V n m) :
    NodeCall (Ret V) V n m :=
  fun {a _ _} d => nodeCore d.geometry.graph d.geometry.cap d.geometry.labels
    (fun w => decide (w.val < a)) φ ε T (calls d).1 (calls d).2

variable {L : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {cuts : List (Finset (Fin n))}
variable (p : Params G c) (x : Input ℝ G cuts L)

/-- Conditional fair-call correctness for the actual packed arrays
prepared at each eligible parent. -/
def Providers.Available (calls : Providers ℝ n m) : Prop :=
  ∀ (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) (fuel : ℕ)
    (pack : IncidentPack G vs.toFinset (packedSize vs) (x.prepare vs hn scratch).1.1),
    Rep pack (x.prepare vs hn scratch).1.2 x.top x.capacity cuts L →
    Ready p fuel vs.toFinset →
    let d := (x.prepare vs hn scratch).1.2
    let C := pack.context (C := p.game vs.toFinset)
    (calls d).1.Correct C ∧ BlockFlow.Impl.Repair.Correct C (calls d).2

-- Sketch: The prepared arrays describe the packed context exactly.
-- The local zero-volume test is equivalent to the original volume
-- being zero. Otherwise the exact split method's packed law gives
-- the conditional original split validity with the usual failure bound.
theorem concreteNode_contract (htop : x.top = p.top) (hc : x.capacity = c)
    (calls : Providers ℝ n m) (ha : Providers.Available p x calls) :
    NodeContract p x (concreteNode p.φ p.ε p.T calls) provide (ENNReal.ofReal p.δ) := by
  intro vs hn scratch fuel pack hrep hready
  let d := (x.prepare vs hn scratch).1.2
  let C := pack.context (C := p.game vs.toFinset)
  let parent := fun w : Fin (packedSize vs) => decide (w.val < vs.length)
  have hp : ∀ v, parent v = decide (v ∈ pack.localA) := by
    intro v
    simp [parent, hrep.local_slots]
  obtain ⟨hgame, hrepair⟩ := ha vs hn scratch fuel pack hrep hready
  unfold concreteNode
  change Almost ((nodeCore d.geometry.graph d.geometry.cap d.geometry.labels parent
    p.φ p.ε p.T (calls d).1 (calls d).2).interpret provide) _ _
  rw [hrep.graph, hrep.cap, hrep.top, htop, hc]
  change Almost ((nodeCore pack.graph (pack.cap c) C.Ptop parent
    C.φ C.ε C.T (calls d).1 (calls d).2).interpret provide) _ _
  have hp' : ∀ v, parent v = decide (v ∈ C.A) := hp
  erw [nodeCore_law C parent hp' (calls d).1 (calls d).2]
  by_cases hz : C.volume C.A ≤ 0
  · rw [if_pos hz]
    have hvol : (p.game vs.toFinset).volume vs.toFinset = 0 := by
      change (p.game vs.toFinset).volume (p.game vs.toFinset).A = 0
      rw [← pack.context_total (C := p.game vs.toFinset)]
      exact le_antisymm hz (C.volume_nonneg _)
    have hnone : NodeGood p pack none := hvol
    exact Almost.pure_of hnone _
  · rw [if_neg hz]
    have h := BlockFlow.Impl.Repair.packedSplitLaw_almost p pack parent hp
      (calls d).1 (calls d).2 hgame hrepair
    change Almost (BlockFlow.Impl.Repair.packedSplitLaw p pack parent (calls d).1 (calls d).2)
      (NodeGood p pack) _
    refine h.monoOn ?_
    intro out _ hgood
    obtain ⟨s, rfl, hs⟩ := hgood
    exact hs

-- Sketch: Combine the concrete packed node's conditional guarantee
-- with the represented binary driver, then scatter its root labels.
theorem concreteLevel_almost (htop : x.top = p.top) (hc : x.capacity = c)
    (calls : Providers ℝ n m) (ha : Providers.Available p x calls) :
    Almost ((levelM x (concreteNode p.φ p.ε p.T calls) p.depth).interpret provide)
      (fun labels => Success G c p.top labels p.α p.β)
      (↑(p.depth * n) * ENNReal.ofReal p.δ) :=
  levelM_almost p x _ provide (concreteNode_contract p x htop hc calls ha)

end BlockFlow.Impl.Level
